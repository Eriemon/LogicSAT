//! Level-sensitive words and clocked storage with asynchronous data.
//! The visible signal may be driven now; the hidden register stores its
//! last visible value. No physical clock is invented for transparent latches.
use crate::cells::port;
use crate::elab::{static_value, static_width, Library};
use crate::logic::Logic;
use crate::rtl::{Action, Expr, Module, Process, Res};
use std::collections::{BTreeMap, BTreeSet};

fn id(s: &str) -> Expr {
    Expr::Id(s.into())
}
fn mux(sel: Expr, yes: Expr, no: Expr) -> Expr {
    Expr::Choice(Box::new(sel), Box::new(yes), Box::new(no))
}
fn op(k: &str, x: Expr, y: Expr) -> Expr {
    Expr::Binary(k.into(), Box::new(x), Box::new(y))
}
fn invert(x: Expr) -> Expr {
    Expr::Unary("~".into(), Box::new(x))
}

// Match a scalarized escaped memory row with the corresponding array
// element and keep clock/data histories distinct from visible outputs.
pub(crate) fn state(role: &str, key: &str) -> String {
    format!("$storage_{role}_{}", key.trim_start_matches('\\'))
}
fn history(m: &mut Module, name: String, width: usize, src: Expr, init: Option<Expr>) -> Expr {
    let mut decl = port("reg", name.clone(), width);
    decl.init = init;
    m.names.push(decl);
    m.synchronous.push(Process {
        events: vec![("$global_clock".into(), true)],
        code: Action::Assign(id(&name), src, true),
    });
    id(&name)
}

// A missing branch is a hold. A total assignment remains combinational.
// Leave dynamic assignments and loops to the normal process checks.
fn latch(
    a: &Action,
    key: &str,
    old: &Expr,
    graph: &crate::feedback::Muxes,
) -> Option<(Expr, bool)> {
    fn walk(
        a: &Action,
        key: &str,
        old: &Expr,
        graph: &crate::feedback::Muxes,
        prior: &(Expr, bool),
        budget: &mut usize,
    ) -> Option<(Expr, bool)> {
        *budget = budget.checked_sub(1)?;
        match a {
            Action::List(items) => {
                let mut value = prior.clone();
                for item in items {
                    value = walk(item, key, old, graph, &value, budget)?;
                }
                Some(value)
            }
            Action::Branch(cond, a, b) => {
                let (x, h) = walk(a, key, old, graph, prior, budget)?;
                let (y, k) = walk(b, key, old, graph, prior, budget)?;
                Some((mux(cond.clone(), x, y), h || k))
            }
            Action::Assign(Expr::Id(q), data, _) if q == key => graph.replace(data, key, old),
            _ => None,
        }
    }
    walk(a, key, old, graph, &(old.clone(), true), &mut 1024)
}

fn dest(e: &Expr) -> Option<&str> {
    match e {
        Expr::Id(n) => Some(n),
        Expr::Slice(base, ..) => dest(base),
        _ => None,
    }
}
fn rename(e: &mut Expr, name: &str) {
    match e {
        Expr::Id(n) => *n = name.into(),
        Expr::Slice(base, ..) => rename(base, name),
        _ => unreachable!(),
    }
}

// A word write guarded by a dynamic address denotes one transparent
// storage element per row. Keep the address in the enable predicate.
fn array_latch(
    m: &mut Module,
    key: &str,
    code: &Action,
    old: &mut BTreeMap<String, String>,
    f: &Logic,
) -> Res<bool> {
    fn unwrap(mut a: &Action) -> &Action {
        while let Action::List(xs) = a {
            if xs.len() != 1 {
                break;
            }
            a = &xs[0];
        }
        a
    }
    let Action::Branch(en, yes, no) = unwrap(code) else {
        return Ok(false);
    };
    if !matches!(unwrap(no),Action::List(xs) if xs.is_empty()) {
        return Ok(false);
    }
    let Action::Assign(Expr::Slice(base, addr, None), data, _) = unwrap(yes) else {
        return Ok(false);
    };
    if !matches!(&**base,Expr::Id(n)if n==key) {
        return Ok(false);
    }
    let Some(decl) = m.names.iter().find(|v| v.name == key) else {
        return Ok(false);
    };
    let Some((a, b)) = &decl.rows else {
        return Ok(false);
    };
    let lib = Library::new();
    let (a, b) = (static_value(&lib, m, f, a)?, static_value(&lib, m, f, b)?);
    if a.abs_diff(b) >= 8192 || old.contains_key(key) {
        return Err("unsupported latch array drivers".into());
    }
    let mut prev = decl.clone();
    prev.name = state("q", key);
    prev.kind = "reg".into();
    old.insert(key.to_owned(), prev.name.clone());
    let mut updates = vec![];
    for n in a.min(b)..=a.max(b) {
        let index = id(&n.to_string());
        let row = |name: &str| Expr::Slice(Box::new(id(name)), Box::new(index.clone()), None);
        let hit = op("&&", en.clone(), op("==", *addr.clone(), index.clone()));
        let value = mux(hit, data.clone(), row(&prev.name));
        m.body.push(Action::Assign(row(key), value, false));
        updates.push(Action::Assign(row(&prev.name), row(key), true));
    }
    m.names.push(prev);
    m.synchronous.push(Process {
        events: vec![("$global_clock".into(), true)],
        code: Action::List(updates),
    });
    Ok(true)
}

// Lower the SR mask for each lane. A simultaneous set and clear is X
// under clk2fflogic. It cannot silently be resolved using port order.
fn sr(data: Expr, set: Expr, clr: Expr, edges: bool) -> Expr {
    let value = op("&", op("|", data, set.clone()), invert(clr.clone()));
    if edges {
        op("|", value, op("&", op("&", set, clr), id("'x")))
    } else {
        value
    }
}

// Disjoint slices driven by different events are independent storage
// words. Split only the left hand sides. The data path continues to read
// the assembled bus, including the prior Q on a simultaneous edge.
pub(crate) fn split_slices(m: &mut Module, lib: &Library, f: &Logic) -> Res<()> {
    fn visit(code: &mut Action, apply: &mut impl FnMut(&mut Expr) -> Res<()>) -> Res<()> {
        match code {
            Action::Assign(target, ..) => apply(target)?,
            Action::List(items) => {
                for child in items {
                    visit(child, apply)?;
                }
            }
            Action::Branch(_, yes, no) => {
                visit(yes, apply)?;
                visit(no, apply)?;
            }
            Action::Covered(_, child) | Action::Loop(_, _, _, _, child, _) => visit(child, apply)?,
            _ => {}
        }
        Ok(())
    }
    let mut processes = std::mem::take(&mut m.synchronous);
    let mut owners = BTreeMap::<String, usize>::new();
    for proc in &processes {
        let mut names = BTreeSet::new();
        crate::elab::writes(&proc.code, &mut names)?;
        for n in names {
            *owners.entry(n).or_default() += 1;
        }
    }
    owners.retain(|id, n| *n > 1 && m.names.iter().any(|d| d.name == *id && d.rows.is_none()));
    if owners.is_empty() {
        m.synchronous = processes;
        return Ok(());
    }
    let mut pieces = BTreeMap::<String, BTreeMap<usize, (usize, usize, String)>>::new();
    for (owner, p) in processes.iter_mut().enumerate() {
        visit(&mut p.code, &mut |dest| {
            let Expr::Slice(base, start, range) = dest else {
                return Ok(());
            };
            let Expr::Id(name) = &**base else {
                return Ok(());
            };
            if !owners.contains_key(name) {
                return Ok(());
            }
            let hi = static_value(lib, m, f, start)?;
            let lo = match range {
                None => hi,
                Some((mode, last)) if mode == ":" => static_value(lib, m, f, last)?,
                _ => return Err("unsupported event slice".into()),
            };
            if hi < lo {
                return Err("reversed event slice".into());
            }
            let lanes = pieces.entry(name.clone()).or_default();
            let expected = lanes
                .entry(lo)
                .or_insert_with(|| (hi, owner, format!("$lane_{}_{}", name, lo)));
            if expected.0 != hi || expected.1 != owner {
                return Err("overlapping event writers".into());
            }
            *dest = id(&expected.2);
            Ok(())
        })?;
    }
    for (name, lanes) in pieces {
        let decl = m
            .names
            .iter()
            .find(|d| d.name == name)
            .ok_or("unknown split word")?;
        let width = static_width(lib, m, f, decl)?;
        if let Some((left, right)) = &decl.packed {
            if static_value(lib, m, f, right)? != 0 || static_value(lib, m, f, left)? != width - 1 {
                return Err("event slices must be zero based".into());
            }
        }
        let mut pos = 0;
        let mut nets = vec![];
        for (&lo, (hi, _, net)) in &lanes {
            if lo != pos || *hi >= width || m.names.iter().any(|d| d.name == *net) {
                return Err("incomplete or overlapping event slices".into());
            }
            m.names.push(port("reg", net.clone(), hi - lo + 1));
            nets.push(id(net));
            pos = hi + 1;
        }
        if pos != width {
            return Err("partial split word".into());
        }
        nets.reverse();
        let concat = Expr::Join(nets);
        m.body
            .push(Action::Assign(id(&name), concat.clone(), false));
        for action in &mut m.start {
            visit(action, &mut |target| {
                if target == &id(&name) {
                    *target = concat.clone();
                } else if dest(target) == Some(&name) {
                    return Err("partial initialization of split word".into());
                }
                Ok(())
            })?;
        }
        if let Some(init) = m
            .names
            .iter_mut()
            .find(|d| d.name == name)
            .unwrap()
            .init
            .take()
        {
            m.start.insert(0, Action::Assign(concat, init, false));
        }
    }
    m.synchronous = processes;
    Ok(())
}

// async2sync samples the normal data every step. A dynamic asynchronous
// load must affect the stored next value and the current observers.
fn synchronous_loads(m: &mut Module, f: &Logic, old: &mut BTreeMap<String, String>) -> Res<()> {
    let lib = Library::new();
    // Independent clocks are compared as event reactions. Flattening
    // only their reset wires would drop asynchronous updates between
    // different clock edges and would require unrelated words to reset.
    let clocks: BTreeSet<_> = m
        .synchronous
        .iter()
        .filter_map(|p| {
            crate::clocking::split_events(p)
                .ok()
                .map(|(event, _, _)| event.clone())
                .or_else(|| p.events.first().cloned())
        })
        .collect();
    for mut p in std::mem::take(&mut m.synchronous) {
        if p.events.len() < 2 {
            m.synchronous.push(p);
            continue;
        }
        let mut assigned = BTreeSet::new();
        crate::elab::writes(&p.code, &mut assigned)?;
        if assigned.is_empty() {
            return Err("multiple property triggers require clk2fflogic".into());
        }
        // A constant reset can target one slice of a register shared
        // by disjoint event processes. Keep those original endpoints for
        // the event checker instead of forcing them into a word-wide mux.
        fn constant_reset(code: &Action, m: &Module, f: &Logic, lib: &Library) -> bool {
            match code {
                Action::List(items) => items.iter().all(|a| constant_reset(a, m, f, lib)),
                // The bounded evaluator subsequently checks every row
                // and requires a complete, constant value for each bit.
                Action::Loop(_, _, _, _, body, _) => constant_reset(body, m, f, lib),
                Action::Assign(_, value, true) => static_value(lib, m, f, value).is_ok(),
                _ => false,
            }
        }
        // A parameter in a reset comparison may be overridden by a
        // parent. Preserve the test until actual pin bindings are known.
        if p.events.len() == 2 {
            if let Action::Branch(Expr::Binary(op, x, y), yes, _) =
                crate::clocking::unwrap_block(&p.code)
            {
                if matches!(op.as_str(), "==" | "!=") && constant_reset(yes, m, f, &lib) {
                    let matches_pin = |pin: &str| {
                        matches!(&**x,Expr::Id(n) if n==pin) || matches!(&**y,Expr::Id(n)if n==pin)
                    };
                    match (matches_pin(&p.events[0].0), matches_pin(&p.events[1].0)) {
                        (true, false) => p.events.swap(0, 1),
                        (false, true) => {}
                        _ => return Err("ambiguous reset comparison".into()),
                    }
                    m.synchronous.push(p);
                    continue;
                }
            }
        }
        let (clock, branches, _) = crate::clocking::split_events(&p)?;
        let event = clock.clone();
        // For an internal reset expression, keep the actual wire in
        // a visible mux instead of pretending it is a primary input.
        if branches.len() == 1
            && (clocks.len() > 1
                || m.names
                    .iter()
                    .any(|d| d.name == branches[0].0 && d.kind == "input"))
            && constant_reset(branches[0].2, m, f, &lib)
        {
            if p.events[0] != event {
                p.events.swap(0, 1);
            }
            m.synchronous.push(p);
            continue;
        }
        let mut control = vec![];
        for (pin, test, yes) in branches {
            let decl = m
                .names
                .iter()
                .find(|v| v.name == pin)
                .ok_or("unknown reset input")?;
            if static_width(&lib, m, f, decl)? != 1 || decl.rows.is_some() {
                return Err("invalid reset width".into());
            }
            let mut values = BTreeMap::new();
            crate::clocking::loads(yes, &mut values)?;
            control.push((test.clone(), values));
        }
        for key in assigned {
            let mut hidden = m
                .names
                .iter_mut()
                .find(|v| v.name == key)
                .ok_or("undeclared load destination")?
                .clone();
            if hidden.rows.is_some() || hidden.kind == "input" {
                return Err("invalid asynchronous destination".into());
            }
            hidden.name = state("q", &key);
            hidden.kind = "reg".into();
            m.names.iter_mut().find(|v| v.name == key).unwrap().init = None;
            if old.insert(key.clone(), hidden.name.clone()).is_some() {
                return Err("conflicting storage".into());
            }
            let mut visible = id(&hidden.name);
            for (test, values) in control.iter().rev() {
                visible = mux(
                    test.clone(),
                    values
                        .get(&key)
                        .ok_or("partial asynchronous assignment")?
                        .clone(),
                    visible,
                );
            }
            m.names.push(hidden);
            m.body.push(Action::Assign(id(&key), visible, false));
        }
        crate::clocking::redirect(&mut p.code, old, false)?;
        p.events = vec![event];
        m.synchronous.push(p);
    }
    Ok(())
}

// Track complete assignments on every path. In a process with several
// outputs a missing write to one word must not make the others latches.
// A guarded self-reference denotes the previous visible value,
// including a self-reference in one side of a nested conditional.
fn holds_word(data: &Expr, key: &str) -> bool {
    match data {
        Expr::Id(name) => name == key,
        Expr::Choice(_, yes, no) => holds_word(yes, key) || holds_word(no, key),
        _ => false,
    }
}
fn fully_written(a: &Action, key: &str) -> bool {
    match a {
        Action::Assign(Expr::Id(n), rhs, _) if n == key => !holds_word(rhs, key),
        Action::Branch(_, x, y) => fully_written(x, key) && fully_written(y, key),
        Action::Covered(_, x) => fully_written(x, key),
        Action::List(xs) => xs.iter().any(|x| fully_written(x, key)),
        _ => false,
    }
}
fn whole_targets(a: &Action, set: &mut BTreeMap<String, bool>) {
    match a {
        Action::Assign(Expr::Id(n), value, _) => {
            *set.entry(n.clone()).or_default() |= holds_word(value, n);
        }
        Action::Branch(_, x, y) => {
            whole_targets(x, set);
            whole_targets(y, set);
        }
        Action::Covered(_, x) => whole_targets(x, set),
        Action::List(xs) => {
            for x in xs {
                whole_targets(x, set);
            }
        }
        _ => {}
    }
}
pub fn lower(lib: &mut Library, f: &Logic, edges: bool) -> Res<()> {
    let empty = Library::new();
    for m in lib.values_mut() {
        if m.names.iter().any(|v| v.name.starts_with("$storage_")) {
            return Err("reserved storage name".into());
        }
        let mut old = BTreeMap::new();
        if !edges {
            synchronous_loads(m, f, &mut old)?;
        }
        let graph = crate::feedback::Muxes::new(m);
        let mut written = BTreeMap::<String, Vec<bool>>::new();
        for item in std::mem::take(&mut m.body) {
            let mut inferred = None;
            let mut cell = None;
            let q = match &item {
                // Never invent state to make an always_comb feedback
                // equation soluble. Leave it for ordinary driver checks.
                Action::Active(events, code, false) if events.is_empty() => {
                    let mut names = BTreeSet::new();
                    crate::elab::writes(code, &mut names)?;
                    if names.len() != 1 {
                        let mut targets = BTreeMap::new();
                        whole_targets(code, &mut targets);
                        let mut defaults = vec![];
                        for (key, self_hold) in targets {
                            if fully_written(code, &key) {
                                continue;
                            }
                            let Some(i) = m.names.iter().position(|d| {
                                d.name == key
                                    && d.rows.is_none()
                                    && (d.kind == "output"
                                        || self_hold && matches!(d.kind.as_str(), "reg" | "logic"))
                            }) else {
                                continue;
                            };
                            let width = static_width(&empty, m, f, &m.names[i])?;
                            if old.contains_key(&key) {
                                return Err(format!("multiple storage drivers for {key}"));
                            }
                            let init = m.names[i].init.take();
                            let q = state("q", &key);
                            old.insert(key.clone(), q.clone());
                            let prev = history(m, q, width, id(&key), init);
                            defaults.push(Action::Assign(id(&key), prev, false));
                        }
                        if !defaults.is_empty() {
                            defaults.push(*code.clone());
                            m.body.push(Action::Active(
                                vec![],
                                Box::new(Action::List(defaults)),
                                false,
                            ));
                            continue;
                        }
                        m.body.push(item);
                        continue;
                    }
                    let key = names.first().unwrap();
                    if array_latch(m, key, code, &mut old, f)? {
                        continue;
                    }
                    let Some((_, true)) = latch(code, key, &id(key), &graph) else {
                        m.body.push(item);
                        continue;
                    };
                    inferred = Some(code);
                    id(key)
                }
                Action::Instance(k, _, params, pins)
                    if matches!(
                        k.trim_start_matches('\\'),
                        "$dlatch"
                            | "$adlatch"
                            | "$dlatchsr"
                            | "$sr"
                            | "$dffsr"
                            | "$dffsre"
                            | "$aldff"
                            | "$aldffe"
                    ) =>
                {
                    let k = k.trim_start_matches('\\');
                    let mut keys = vec!["WIDTH"];
                    let mut ports = vec!["Q"];
                    if k != "$sr" {
                        ports.push("D");
                    }
                    if k.contains("latch") || k.ends_with('e') {
                        keys.push("EN_POLARITY");
                        ports.push("EN");
                    }
                    if k.contains("dff") {
                        keys.push("CLK_POLARITY");
                        ports.push("CLK");
                    }
                    if k.contains("sr") {
                        keys.extend(["SET_POLARITY", "CLR_POLARITY"]);
                        ports.extend(["SET", "CLR"]);
                    }
                    if k == "$adlatch" {
                        keys.extend(["ARST_POLARITY", "ARST_VALUE"]);
                        ports.push("ARST");
                    }
                    if k.starts_with("$aldff") {
                        keys.push("ALOAD_POLARITY");
                        ports.extend(["ALOAD", "AD"]);
                    }
                    let bind = |list: &Vec<(String, Expr)>, names: &[&str]| {
                        let keys: Vec<String> = names.iter().map(|x| x.to_string()).collect();
                        let result = crate::hierarchy::bindings(list.clone(), &keys)?;
                        if result.len() != keys.len() {
                            return Err(format!("missing {k} field"));
                        }
                        Ok(result)
                    };
                    let p = bind(params, &keys)?;
                    let pins = bind(pins, &ports)?;
                    let target = pins["Q"].clone();
                    cell = Some((k, p, pins));
                    target
                }
                _ => {
                    m.body.push(item);
                    continue;
                }
            };
            let key = dest(&q).ok_or("unsupported storage destination")?;
            let decl = m
                .names
                .iter()
                .find(|v| v.name == key)
                .ok_or("undeclared storage")?;
            if decl.rows.is_some() || decl.kind == "input" {
                return Err("invalid storage output".into());
            }
            let width = static_width(&empty, m, f, decl)?;
            let (lo, hi) = match &q {
                Expr::Id(_) => (0, width - 1),
                Expr::Slice(base, index, range) if matches!(&**base, Expr::Id(_)) => {
                    let high = static_value(&empty, m, f, index)?;
                    let low = match range {
                        None => high,
                        Some((kind, b)) if kind == ":" => static_value(&empty, m, f, b)?,
                        _ => return Err("unsupported storage slice".into()),
                    };
                    (low, high)
                }
                _ => return Err("invalid storage target".into()),
            };
            let mask = written
                .entry(key.to_owned())
                .or_insert_with(|| vec![false; width]);
            if hi >= width || lo > hi || mask[lo..=hi].iter().any(|b| *b) {
                return Err("overlapping or invalid storage outputs".into());
            }
            mask[lo..=hi].fill(true);
            if !old.contains_key(key) {
                let init = m
                    .names
                    .iter_mut()
                    .find(|v| v.name == key)
                    .unwrap()
                    .init
                    .take();
                let Expr::Id(name) = history(m, state("q", key), width, id(key), init) else {
                    unreachable!()
                };
                old.insert(key.to_owned(), name);
            }
            let mut prev = q.clone();
            rename(&mut prev, &old[key]);
            let visible = if let Some(code) = inferred {
                latch(code, key, &prev, &graph)
                    .ok_or("incomplete latch tree")?
                    .0
            } else {
                let (kind, p, pins) = cell.unwrap();
                let n = static_value(&empty, m, f, &p["WIDTH"])?;
                if n != hi - lo + 1 {
                    return Err("storage output width mismatch".into());
                }
                let mut polarities = BTreeMap::new();
                for (key, param) in p.iter().filter(|(key, _)| key.ends_with("_POLARITY")) {
                    let high = match static_value(&empty, m, f, param)? {
                        0 => false,
                        1 => true,
                        _ => return Err(format!("invalid {key}")),
                    };
                    polarities.insert(key.as_str(), high);
                }
                let active = |name: &str| -> Res<Expr> {
                    let src = pins[name].clone();
                    Ok(if polarities[format!("{name}_POLARITY").as_str()] {
                        src
                    } else {
                        invert(src)
                    })
                };
                let clocked = pins.contains_key("CLK");
                let mut data = pins.get("D").cloned().unwrap_or_else(|| prev.clone());
                if pins.contains_key("EN") {
                    data = mux(
                        active("EN")?,
                        data,
                        if clocked { q.clone() } else { prev.clone() },
                    );
                }
                let force = |data: Expr| -> Res<Expr> {
                    if kind == "$adlatch" {
                        Ok(mux(active("ARST")?, p["ARST_VALUE"].clone(), data))
                    } else if pins.contains_key("ALOAD") {
                        Ok(mux(active("ALOAD")?, pins["AD"].clone(), data))
                    } else if pins.contains_key("SET") {
                        Ok(sr(data, active("SET")?, active("CLR")?, edges || clocked))
                    } else {
                        Ok(data)
                    }
                };
                if !clocked {
                    force(data)?
                } else if edges {
                    let clk = pins["CLK"].clone();
                    let high = polarities["CLK_POLARITY"];
                    let level = |v| id(if v { "1'b1" } else { "1'b0" });
                    let suffix = if n == width {
                        key.to_owned()
                    } else {
                        format!("{key}_{lo}")
                    };
                    let last = history(m, state("clk", &suffix), 1, clk.clone(), Some(level(high)));
                    let primary = matches!(&clk,Expr::Id(pin) if m.names.iter().any(|v|v.name==*pin&&v.kind=="input"));
                    let eq = if f.gold_x && primary { "==" } else { "===" };
                    let edge = op("&", op(eq, last, level(!high)), op(eq, clk, level(high)));
                    let captured = history(m, state("d", &suffix), n, force(data)?, Some(id("0")));
                    force(mux(edge, captured, prev))?
                } else {
                    if n != width {
                        return Err("partial async2sync clocked word".into());
                    }
                    let d = force(data)?;
                    let visible = force(prev.clone())?;
                    let update = m.synchronous.last_mut().ok_or("missing state history")?;
                    let Action::Assign(dst, src, _) = &mut update.code else {
                        return Err("invalid state history".into());
                    };
                    if *dst != prev {
                        return Err("mismatched state history".into());
                    }
                    *src = d;
                    visible
                }
            };
            m.body.push(Action::Assign(q, visible, false));
        }
        if written.values().any(|bits| bits.contains(&false)) {
            return Err("partially driven storage word".into());
        }
        if !old.is_empty() {
            for a in &mut m.start {
                crate::clocking::redirect(a, &old, true)?;
            }
        }
    }
    Ok(())
}

// Resolve mixed source-level ports before separating the clock domains.
// Yosys numbers the last process first. Within a process a later
// assignment has priority. Unsupported shapes fail before a second
// driver can be installed on the same word.
pub fn mixed_writes(lib: &mut Library, f: &Logic, order: Option<bool>) -> Res<()> {
    struct Intent {
        en: Expr,
        addr: Expr,
        data: Expr,
        slice: Option<(Expr, Option<(String, Box<Expr>)>)>,
    }
    fn decode(code: &Action, key: &str, enable: Expr, out: &mut Vec<Intent>) -> Res<()> {
        match code {
            Action::List(items) => {
                for a in items {
                    decode(a, key, enable.clone(), out)?;
                }
            }
            Action::Branch(c, yes, no) => {
                decode(yes, key, op("&&", enable.clone(), c.clone()), out)?;
                decode(
                    no,
                    key,
                    op("&&", enable, Expr::Unary("!".into(), Box::new(c.clone()))),
                    out,
                )?;
            }
            Action::Assign(Expr::Slice(base, addr, None), data, _) if **base == id(key) => {
                out.push(Intent {
                    en: enable,
                    addr: *addr.clone(),
                    data: data.clone(),
                    slice: None,
                });
            }
            Action::Assign(Expr::Slice(parent, idx, range), data, _) => {
                let Expr::Slice(base, addr, None) = &**parent else {
                    return Err("invalid partial memory destination".into());
                };
                if **base != id(key) {
                    return Err("write spans unrelated memories".into());
                }
                out.push(Intent {
                    en: enable,
                    addr: *addr.clone(),
                    data: data.clone(),
                    slice: Some((*idx.clone(), range.clone())),
                });
            }
            _ => return Err(format!("mixed port of {key} requires a guarded word write")),
        }
        Ok(())
    }
    let empty = Library::new();
    for m in lib.values_mut() {
        let arrays: BTreeSet<_> = m
            .names
            .iter()
            .filter(|d| d.rows.is_some())
            .map(|d| d.name.clone())
            .collect();
        if arrays.is_empty() {
            continue;
        }
        let mut writers = BTreeMap::<String, Vec<(usize, bool, usize)>>::new();
        for (&i, &slot) in &m.active_positions {
            let mut targets = BTreeSet::new();
            let Some(Action::Active(_, code, _)) = m.body.get(i) else {
                continue;
            };
            crate::elab::writes(code, &mut targets)?;
            for name in targets.intersection(&arrays) {
                writers
                    .entry(name.clone())
                    .or_default()
                    .push((slot, false, i));
            }
        }
        if order == Some(true) {
            for key in &arrays {
                writers.entry(key.clone()).or_default();
            }
        }
        if writers.is_empty() {
            continue;
        }
        for (i, p) in m.synchronous.iter().enumerate() {
            let mut targets = BTreeSet::new();
            crate::elab::writes(&p.code, &mut targets)?;
            for key in targets {
                if let Some(ports) = writers.get_mut(&key) {
                    ports.push((i, true, i));
                }
            }
        }
        let mut old = BTreeMap::new();
        let mut remove = BTreeSet::new();
        for (name, mut ports) in writers {
            // Ports with unrelated clocks are sampled separately before
            // formal mapping. Use the same interface as packed RTLIL.
            if ports.iter().all(|p| p.1) {
                let events: BTreeSet<_> = ports
                    .iter()
                    .flat_map(|p| m.synchronous[p.2].events.iter())
                    .collect();
                if ports.len() < 2 || events.len() < 2 {
                    continue;
                }
            }
            if !ports.iter().any(|t| t.1)
                && (order.is_none()
                    || ports.len() == 1
                        && matches!(&m.body[ports[0].2],Action::Active(_,body,_) if matches!(&**body,Action::Branch(_,yes,_) if matches!(&**yes,Action::Assign(Expr::Slice(base,_,None),_,_) if **base==id(&name)))))
            {
                continue;
            }
            let sample = order.ok_or("mixed write ports need explicit memory_map -formal")?;
            let mut prior = m.names.iter().find(|v| v.name == name).unwrap().clone();
            let width = static_width(&empty, m, f, &prior)?;
            let (lo, hi) = prior.rows.as_ref().unwrap();
            let (a, b) = (
                static_value(&empty, m, f, lo)?,
                static_value(&empty, m, f, hi)?,
            );
            let high = a.max(b);
            if high > 1_048_576 || a.abs_diff(b) >= 8192 {
                return Err("mixed memory bounds".into());
            }
            let abits = (usize::BITS - high.leading_zeros()).max(1) as usize;
            let prefix = format!("$memory_{name}");
            prior.name = format!("{prefix}_hold");
            prior.kind = "reg".into();
            old.insert(name.clone(), prior.name.clone());
            ports.sort_unstable();
            let mut updates = vec![];
            for &(_, clocked, i) in ports.iter().rev() {
                let mut tx = vec![];
                let clock = if clocked {
                    let p = &m.synchronous[i];
                    let [event] = p.events.as_slice() else {
                        return Err("ambiguous mixed memory clock".into());
                    };
                    let mut code = p.code.clone();
                    crate::hierarchy::expand_writes(&mut code, &empty, m, f, &mut 8192)?;
                    decode(&code, &name, id("1'b1"), &mut tx)?;
                    remove.insert(i);
                    Some(event.clone())
                } else {
                    let Action::Active(_, body, _) = &m.body[i] else {
                        return Err("missing asynchronous write".into());
                    };
                    let mut code = *body.clone();
                    crate::hierarchy::expand_writes(&mut code, &empty, m, f, &mut 8192)?;
                    decode(&code, &name, id("1'b1"), &mut tx)?;
                    m.body[i] = Action::List(vec![]);
                    None
                };
                for Intent {
                    mut en,
                    mut addr,
                    mut data,
                    slice,
                } in tx
                {
                    if updates.len() >= 16
                        || (updates.len() + 1) * (a.abs_diff(b) + 1) * width > 65536
                    {
                        return Err("mixed port expansion limit".into());
                    }
                    let mut lanes = None;
                    if let Some((idx, range)) = slice {
                        // Target and write mask undergo the same part selection.
                        // The inactive lanes never become visible.
                        let root = format!("{prefix}_lane{}", updates.len());
                        let mut part = |suffix: &str, initial: Expr, rhs: Expr| {
                            let name = format!("{root}_{suffix}");
                            m.names.push(port("reg", name.clone(), width));
                            let value = id(&name);
                            let target = Expr::Slice(
                                Box::new(value.clone()),
                                Box::new(idx.clone()),
                                range.clone(),
                            );
                            m.body.push(Action::Active(
                                vec![],
                                Box::new(Action::List(vec![
                                    Action::Assign(value.clone(), initial, false),
                                    Action::Assign(target, rhs, false),
                                ])),
                                true,
                            ));
                            value
                        };
                        data = part("data", id("'x"), data);
                        lanes = Some(part("mask", id("'0"), id("'1")));
                    }
                    if let Some((pin, pos)) = clock.as_ref().filter(|_| sample) {
                        let root = format!("{prefix}_sample{}", updates.len());
                        let primary = m
                            .names
                            .iter()
                            .find(|v| v.name == *pin)
                            .ok_or("missing write clock")?;
                        if primary.rows.is_some() || static_width(&empty, m, f, primary)? != 1 {
                            return Err("non-scalar write clock".into());
                        }
                        let eq = if f.gold_x && primary.kind == "input" {
                            "=="
                        } else {
                            "==="
                        };
                        let val = |p| id(if p { "1'b1" } else { "1'b0" });
                        let past = history(m, format!("{root}_clk"), 1, id(pin), Some(val(*pos)));
                        let fire = op("&&", op(eq, past, val(!*pos)), op(eq, id(pin), val(*pos)));
                        addr = history(
                            m,
                            format!("{root}_a"),
                            abits,
                            mux(en.clone(), addr, id("'x")),
                            None,
                        );
                        data = history(
                            m,
                            format!("{root}_d"),
                            width,
                            mux(en.clone(), data, id("'x")),
                            None,
                        );
                        let mask = match lanes {
                            Some(selected) => mux(en, selected, id("'0")),
                            None => Expr::Repeat(Box::new(id(&width.to_string())), Box::new(en)),
                        };
                        let active = history(m, format!("{root}_e"), width, mask, None);
                        en = fire;
                        lanes = Some(active);
                    }
                    updates.push((en, addr, data, lanes));
                }
            }
            let mut store = vec![];
            for index in a.min(b)..=high {
                let row = |key: &str| {
                    Expr::Slice(Box::new(id(key)), Box::new(id(&index.to_string())), None)
                };
                let mut data = row(&prior.name);
                for (i, (en, addr, word, lanes)) in updates.iter().enumerate() {
                    let hit = op(
                        "&&",
                        en.clone(),
                        op("==", addr.clone(), id(&index.to_string())),
                    );
                    if let Some(mask) = lanes {
                        // The induction boundary ranges over arbitrary masks.
                        // Don't assume the stored enable bits are all equal.
                        let stage = format!("{prefix}_prior_{index}_{i}");
                        m.names.push(port("wire", stage.clone(), width));
                        m.body.push(Action::Assign(id(&stage), data, false));
                        let slice = |x: Expr, j: usize| {
                            Expr::Slice(Box::new(x), Box::new(id(&j.to_string())), None)
                        };
                        data = Expr::Join(
                            (0..width)
                                .rev()
                                .map(|j| {
                                    let valid = op("&&", hit.clone(), slice(mask.clone(), j));
                                    mux(valid, slice(word.clone(), j), slice(id(&stage), j))
                                })
                                .collect(),
                        );
                    } else {
                        data = mux(hit, word.clone(), data);
                    }
                }
                m.body.push(Action::Assign(row(&name), data, false));
                store.push(Action::Assign(row(&prior.name), row(&name), true));
            }
            m.names.push(prior);
            m.synchronous.push(Process {
                events: vec![("$global_clock".into(), true)],
                code: Action::List(store),
            });
        }
        if !old.is_empty() {
            let mut idx = 0;
            m.synchronous.retain(|_| {
                idx += 1;
                !remove.contains(&(idx - 1))
            });
            for a in &mut m.start {
                crate::clocking::redirect(a, &old, true)?;
            }
        }
    }
    Ok(())
}
