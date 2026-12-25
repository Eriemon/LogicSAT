//! Sample single-bit edge-triggered processes on a common discrete timebase.
//! Normalize polarities at the pin before recording old control values.
use crate::cells::port;
use crate::elab::{static_value, Library};
use crate::logic::Logic;
use crate::rtl::{Action, Expr, Module, Process, Res};
use std::collections::BTreeMap;

#[derive(Clone)]
pub enum Step {
    Count(String, usize),
    Save(String, bool),
    Map,
    Import(String, String),
}

#[derive(Clone)]
struct BitCell {
    clk: (String, bool),
    output: Expr,
    data: Expr,
    // Highest priority first. A native SET/CLR cell has no priority.
    resets: Vec<(String, bool, bool)>,
    simultaneous_x: bool,
}
fn value(on: bool) -> Expr {
    Expr::Id(if on { "1'b1" } else { "1'b0" }.into())
}
fn bin(op: &str, a: Expr, b: Expr) -> Expr {
    Expr::Binary(op.into(), Box::new(a), Box::new(b))
}
fn select(c: Expr, t: Expr, e: Expr) -> Expr {
    Expr::Choice(Box::new(c), Box::new(t), Box::new(e))
}
pub(crate) fn unwrap_block(mut a: &Action) -> &Action {
    while let Action::List(items) = a {
        if items.len() != 1 {
            break;
        }
        a = &items[0];
    }
    a
}
fn collect(m: &Module, f: &Logic) -> Res<Vec<BitCell>> {
    if !m.start.is_empty() || m.names.iter().any(|d| d.init.is_some()) {
        return Err("clock conversion requires explicitly uninitialized scalar storage".into());
    }
    let mut cells = vec![];
    let empty = Library::new();
    for p in &m.synchronous {
        let (clk, mut asyncs) = (p.events[0].clone(), p.events[1..].to_vec());
        let mut action = unwrap_block(&p.code);
        let mut resets = vec![];
        let mut destinations = vec![];
        while let Action::Branch(test, yes, no) = action {
            let (name, active) = match test {
                Expr::Id(n) => (n.clone(), true),
                Expr::Unary(op, v) if op == "!" || op == "~" => {
                    let Expr::Id(n) = &**v else {
                        return Err("non-scalar async control".into());
                    };
                    (n.clone(), false)
                }
                _ => return Err("expected a scalar asynchronous input".into()),
            };
            let i = asyncs
                .iter()
                .position(|(n, pol)| n == &name && *pol == active)
                .ok_or("control and sensitivity mismatch")?;
            asyncs.remove(i);
            let Action::Assign(q, x, true) = unwrap_block(yes) else {
                return Err("expected asynchronous assignment".into());
            };
            let constant = static_value(&empty, m, f, x)?;
            if constant > 1 {
                return Err("non-bit reset".into());
            }
            resets.push((name, active, constant == 1));
            destinations.push(q);
            action = unwrap_block(no);
        }
        let Action::Assign(q, d, true) = action else {
            return Err("expected edge assignment".into());
        };
        if !asyncs.is_empty()
            || destinations.iter().any(|o| *o != q)
            || resets.len() > 2
            || (resets.len() == 2 && resets[0].2 == resets[1].2)
        {
            return Err("unsupported asynchronous controls".into());
        }
        cells.push(BitCell {
            clk,
            output: q.clone(),
            data: d.clone(),
            resets,
            simultaneous_x: false,
        });
    }
    for a in &m.body {
        let Action::Instance(kind, _, args, ports) = a else {
            return Err("expected a pure bank of clocked cells".into());
        };
        if kind.trim_start_matches('\\') != "$dffsr" {
            return Err(format!("unsupported clock cell {kind}"));
        }
        let bind = |list: &Vec<(String, Expr)>, labels: &[&str]| {
            crate::hierarchy::bindings(
                list.clone(),
                &labels.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
            )
        };
        let p = bind(
            args,
            &["WIDTH", "CLK_POLARITY", "SET_POLARITY", "CLR_POLARITY"],
        )?;
        let pins = bind(ports, &["CLK", "SET", "CLR", "D", "Q"])?;
        if p.len() != 4 || pins.len() != 5 || static_value(&empty, m, f, &p["WIDTH"])? != 1 {
            return Err("expected single-bit dffsr".into());
        }
        let ctl = |pin: &str| -> Res<(String, bool)> {
            let Expr::Id(id) = &pins[pin] else {
                return Err("expected control name".into());
            };
            let bit = static_value(&empty, m, f, &p[&format!("{pin}_POLARITY")])?;
            if bit > 1 {
                return Err("non-binary polarity".into());
            }
            Ok((id.clone(), bit == 1))
        };
        let (s, sp) = ctl("SET")?;
        let (r, rp) = ctl("CLR")?;
        cells.push(BitCell {
            clk: ctl("CLK")?,
            output: pins["Q"].clone(),
            data: pins["D"].clone(),
            resets: vec![(r, rp, false), (s, sp, true)],
            simultaneous_x: true,
        });
    }
    if cells.is_empty() {
        return Err("no clock cells".into());
    }
    for cell in &cells {
        let scalar = |name: &str| {
            m.names.iter().any(|x| {
                x.name == name && x.rows.is_none() && x.packed.is_none() && x.kind == "input"
            })
        };
        if !scalar(&cell.clk.0)
            || cell.resets.iter().any(|(n, _, _)| !scalar(n))
            || !matches!(&cell.data,Expr::Id(n) if scalar(n))
        {
            return Err("expected scalar data and controls".into());
        }
        match &cell.output {
            Expr::Id(n)
                if m.names
                    .iter()
                    .any(|d| d.name == *n && d.packed.is_none() && d.kind == "output") => {}
            Expr::Slice(base, i, None) if matches!(&**base,Expr::Id(n) if m.names.iter().any(|d|d.name==*n && d.kind=="output")) =>
            {
                static_value(&empty, m, f, i)?;
            }
            _ => return Err("expected one output bit per clocked assignment".into()),
        }
    }
    Ok(cells)
}

fn cell_name(c: &BitCell, fine: bool) -> String {
    let polarity = |p| if p { 'P' } else { 'N' };
    if !fine {
        return ["$dff", "$adff", "$dffsr"][c.resets.len()].into();
    }
    let clk = polarity(c.clk.1);
    match c.resets.as_slice() {
        [] => format!("$_DFF_{clk}_"),
        [(_, pol, val)] => format!("$_DFF_{clk}{}{}_", polarity(*pol), *val as u8),
        pair => {
            let pin = |v| polarity(pair.iter().find(|x| x.2 == v).unwrap().1);
            format!("$_DFFSR_{clk}{}{}_", pin(true), pin(false))
        }
    }
}

fn convert(src: &Module, cells: &[BitCell], fine: bool) -> Module {
    let mut m = src.clone();
    m.body.clear();
    m.synchronous.clear();
    let tick = "$sample_tick".to_string();
    m.names.push(port("input", tick.clone(), 1));
    let mut updates = vec![];
    for (index, c) in cells.iter().enumerate() {
        let mut previous = |role: &str, signal: Expr, init: Option<bool>| {
            let id = format!("$old_{index}_{role}");
            let mut d = port("reg", id.clone(), 1);
            d.init = init.map(value);
            m.names.push(d);
            updates.push(Action::Assign(Expr::Id(id.clone()), signal, true));
            Expr::Id(id)
        };
        let q = previous("q", c.output.clone(), None);
        let d = previous("d", c.data.clone(), Some(false));
        let clk = Expr::Id(c.clk.0.clone());
        let last = previous("clock", clk.clone(), Some(c.clk.1));
        // Express the two versions as a pair of pin tests and as a
        // two-bit transition code respectively.
        let edge = if fine {
            bin(
                "===",
                Expr::Join(vec![last, clk]),
                Expr::Id(if c.clk.1 { "2'b01" } else { "2'b10" }.into()),
            )
        } else {
            bin(
                "&",
                bin("===", last, value(!c.clk.1)),
                bin("===", clk, value(c.clk.1)),
            )
        };
        let mut result = select(edge, d, q);
        let mut controls = vec![];
        for (j, (n, p, v)) in c.resets.iter().enumerate() {
            let signal = Expr::Id(n.clone());
            let active = if *p {
                signal
            } else {
                Expr::Unary("!".into(), Box::new(signal))
            };
            let prior = previous(&format!("control{j}"), active.clone(), Some(false));
            controls.push(([prior, active], *v));
        }
        for phase in 0..2 {
            for (ctrl, v) in controls.iter().rev() {
                result = select(ctrl[phase].clone(), value(*v), result);
            }
            if c.simultaneous_x {
                let both = bin(
                    "&",
                    controls[0].0[phase].clone(),
                    controls[1].0[phase].clone(),
                );
                result = select(both, Expr::Id("1'bx".into()), result);
            }
        }
        m.body.push(Action::Assign(c.output.clone(), result, false));
    }
    m.synchronous.push(Process {
        events: vec![(tick, true)],
        code: Action::List(updates),
    });
    m
}

pub fn apply(lib: &mut Library, ops: &[Step], f: &Logic) -> Res<()> {
    if lib.len() != 1 {
        return Err("select a single clocked module".into());
    }
    let (top, module) = lib.first_key_value().unwrap();
    let cells = collect(module, f)?;
    let mut saved = BTreeMap::new();
    let mut fine = false;
    let mut current = true;
    let mut imports = BTreeMap::new();
    for op in ops {
        match op {
            Step::Count(kind, n) if current => {
                let count = cells.iter().filter(|c| cell_name(c, fine) == *kind).count();
                if count != *n {
                    return Err(format!("expected {n} {kind} cells, found {count}"));
                }
            }
            Step::Map if current => fine = true,
            Step::Save(tag, stash) if current => {
                if saved.insert(tag, fine).is_some() {
                    return Err("duplicate saved design".into());
                }
                current = !*stash;
            }
            Step::Import(tag, name) if !current => {
                let mode = *saved.get(tag).ok_or("missing design snapshot")?;
                if imports.insert(name.clone(), mode).is_some() {
                    return Err("duplicate import".into());
                }
            }
            _ => return Err("inconsistent clock conversion commands".into()),
        }
    }
    if current {
        imports.insert(top.clone(), fine);
    }
    if imports.is_empty() {
        return Err("no clocked design selected".into());
    }
    let converted = imports
        .into_iter()
        .map(|(name, mode)| (name, convert(module, &cells, mode)))
        .collect();
    *lib = converted;
    Ok(())
}

// Redirect only written state. All RHS references still see the same
// pre-edge visible values, even for coincident edges in different domains.
pub(crate) fn redirect(
    code: &mut Action,
    rename: &BTreeMap<String, String>,
    initial: bool,
) -> Res<()> {
    fn target(e: &mut Expr, names: &BTreeMap<String, String>, initial: bool) -> Res<()> {
        match e {
            Expr::Id(id) => {
                if let Some(next) = names.get(id) {
                    *id = next.clone();
                } else if !initial {
                    return Err(format!("missing sampled destination {id}"));
                }
            }
            Expr::Slice(base, ..) => target(base, names, initial)?,
            Expr::Join(parts) => {
                for part in parts {
                    target(part, names, initial)?;
                }
            }
            _ => return Err("invalid sampled destination".into()),
        }
        Ok(())
    }
    match code {
        Action::List(actions) => {
            for item in actions {
                redirect(item, rename, initial)?;
            }
        }
        Action::Branch(_, a, b) => {
            redirect(a, rename, initial)?;
            redirect(b, rename, initial)?;
        }
        Action::Covered(_, inner) | Action::Loop(_, _, _, _, inner, _) => {
            redirect(inner, rename, initial)?
        }
        Action::Assign(dest, _, later) if *later || initial => target(dest, rename, initial)?,
        Action::Property(..) if !initial => {}
        _ => return Err("clock conversion requires nonblocking storage assignments".into()),
    }
    Ok(())
}

pub(crate) fn loads(code: &Action, values: &mut BTreeMap<String, Expr>) -> Res<()> {
    match code {
        Action::List(items) => {
            for item in items {
                loads(item, values)?;
            }
        }
        Action::Assign(Expr::Id(key), data, true) => {
            if values.insert(key.clone(), data.clone()).is_some() {
                return Err("duplicate asynchronous load".into());
            }
        }
        _ => return Err("asynchronous branch must load complete registers".into()),
    }
    Ok(())
}

// Sensitivity-list order is independent of control priority. Consume
// the outer tests in program order. The one unmatched edge is the clock.
pub(crate) fn split_events(
    process: &Process,
) -> Res<(&(String, bool), Vec<(&str, &Expr, &Action)>, &Action)> {
    let mut pending: Vec<_> = process.events.iter().collect();
    let mut body = &process.code;
    let mut controls = vec![];
    while pending.len() > 1 {
        let Action::Branch(cond, yes, no) = unwrap_block(body) else {
            return Err("unmatched asynchronous event".into());
        };
        let (pin, active) = match cond {
            Expr::Id(id) => (id, true),
            Expr::Unary(op, n) if op == "!" || op == "~" => {
                let Expr::Id(id) = &**n else {
                    return Err("complex asynchronous condition".into());
                };
                (id, false)
            }
            _ => return Err("expected one asynchronous control".into()),
        };
        let j = pending
            .iter()
            .position(|(id, edge)| id == pin && *edge == active)
            .ok_or("control and sensitivity mismatch")?;
        pending.remove(j);
        controls.push((pin.as_str(), cond, &**yes));
        body = no;
    }
    let clock = pending.pop().ok_or("missing clock")?;
    if controls.iter().any(|(name, _, _)| *name == clock.0) {
        return Err("ambiguous data clocks".into());
    }
    Ok((clock, controls, body))
}

fn history(m: &mut Module, updates: &mut Vec<Action>, key: String, src: Expr, init: bool) -> Expr {
    let mut decl = port("reg", key.clone(), 1);
    decl.init = Some(value(init));
    m.names.push(decl);
    let dest = Expr::Id(key);
    updates.push(Action::Assign(dest.clone(), src, true));
    dest
}

// A clocked check observes the pre-edge predicate only when the event
// fires. A branch that didn't execute leaves a vacuous true sample.
fn sample_checks(
    op: &mut Action,
    m: &mut Module,
    updates: &mut Vec<Action>,
    edge: &Expr,
) -> Res<()> {
    match op {
        Action::List(steps) => {
            for item in steps {
                sample_checks(item, m, updates, edge)?;
            }
        }
        Action::Branch(_, hi, lo) => {
            sample_checks(hi, m, updates, edge)?;
            sample_checks(lo, m, updates, edge)?;
        }
        Action::Covered(_, code) => sample_checks(code, m, updates, edge)?,
        Action::Property(assertion, test) => {
            let id = format!("$history_check_{}", m.names.len());
            let mut reg = port("reg", id.clone(), 1);
            reg.init = Some(value(true));
            m.names.push(reg);
            let valid = Expr::Id(id);
            updates.push(Action::Assign(valid.clone(), value(true), true));
            m.body.push(Action::Property(
                *assertion,
                select(edge.clone(), valid.clone(), value(true)),
            ));
            *op = Action::Assign(valid, Expr::Unary("|".into(), Box::new(test.clone())), true);
        }
        Action::Loop(..) => return Err("sampled procedural loops require static expansion".into()),
        Action::Assign(..) => {}
        _ => return Err("invalid clocked statement".into()),
    }
    Ok(())
}

// Lower word registers and memories on one common discrete timebase. An
// explicit clock can itself be driven by combinational logic or another FF.
struct Writer {
    edge: Expr,
    mask: String,
    data: String,
}
fn row(id: &str, index: usize) -> Expr {
    Expr::Slice(
        Box::new(Expr::Id(id.into())),
        Box::new(Expr::Id(index.to_string())),
        None,
    )
}

// Mirror exactly the memory assignments and branch conditions. The mask
// follows partial writes and is cleared before every sample.
fn write_mask(code: &Action, masks: &BTreeMap<String, String>) -> Res<Action> {
    let empty = || Action::List(vec![]);
    Ok(match code {
        Action::List(group) => Action::List(
            group
                .iter()
                .map(|a| write_mask(a, masks))
                .collect::<Res<_>>()?,
        ),
        Action::Branch(test, t, e) => Action::Branch(
            test.clone(),
            Box::new(write_mask(t, masks)?),
            Box::new(write_mask(e, masks)?),
        ),
        Action::Assign(dst, _, true) => {
            let mut written = std::collections::BTreeSet::new();
            crate::elab::writes(code, &mut written)?;
            if written.iter().all(|id| !masks.contains_key(id)) {
                empty()
            } else {
                let mut copy = Action::Assign(dst.clone(), Expr::Id("'1".into()), true);
                redirect(&mut copy, masks, false)?;
                copy
            }
        }
        Action::Property(..) => empty(),
        _ => return Err("complex write mask requires explicit port lowering".into()),
    })
}

pub fn sample_module(lib: &mut Library, top: &str, f: &Logic, formal_memory: bool) -> Res<()> {
    let mut m = lib.remove(top).ok_or("missing clocked top")?;
    let mut processes = std::mem::take(&mut m.synchronous);
    for p in &mut processes {
        if !p.events.iter().any(|(k, _)| k == "$global_clock") {
            crate::hierarchy::expand_writes(&mut p.code, lib, &m, f, &mut 8192)?;
        }
    }
    m.synchronous = processes;
    crate::storage::split_slices(&mut m, lib, f)?;
    let mut old = BTreeMap::new();
    let mut updates = vec![];
    if m.names
        .iter()
        .any(|d| d.name.starts_with("$history_") || d.name == "$global_clock")
    {
        return Err("reserved sampled state name".into());
    }
    let mut count = BTreeMap::new();
    for proc in &m.synchronous {
        let mut dest = std::collections::BTreeSet::new();
        crate::elab::writes(&proc.code, &mut dest)?;
        for key in dest {
            *count.entry(key).or_insert(0usize) += 1;
        }
    }
    let mut ports: BTreeMap<String, Vec<Writer>> = BTreeMap::new();
    // Independent processes have no order. Stable numbering aligns
    // history signals across source and proc exports. A shared memory
    // retains its original, priority-bearing write-port order.
    if count.values().all(|&n| n == 1) {
        m.synchronous.sort_by_cached_key(|proc| {
            let mut names = std::collections::BTreeSet::new();
            let _ = crate::elab::writes(&proc.code, &mut names);
            (names, proc.events.clone())
        });
    }
    for (index, mut process) in std::mem::take(&mut m.synchronous).into_iter().enumerate() {
        let mut names = std::collections::BTreeSet::new();
        crate::elab::writes(&process.code, &mut names)?;
        if process.events.len() > 1 && names.is_empty() {
            // Concurrent event controls on checks form one union. Sample
            // the original enable and predicate only once, even on ties.
            let mut fire = value(false);
            for (i, (pin, pol)) in process.events.iter().enumerate() {
                let signal = m
                    .names
                    .iter()
                    .find(|d| &d.name == pin)
                    .ok_or("missing check event")?;
                if signal.rows.is_some() || crate::elab::static_width(lib, &m, f, signal)? != 1 {
                    return Err("non-scalar trigger".into());
                }
                let primary = signal.kind == "input";
                let src = Expr::Id(pin.clone());
                let prev = history(
                    &mut m,
                    &mut updates,
                    format!("$history_check_clk_{index}_{i}"),
                    src.clone(),
                    *pol,
                );
                let eq = if f.gold_x && primary { "==" } else { "===" };
                let rising = bin("&", bin(eq, prev, value(!pol)), bin(eq, src, value(*pol)));
                fire = bin("|", fire, rising);
            }
            sample_checks(&mut process.code, &mut m, &mut updates, &fire)?;
            updates.push(process.code);
            continue;
        }
        let ((clk, pol), conditions, body) = split_events(&process)?;
        let grouped = !conditions.is_empty() && names.len() == 1;
        if clk == "$global_clock" {
            updates.push(process.code);
            continue;
        }
        let width = m
            .names
            .iter()
            .find(|v| v.name == *clk)
            .ok_or("missing clock net")?;
        if width.rows.is_some() || crate::elab::static_width(lib, &m, f, width)? != 1 {
            return Err("expected one clock bit".into());
        }
        let primary = width.kind == "input";
        let clk = Expr::Id(clk.clone());
        let prev = history(
            &mut m,
            &mut updates,
            if grouped {
                crate::storage::state("clk", names.first().unwrap())
            } else {
                format!("$history_clk_{index}")
            },
            clk.clone(),
            *pol,
        );
        // Only a binary primary clock can use ordinary equality in the
        // monotone EQY relation. Unknown-capable clocks require exact edges.
        let eq = if f.gold_x && primary { "==" } else { "===" };
        let edge = bin("&", bin(eq, prev, value(!pol)), bin(eq, clk, value(*pol)));
        let mut controls = vec![];
        for (pin, cond, yes) in conditions {
            let ctl = m
                .names
                .iter()
                .find(|v| v.name == *pin)
                .ok_or("missing asynchronous net")?;
            if ctl.rows.is_some() || crate::elab::static_width(lib, &m, f, ctl)? != 1 {
                return Err("expected scalar asynchronous control".into());
            }
            let mut vals = BTreeMap::new();
            loads(yes, &mut vals)?;
            controls.push((cond.clone(), vals));
        }
        let mut sample = BTreeMap::new();
        let mut masks = BTreeMap::new();
        for name in names {
            let decl = m
                .names
                .iter_mut()
                .find(|d| d.name == name)
                .ok_or("undeclared state")?;
            if decl.inner.is_some()
                || matches!(
                    decl.kind.as_str(),
                    "input" | "anyinit" | "anyseq" | "anyconst"
                )
            {
                return Err("invalid clocked storage kind".into());
            }
            let mut q = decl.clone();
            q.name = if grouped {
                crate::storage::state("q", &name)
            } else {
                format!("$history_q_{}", old.len())
            };
            q.kind = "reg".into();
            decl.init = None;
            let mut d = q.clone();
            d.name = if grouped {
                crate::storage::state("d", &name)
            } else {
                format!("$history_d_{}", old.len())
            };
            d.init = if d.rows.is_none() {
                Some(value(false))
            } else {
                None
            };
            let shared = count[&name] > 1;
            if shared {
                if !formal_memory || d.rows.is_none() {
                    return Err(format!(
                        "multiple writers for {name} require formal memory mapping"
                    ));
                }
                let slot = m.names.len();
                d.name = format!("$history_port_{slot}");
                let mut mask = d.clone();
                mask.name = format!("$history_enable_{slot}");
                masks.insert(name.clone(), mask.name.clone());
                ports.entry(name.clone()).or_default().push(Writer {
                    edge: edge.clone(),
                    mask: mask.name.clone(),
                    data: d.name.clone(),
                });
                m.names.push(mask);
            }
            let first = !old.contains_key(&name);
            if first {
                old.insert(name.clone(), q.name.clone());
            } else {
                q.name = old[&name].clone();
            }
            sample.insert(name.clone(), d.name.clone());
            let rows = if let Some((first, last)) = &q.rows {
                if !controls.is_empty() {
                    return Err("asynchronous array load".into());
                }
                let a = static_value(lib, &m, f, first)?;
                let b = static_value(lib, &m, f, last)?;
                if a.abs_diff(b) >= 8192 {
                    return Err("sampled memory too large".into());
                }
                (a.min(b)..=a.max(b)).map(Some).collect::<Vec<_>>()
            } else {
                vec![None]
            };
            for row in rows {
                let access = |key: &str| match row {
                    None => Expr::Id(key.into()),
                    Some(i) => Expr::Slice(
                        Box::new(Expr::Id(key.into())),
                        Box::new(Expr::Id(i.to_string())),
                        None,
                    ),
                };
                let visible = access(&name);
                let prev = access(&q.name);
                let data = access(&d.name);
                if first {
                    updates.push(Action::Assign(prev.clone(), visible.clone(), true));
                }
                if shared {
                    updates.push(Action::Assign(access(&masks[&name]), value(false), true));
                    updates.push(Action::Assign(data, value(false), true));
                    continue;
                }
                updates.push(Action::Assign(data.clone(), visible.clone(), true));
                let mut next = select(edge.clone(), data, prev);
                // Both stored alternatives already include the prior
                // asynchronous load. Apply today's control only once.
                for (active, values) in controls.iter().rev() {
                    let src = values.get(&name).ok_or("partial asynchronous assignment")?;
                    next = select(active.clone(), src.clone(), next);
                }
                m.body.push(Action::Assign(visible, next, false));
            }
            if first {
                m.names.push(q);
            }
            m.names.push(d);
        }
        if !masks.is_empty() {
            updates.push(write_mask(body, &masks)?);
        }
        let mut next = if controls.is_empty() {
            body.clone()
        } else {
            process.code.clone()
        };
        redirect(&mut next, &sample, false)?;
        sample_checks(&mut next, &mut m, &mut updates, &edge)?;
        updates.push(next);
    }
    // memory_map -formal builds a per-lane write mux chain. A later
    // port in that chain takes priority when address and sample coincide.
    for (id, writers) in ports {
        let decl = m
            .names
            .iter()
            .find(|v| v.name == id)
            .ok_or("missing memory")?;
        let (hi, lo) = decl.rows.as_ref().ok_or("expected memory array")?;
        let hi = static_value(lib, &m, f, hi)?;
        let lo = static_value(lib, &m, f, lo)?;
        let width = crate::elab::static_width(lib, &m, f, decl)?;
        if width > 8192
            || writers.len() > 16
            || (hi.abs_diff(lo) + 1) * width * writers.len() > 262144
        {
            return Err("sampled multi-port expansion limit".into());
        }
        for i in hi.min(lo)..=hi.max(lo) {
            let mut data = row(&old[&id], i);
            for w in writers.iter().rev() {
                let mask = select(w.edge.clone(), row(&w.mask, i), value(false));
                data = bin(
                    "|",
                    bin("&", mask.clone(), row(&w.data, i)),
                    bin("&", Expr::Unary("~".into(), Box::new(mask)), data),
                );
            }
            m.body.push(Action::Assign(row(&id, i), data, false));
        }
    }
    for action in &mut m.start {
        redirect(action, &old, true)?;
    }
    if !updates.is_empty() {
        m.synchronous.push(Process {
            events: vec![("$global_clock".into(), true)],
            code: Action::List(updates),
        });
    }
    lib.insert(top.to_owned(), m);
    Ok(())
}
