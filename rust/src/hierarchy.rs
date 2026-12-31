//! Resolve parameter overrides and substitute instance-local names before
//! building the symbolic graph. No module is looked up outside this library.
use crate::elab::{static_value, Library};
use crate::logic::Logic;
use crate::rtl::{Action, Decl, Expr, Module, Process, Res};
use std::collections::BTreeMap;

type Names = BTreeMap<String, String>;

#[derive(Clone)]
pub struct Miter {
    pub modules: [String; 2],
    pub expose: bool,
    pub make_assert: bool,
    pub make_outputs: bool,
    pub compare_ports: bool,
}

impl Miter {
    // Keep both transition systems in the same graph. The only shared
    // variables are top inputs. Exposed internal nets are proof targets.
    pub fn build(&self, lib: &mut Library, name: &str, f: &Logic) -> Res<()> {
        use crate::cells::port;
        if lib.contains_key(name) {
            return Err("miter name already in use".into());
        }
        let mut pins = [BTreeMap::new(), BTreeMap::new()];
        let mut nets = [BTreeMap::new(), BTreeMap::new()];
        for (i, id) in self.modules.iter().enumerate() {
            let m = lib
                .get(id)
                .ok_or_else(|| format!("missing miter module {id}"))?;
            for d in &m.names {
                let public = matches!(d.kind.as_str(), "input" | "output");
                if d.kind == "inout" || (d.rows.is_some() && public) {
                    return Err("unsupported miter port".into());
                }
                if !public
                    && !(self.expose
                        && matches!(d.kind.as_str(), "reg" | "wire" | "logic")
                        && !d.name.starts_with('$')
                        && d.rows.is_none())
                {
                    continue;
                }
                let w = if let Some((a, b)) = &d.packed {
                    let left = static_value(lib, m, f, a)?;
                    let right = static_value(lib, m, f, b)?;
                    let span = left.abs_diff(right);
                    if span >= 8192 {
                        return Err("miter bus width".into());
                    }
                    span + 1
                } else {
                    1
                };
                if public {
                    pins[i].insert(d.name.clone(), (d.kind == "input", w));
                } else {
                    nets[i].insert(d.name.clone(), w);
                }
            }
        }
        if pins[0] != pins[1] {
            return Err("miter port mismatch".into());
        }
        let [mut ports, _] = pins;
        for (id, &w) in &nets[0] {
            if nets[1].get(id) != Some(&w) {
                continue;
            }
            for module in &self.modules {
                let m = lib.get_mut(module).unwrap();
                let d = m.names.iter_mut().find(|d| d.name == *id).unwrap();
                d.kind = "output".into();
            }
            ports.insert(id.clone(), (false, w));
        }
        let mut top = Module {
            names: vec![port("output", "trigger".into(), 1)],
            opaque: false,
            nba_feedback: None,
            body: vec![],
            start: vec![],
            synchronous: vec![],
            active_positions: BTreeMap::new(),
            functions: BTreeMap::new(),
        };
        let mut diffs = vec![];
        let mut bindings = [vec![], vec![]];
        for (id, (input, w)) in ports {
            if input {
                let pin = format!("in_{id}");
                top.names.push(port("input", pin.clone(), w));
                for side in &mut bindings {
                    side.push((id.clone(), Expr::Id(pin.clone())));
                }
            } else {
                let outputs = [format!("gold_{id}"), format!("gate_{id}")];
                for (side, pin) in bindings.iter_mut().zip(&outputs) {
                    top.names.push(port(
                        if self.make_outputs { "output" } else { "wire" },
                        pin.clone(),
                        w,
                    ));
                    side.push((id.clone(), Expr::Id(pin.clone())));
                }
                let [x, y] = outputs.map(|n| Box::new(Expr::Id(n)));
                if self.compare_ports {
                    let mut cmp = port("output", format!("cmp_{id}"), 1);
                    cmp.init = Some(Expr::Binary("===".into(), x.clone(), y.clone()));
                    top.names.push(cmp);
                }
                diffs.push(Expr::Binary("!==".into(), x, y));
            }
        }
        if diffs.is_empty() {
            return Err("empty miter".into());
        }
        for ((id, side), label) in self.modules.iter().zip(bindings).zip(["gold", "gate"]) {
            top.body
                .push(Action::Instance(id.clone(), label.into(), vec![], side));
        }
        let trigger = Expr::Id("trigger".into());
        top.body.push(Action::Assign(
            trigger.clone(),
            Expr::Unary("|".into(), Box::new(Expr::Join(diffs))),
            false,
        ));
        if self.make_assert {
            top.body.push(Action::Property(
                true,
                Expr::Unary("!".into(), Box::new(trigger)),
            ));
        }
        lib.insert(name.into(), top);
        Ok(())
    }
}

fn rename(id: &mut String, map: &Names) {
    if let Some(next) = map.get(id) {
        *id = next.clone();
    }
}
fn expr(e: &mut Expr, m: &Names) {
    match e {
        Expr::Id(n) => rename(n, m),
        Expr::Unary(_, a) => expr(a, m),
        Expr::Binary(_, a, b) | Expr::Repeat(a, b) => {
            expr(a, m);
            expr(b, m);
        }
        Expr::Choice(s, a, b) => {
            expr(s, m);
            expr(a, m);
            expr(b, m);
        }
        Expr::Slice(x, index, other) => {
            expr(x, m);
            expr(index, m);
            if let Some((_, v)) = other {
                expr(v, m);
            }
        }
        Expr::Call(id, list) => {
            rename(id, m);
            for arg in list {
                expr(arg, m);
            }
        }
        Expr::CaseKey(key, items) => {
            expr(key, m);
            for item in std::sync::Arc::make_mut(items) {
                expr(item, m);
            }
        }
        Expr::Join(list) => {
            for part in list {
                expr(part, m);
            }
        }
    }
}
fn decl(d: &mut Decl, m: &Names) {
    rename(&mut d.name, m);
    for (x, y) in [&mut d.packed, &mut d.rows, &mut d.inner]
        .into_iter()
        .flatten()
    {
        expr(x, m);
        expr(y, m);
    }
    if let Some(v) = &mut d.init {
        expr(v, m);
    }
}
pub(crate) fn bind_function(
    width: &mut Option<(Expr, Expr)>, vars: &mut [Decl], block: &mut Action, names: &Names,
) {
    let mut scope = names.clone();
    for d in vars.iter() {
        scope.remove(&d.name);
    }
    if let Some((x, y)) = width {
        expr(x, &scope);
        expr(y, &scope);
    }
    for d in vars {
        decl(d, &scope);
    }
    statement(block, &scope);
}

pub(crate) fn statement(a: &mut Action, m: &Names) {
    match a {
        Action::Declare(d) => decl(d, m),
        Action::List(parts) => {
            for part in parts {
                statement(part, m);
            }
        }
        Action::Assign(a, b, _) => {
            expr(a, m);
            expr(b, m);
        }
        Action::Branch(c, t, f) => {
            expr(c, m);
            statement(t, m);
            statement(f, m);
        }
        Action::Loop(n, v, c, step, body, label) => {
            if let Some(key) = label {
                rename(key, m);
            }
            rename(n, m);
            expr(v, m);
            expr(c, m);
            expr(step, m);
            statement(body, m);
        }
        Action::InstanceArray(instance, range) => {
            expr(&mut range.0, m);
            expr(&mut range.1, m);
            statement(instance, m);
        }
        Action::Instance(_, name, params, pins) => {
            rename(name, m);
            for (_, e) in params.iter_mut().chain(pins.iter_mut()) {
                expr(e, m);
            }
        }
        Action::Active(events, s, _) => {
            for (id, _) in events {
                rename(id, m);
            }
            statement(s, m);
        }
        Action::Property(_, x) => expr(x, m),
        Action::Start(x) => statement(x, m),
        Action::Covered(tests, b) => {
            for t in tests {
                expr(t, m);
            }
            statement(b, m);
        }
        Action::Reject(_) => {}
    }
}
// A 32-bit counter that stepped below zero is stored as its unsigned
// bit pattern. Preserve the sign when reinserting that pattern into an AST.
fn counter_literal(bits: usize) -> String {
    if bits > i32::MAX as usize && bits <= u32::MAX as usize {
        format!("32'sd{bits}")
    } else {
        bits.to_string()
    }
}

// Expand finite procedural loops before deriving memory port identities.
// One budget covers nested loops. Refuse data-dependent bounds.
pub(crate) fn expand_writes(
    code: &mut Action,
    lib: &Library,
    m: &Module,
    f: &Logic,
    budget: &mut usize,
) -> Res<()> {
    match code {
        Action::Loop(index, start, test, step, body, _) => {
            let mut value = static_value(lib, m, f, start)?;
            let mut parts = vec![];
            loop {
                let subst = Names::from([(index.clone(), counter_literal(value))]);
                let mut condition = test.clone();
                expr(&mut condition, &subst);
                if static_value(lib, m, f, &condition)? == 0 {
                    break;
                }
                *budget = budget.checked_sub(1).ok_or("memory loop expansion limit")?;
                let mut write = *body.clone();
                statement(&mut write, &subst);
                expand_writes(&mut write, lib, m, f, budget)?;
                parts.push(write);
                let mut next = step.clone();
                expr(&mut next, &subst);
                let following = static_value(lib, m, f, &next)?;
                if following == value {
                    return Err("memory loop does not advance".into());
                }
                value = following;
            }
            *code = Action::List(parts);
        }
        Action::Branch(_, a, b) => {
            expand_writes(a, lib, m, f, budget)?;
            expand_writes(b, lib, m, f, budget)?;
        }
        Action::List(xs) => {
            for a in xs {
                expand_writes(a, lib, m, f, budget)?;
            }
        }
        Action::Covered(_, a) => expand_writes(a, lib, m, f, budget)?,
        _ => {}
    }
    Ok(())
}

fn local_names(a: &Action, m: &mut Names, scope: &str) {
    match a {
        Action::Declare(d) => {
            m.insert(d.name.clone(), format!("{scope}{}", d.name));
        }
        Action::Branch(_, t, e) => {
            local_names(t, m, scope);
            local_names(e, m, scope);
        }
        Action::List(parts) => {
            for part in parts {
                local_names(part, m, scope);
            }
        }
        Action::Loop(_, _, _, _, _, Some(label)) => {
            m.insert(label.clone(), format!("{scope}{label}"));
        }
        _ => {}
    }
}

fn special(a: &Action) -> bool {
    match a {
        Action::Instance(..) | Action::InstanceArray(..) | Action::Active(..) | Action::Start(..) => true,
        Action::List(xs) => xs.iter().any(special),
        Action::Loop(_, _, _, _, b, _) => special(b),
        Action::Branch(_, x, y) => special(x) || special(y),
        _ => false,
    }
}

pub(crate) fn bindings(list: Vec<(String, Expr)>, ports: &[String]) -> Res<BTreeMap<String, Expr>> {
    let mut out = BTreeMap::new();
    for (id, e) in list {
        let name = if let Some(k) = id.strip_prefix('#') {
            ports
                .get(k.parse::<usize>().map_err(|_| "bad binding index")?)
                .ok_or("too many arguments")?
                .clone()
        } else {
            id
        };
        if !ports.contains(&name) || out.insert(name.clone(), e).is_some() {
            return Err(format!("unknown or duplicate binding {name}"));
        }
    }
    Ok(out)
}

/// Translate scalar internal flip-flops into the same edge and nonblocking
/// assignment representation used by ordinary clocked processes.
pub fn lower_dffs(lib: &mut Library, convert_latches: bool) -> Res<()> {
    for module in lib.values_mut() {
        let mut latch_clock = None;
        for item in std::mem::take(&mut module.body) {
            match item {
                Action::Instance(kind, label, params, pins)
                    if convert_latches
                        && kind.trim_start_matches('\\').starts_with("$_DLATCH_") =>
                {
                    let mode = kind
                        .trim_start_matches('\\')
                        .trim_start_matches("$_DLATCH_")
                        .strip_suffix('_')
                        .ok_or("invalid latch type")?;
                    let spec = mode.as_bytes();
                    if !params.is_empty()
                        || !matches!(
                            spec,
                            [b'P' | b'N'] | [b'P' | b'N', b'P' | b'N', b'0' | b'1']
                        )
                    {
                        return Err("unsupported latch configuration".into());
                    }
                    let reset = spec.len() == 3;
                    let names = if reset {
                        vec!["E".into(), "R".into(), "D".into(), "Q".into()]
                    } else {
                        vec!["E".into(), "D".into(), "Q".into()]
                    };
                    let mut pins = bindings(pins, &names)?;
                    if pins.len() != names.len() {
                        return Err("incomplete latch connection".into());
                    }
                    for pin in pins.values() {
                        let scalar = matches!(pin,Expr::Id(id) if matches!(id.as_str(),"1'b0"|"1'b1"|"0"|"1") || module.names.iter().any(|v| v.name==*id && v.packed.is_none() && v.rows.is_none()));
                        if !scalar {
                            return Err("expected scalar latch pin".into());
                        }
                    }
                    let clock = latch_clock.get_or_insert_with(|| {
                        let key = "$latch_clock".to_string();
                        module
                            .names
                            .push(crate::cells::port("input", key.clone(), 1));
                        key
                    });
                    let name = format!("$latch_{label}");
                    module
                        .names
                        .push(crate::cells::port("reg", name.clone(), 1));
                    let active = |pin: Expr, polarity: u8| {
                        if polarity == b'P' {
                            pin
                        } else {
                            Expr::Unary("!".into(), Box::new(pin))
                        }
                    };
                    let held = Expr::Id(name);
                    let mut visible = Expr::Choice(
                        Box::new(active(pins.remove("E").unwrap(), spec[0])),
                        Box::new(pins.remove("D").unwrap()),
                        Box::new(held.clone()),
                    );
                    if reset {
                        visible = Expr::Choice(
                            Box::new(active(pins.remove("R").unwrap(), spec[1])),
                            Box::new(Expr::Id((spec[2] as char).to_string())),
                            Box::new(visible),
                        );
                    }
                    module.body.push(Action::Assign(
                        pins.remove("Q").unwrap(),
                        visible.clone(),
                        false,
                    ));
                    module.synchronous.push(Process {
                        events: vec![(clock.clone(), true)],
                        code: Action::Assign(held, visible, true),
                    });
                }
                Action::Instance(kind, _, params, pins)
                    if matches!(kind.trim_start_matches('\\'), "$_DFF_P_" | "$_DFF_N_") =>
                {
                    if !params.is_empty() {
                        return Err("internal DFF cannot have parameters".into());
                    }
                    let mut pins = bindings(pins, &["C".into(), "D".into(), "Q".into()])?;
                    let Some(Expr::Id(clock)) = pins.remove("C") else {
                        return Err("expected DFF clock".into());
                    };
                    let q = pins.remove("Q").ok_or("missing DFF Q")?;
                    let d = pins.remove("D").ok_or("missing DFF D")?;
                    for value in [&q, &d] {
                        let scalar = match value {
                            Expr::Id(id) => module
                                .names
                                .iter()
                                .any(|v| v.name == *id && v.packed.is_none() && v.rows.is_none()),
                            Expr::Slice(base, _, None) => {
                                matches!(&**base, Expr::Id(id) if module.names.iter().any(|v| v.name==*id && v.rows.is_none()))
                            }
                            _ => false,
                        };
                        if !scalar {
                            return Err("expected scalar internal DFF pin".into());
                        }
                    }
                    module.synchronous.push(Process {
                        events: vec![(clock, kind.ends_with("_P_"))],
                        code: Action::Assign(q, d, true),
                    });
                }
                other => module.body.push(other),
            }
        }
    }
    Ok(())
}

fn expand(
    a: Action,
    lib: &Library,
    top: &mut Module,
    f: &Logic,
    path: &str,
    depth: usize,
) -> Res<()> {
    if depth > 32 || top.names.len() > 65536 {
        return Err("module expansion budget".into());
    }
    match a {
        Action::Active(events, code, _) => {
            if events.is_empty() {
                // Keep a single procedural assignment distinguishable from a
                // continuous net driver after the process wrapper is removed.
                if matches!(&*code, Action::Assign(..)) {
                    top.body.push(Action::List(vec![*code]));
                } else {
                    top.body.push(*code);
                }
            } else {
                top.synchronous.push(Process {
                    events,
                    code: *code,
                });
            }
        }
        Action::Start(code) => top.start.push(*code),
        Action::List(list) if list.iter().all(|a| matches!(a, Action::Declare(_))) => {
            for declaration in list {
                if let Action::Declare(d) = declaration {
                    top.names.push(d);
                }
            }
        }
        Action::List(list) => {
            for v in list {
                expand(v, lib, top, f, path, depth)?;
            }
        }
        Action::Branch(c, t, e) => {
            let mut arm = if static_value(lib, top, f, &c)
                .map_err(|e| format!("nonconstant generate condition: {e}"))?
                != 0
            {
                t
            } else {
                e
            };
            let label = format!("{path}scope{}.", top.names.len());
            let mut local = Names::new();
            local_names(&arm, &mut local, &label);
            // The reader or a surrounding indexed generate may already
            // have qualified a declaration. Keep that hierarchical path.
            local.retain(|name, _| !name.contains('.'));
            statement(&mut arm, &local);
            expand(*arm, lib, top, f, &label, depth)?;
        }
        Action::Loop(id, init, test, step, body, label)
            if special(&body) || top.names.iter().any(|d| d.kind == "genvar" && d.name == id) =>
        {
            if top
                .names
                .iter()
                .any(|d| d.name == id && matches!(d.kind.as_str(), "integer" | "int"))
            {
                return Err(format!("generate loop requires genvar {id}"));
            }
            let origin = top.names.len();
            let mut number = static_value(lib, top, f, &init)?;
            for round in 0..=8192 {
                let mut names = Names::new();
                names.insert(id.clone(), counter_literal(number));
                let mut cond = test.clone();
                expr(&mut cond, &names);
                if static_value(lib, top, f, &cond)? == 0 {
                    return Ok(());
                }
                let mut part = (*body).clone();
                // Use the elaborated genvar value, including non-zero loop starts.
                let scope = if let Some(block) = &label {
                    format!("{block}[{number}].")
                } else {
                    format!("{path}gen{origin}.{id}[{round}].")
                };
                local_names(&part, &mut names, &scope);
                statement(&mut part, &names);
                expand(part, lib, top, f, &scope, depth + 1)?;
                let mut inc = step.clone();
                expr(&mut inc, &names);
                number = static_value(lib, top, f, &inc)?;
            }
            return Err("generate unrolling budget".into());
        }
        Action::InstanceArray(instance, range) => {
            let Action::Instance(kind, label, params, ports) = *instance else {
                return Err("invalid instance array".into());
            };
            let child = lib.get(&kind).ok_or("array requires a module definition")?;
            if !params.is_empty() || child.names.iter().any(|d| d.kind == "inout") {
                return Err("unsupported array parameter override or inout".into());
            }
            let left = static_value(lib, top, f, &range.0)?;
            let right = static_value(lib, top, f, &range.1)?;
            let count = left.abs_diff(right).checked_add(1).ok_or("array size overflow")?;
            if count > 8192 { return Err("instance array expansion budget".into()); }
            let pins: Vec<_> = child.names.iter()
                .filter(|d| matches!(d.kind.as_str(), "input" | "output"))
                .map(|d| d.name.clone()).collect();
            let mut links = Vec::new();
            for (pin, actual) in bindings(ports, &pins)? {
                let formal = child.names.iter().find(|d| d.name == pin).ok_or("missing pin")?;
                let Expr::Id(id) = &actual else { return Err("array requires a packed net".into()) };
                let net = top.names.iter().find(|d| d.name == *id).ok_or("unknown array net")?;
                if net.rows.is_some() || formal.rows.is_some() {
                    return Err("unpacked instance port".into());
                }
                let width = crate::elab::static_width(lib, child, f, formal)?;
                let total = crate::elab::static_width(lib, top, f, net)?;
                let split = if total == width && (formal.kind == "input" || count == 1) {
                    None
                } else if width.checked_mul(count) == Some(total) && count > 1 {
                    let (hi, lo) = net.packed.as_ref().ok_or("missing packed range")?;
                    Some((static_value(lib, top, f, hi)?, static_value(lib, top, f, lo)?))
                } else {
                    return Err("invalid instance array port width".into());
                };
                links.push((pin, actual, split, width));
            }
            // The rightmost instance takes the least significant chunk,
            // independent of the index directions of the array and net.
            for i in 0..count {
                let index = if left >= right { right + i } else { right - i };
                let mut ports = Vec::with_capacity(links.len());
                for (pin, actual, split, width) in &links {
                    let mut value = actual.clone();
                    if let Some((hi, lo)) = *split {
                        let offset = i * width;
                        let start = if hi >= lo { lo + offset } else { lo - offset };
                        let end = if hi >= lo { start + (width - 1) } else { start - (width - 1) };
                        let span = (*width > 1).then(|| (":".into(), Box::new(Expr::Id(start.to_string()))));
                        value = Expr::Slice(Box::new(value), Box::new(Expr::Id(end.to_string())), span);
                    }
                    ports.push((pin.clone(), value));
                }
                let cell = Action::Instance(kind.clone(), format!("{label}[{index}]"), vec![], ports);
                expand(cell, lib, top, f, path, depth)?;
            }
        }
        Action::Instance(kind, label, mut params, ports) => {
            // Metadata contributes no functional driver in the SAT importer.
            if f.internal_cells
                && !lib.contains_key(&kind)
                && matches!(kind.trim_start_matches('\\'), "$scopeinfo" | "$input_port")
            {
                return Ok(());
            }
            let mut child = if let Some(module) = lib.get(&kind) {
                module.clone()
            } else if f.internal_cells && kind.trim_start_matches('\\').starts_with('$') {
                let module = crate::word_cells::specialize(&kind, &params, top, lib, f)?;
                params.clear();
                module
            } else {
                crate::cells::primitive(&kind)?
            };
            let opaque = child.opaque;
            if opaque && !(f.abstract_cells || f.inspect) {
                return Err(format!(
                    "unmodeled cell {kind}, provide a definition or -ignore-unknown-cells"
                ));
            }
            if opaque
                && (!child.body.is_empty()
                    || !child.synchronous.is_empty()
                    || !child.start.is_empty())
            {
                return Err(format!("nonempty blackbox {kind}"));
            }
            if opaque {
                eprintln!("> WARNING: [model] free outputs for declared blackbox {kind}");
            }
            let prefix = format!("{path}{label}.");
            if top.nba_feedback.is_none() {
                top.nba_feedback = child
                    .nba_feedback
                    .as_ref()
                    .map(|id| format!("{prefix}{id}"));
            }
            let pins: Vec<_> = child
                .names
                .iter()
                .filter(|d| matches!(d.kind.as_str(), "input" | "output"))
                .map(|d| d.name.clone())
                .collect();
            let params_list: Vec<_> = child
                .names
                .iter()
                .filter(|d| d.kind == "parameter")
                .map(|d| d.name.clone())
                .collect();
            let mut actual = bindings(ports, &pins)?;
            let mut values = bindings(params, &params_list)?;
            let mut names = Names::new();
            for id in child
                .names
                .iter()
                .map(|d| &d.name)
                .chain(child.functions.keys())
            {
                names.insert(id.clone(), format!("{prefix}{id}"));
            }
            for v in &child.body {
                local_names(v, &mut names, &prefix);
            }
            // A bare identifier in the child must not capture an
            // undeclared name from the parent merely because we flatten.
            for d in &top.names {
                if !d.name.contains('.') && !d.name.starts_with('$') {
                    names
                        .entry(d.name.clone())
                        .or_insert_with(|| format!("{prefix}{}", d.name));
                }
            }
            let mut clock_names = names.clone();
            let mut connections = vec![];
            for mut d in child.names {
                let id = d.name.clone();
                decl(&mut d, &names);
                if let Some(param) = values.remove(&id) {
                    d.init = Some(param);
                }
                match d.kind.as_str() {
                    "input" => {
                        let v = actual.remove(&id).unwrap_or_else(|| Expr::Id("'z".into()));
                        if let Expr::Id(ref n) = v {
                            clock_names.insert(id, n.clone());
                        }
                        d.kind = "wire".into();
                        d.init = Some(v);
                    }
                    "output" => {
                        d.kind = if opaque { "free_cell" } else { "wire" }.into();
                        if let Some(lhs) = actual.remove(&id) {
                            connections.push(Action::Assign(lhs, Expr::Id(d.name.clone()), false));
                        }
                    }
                    _ => {}
                }
                top.names.push(d);
            }
            for (name, (mut width, mut vars, mut block, signed)) in child.functions {
                bind_function(&mut width, &mut vars, &mut block, &names);
                top.functions
                    .insert(format!("{prefix}{name}"), (width, vars, block, signed));
            }
            for s in &mut child.start {
                statement(s, &names);
            }
            top.start.extend(child.start);
            for mut p in child.synchronous {
                for (control, _) in &mut p.events {
                    rename(control, &clock_names);
                }
                statement(&mut p.code, &names);
                top.synchronous.push(p);
            }
            for mut stmt in child.body {
                statement(&mut stmt, &names);
                expand(stmt, lib, top, f, &prefix, depth + 1)?;
            }
            top.body.extend(connections);
        }
        other => top.body.push(other),
    }
    Ok(())
}

pub fn link(lib: &mut Library, name: &str, f: &Logic) -> Res<()> {
    let _span = crate::profile::start(crate::profile::Stage::Link);
    let mut top = lib
        .remove(name)
        .ok_or_else(|| format!("missing top {name}"))?;
    crate::cells::pads(&mut top)?;
    for s in std::mem::take(&mut top.body) {
        expand(s, lib, &mut top, f, "", 0)?;
    }
    // Normalize scalar aliases and constant polarity changes only. A gated
    // or dynamically selected clock remains a distinct event source.
    let aliases: BTreeMap<String, (String, bool)> = top
        .names
        .iter()
        .filter_map(|d| {
            if d.kind == "wire" && d.packed.is_none() && d.rows.is_none() {
                match d.init.as_ref()? {
                    Expr::Id(pin) => return Some((d.name.clone(), (pin.clone(), false))),
                    Expr::Unary(op, pin) if op == "!" || op == "~" => {
                        if let Expr::Id(pin) = &**pin {
                            return Some((d.name.clone(), (pin.clone(), true)));
                        }
                    }
                    Expr::Binary(op, pin, polarity) if op == "^" => {
                        if let Expr::Id(pin) = &**pin {
                            if let Ok(v @ 0..=1) = static_value(lib, &top, f, polarity) {
                                return Some((d.name.clone(), (pin.clone(), v == 1)));
                            }
                        }
                    }
                    _ => {}
                }
            }
            None
        })
        .collect();
    for proc in &mut top.synchronous {
        for (label, rising) in &mut proc.events {
            let mut pin = label.clone();
            let mut invert = false;
            for _ in 0..=32 {
                let Some((driver, flip)) = aliases.get(&pin) else {
                    break;
                };
                invert ^= flip;
                pin = driver.clone();
            }
            if top
                .names
                .iter()
                .any(|d| d.kind == "input" && d.name == pin && d.packed.is_none())
            {
                *label = pin;
                *rising ^= invert;
            }
        }
    }
    lib.insert(name.to_string(), top);
    Ok(())
}
