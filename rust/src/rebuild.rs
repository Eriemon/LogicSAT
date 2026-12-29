//! Update selectable objects at native transformation boundaries.
use super::{public, Edge, Graph, Item, Set};
use crate::elab::{self, Design, Library};
use crate::logic::{Logic, Op};
use crate::rtl::{Action, Expr, Res};
use std::collections::BTreeMap;

impl Graph {
    fn lookup(&self, m: &str, n: &str) -> Option<usize> {
        self.index.get(&(m.into(), public(n).into())).copied()
    }
    fn link_pin(&mut self, cell: usize, net: usize, pin: &str, output: bool, comb: bool) {
        let (src, dst) = if output { (cell, net) } else { (net, cell) };
        self.edges.push(Edge {
            src,
            dst,
            port: Some((cell, pin.into(), comb)),
        });
    }
    fn generated(&mut self, top: &str, kind: &str, width: usize) -> Res<usize> {
        let mut serial = self.items.len();
        let name = loop {
            let n = format!("$native_{}_{}", kind, serial);
            if self.lookup(top, &n).is_none() {
                break n;
            }
            serial += 1;
        };
        self.add(Item {
            module: top.to_owned(),
            name,
            kind: if kind.is_empty() { 'w' } else { 'c' },
            width,
            cell: kind.into(),
            ..Default::default()
        })
    }
    // Drop dangling arcs and renumber once after a pass.
    fn discard(&mut self, dead: &Set) -> Res<()> {
        if dead.is_empty() {
            return Ok(());
        }
        let mut ids = BTreeMap::new();
        self.index.clear();
        for (i, o) in std::mem::take(&mut self.items).into_iter().enumerate() {
            if !dead.contains(&i) {
                ids.insert(i, self.add(o)?);
            }
        }
        self.edges.retain_mut(|edge| {
            let (Some(&a), Some(&b)) = (ids.get(&edge.src), ids.get(&edge.dst)) else {
                return false;
            };
            edge.src = a;
            edge.dst = b;
            if let Some((cell, ..)) = &mut edge.port {
                let Some(&mapped) = ids.get(cell) else {
                    return false;
                };
                *cell = mapped;
            }
            true
        });
        Ok(())
    }
    fn reachable(&mut self, top: &str) -> Res<()> {
        if top.is_empty() {
            return Ok(());
        }
        if !self.modules.contains_key(top) {
            return Err(format!("missing module {top} after hierarchy"));
        }
        let mut modules = std::collections::BTreeSet::from([top.to_string()]);
        loop {
            let n = modules.len();
            for o in &self.items {
                if modules.contains(&o.module) && self.modules.contains_key(&o.cell) {
                    modules.insert(o.cell.clone());
                }
            }
            if modules.len() == n {
                break;
            }
        }
        self.modules.retain(|m, _| modules.contains(m));
        let dead = self
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, o)| (!modules.contains(&o.module)).then_some(i))
            .collect();
        self.discard(&dead)
    }
    // Inline a child in its own namespace. The original instance
    // becomes metadata and port edges become signal aliases.
    fn flatten(&mut self, top: &str) -> Res<()> {
        if !self.modules.contains_key(top) {
            return Err("flatten needs a selected top".into());
        }
        for _ in 0..4096 {
            let Some(instance) = self.items.iter().position(|o| {
                o.module == top
                    && self.modules.contains_key(&o.cell)
                    && !o.attrs.contains_key("keep_hierarchy")
                    && !self.modules[&o.cell].contains_key("keep_hierarchy")
            }) else {
                return self.reachable(top);
            };
            let child = self.items[instance].cell.clone();
            let prefix = self.items[instance].name.clone();
            if child == top || prefix.matches('.').count() > 64 || self.items.len() > 500_000 {
                return Err("recursive or oversized selection hierarchy".into());
            }
            let mut ids = BTreeMap::new();
            let mut ports = BTreeMap::new();
            for i in 0..self.items.len() {
                if self.items[i].module != child {
                    continue;
                }
                let mut x = self.items[i].clone();
                let pin = x.name.clone();
                x.module = top.into();
                x.name = format!("{prefix}.{}", self.label(&x));
                x.direction.clear();
                let j = self.add(x)?;
                ids.insert(i, j);
                ports.insert(pin, j);
            }
            let mut extra = vec![];
            for e in &mut self.edges {
                if let Some((id, pin, _)) = &e.port {
                    if *id == instance {
                        let internal = *ports.get(pin).ok_or("lost instance port")?;
                        if e.src == instance {
                            e.src = internal;
                        } else {
                            e.dst = internal;
                        }
                        e.port = None;
                        continue;
                    }
                }
                if let (Some(&src), Some(&dst)) = (ids.get(&e.src), ids.get(&e.dst)) {
                    extra.push(Edge {
                        src,
                        dst,
                        port: e.port.as_ref().map(|(i, p, c)| (ids[i], p.clone(), *c)),
                    });
                }
            }
            self.edges.extend(extra);
            self.items[instance].cell = "$scopeinfo".into();
        }
        Err("selection instance limit".into())
    }
    fn clean(&mut self, purge: bool) -> Res<()> {
        let mut live = Set::new();
        let mut work = vec![];
        let mut inputs = vec![vec![]; self.items.len()];
        for edge in &self.edges {
            inputs[edge.dst].push(edge.src);
        }
        for (i, o) in self.items.iter().enumerate() {
            let pinned = o
                .attrs
                .get("keep")
                .is_some_and(|s| super::number(s) != Some(0));
            if pinned
                || o.kind == 'p'
                || matches!(o.direction.as_str(), "input" | "output" | "inout")
                || matches!(
                    o.cell.as_str(),
                    "$scopeinfo" | "$assert" | "$assume" | "$check" | "$cover" | "$print"
                )
            {
                work.push(i);
            }
        }
        while let Some(i) = work.pop() {
            if live.insert(i) {
                work.extend(inputs[i].iter().copied());
            }
        }
        for e in &self.edges {
            if live.contains(&e.src) && e.port.is_some() && self.items[e.src].kind == 'c' {
                live.insert(e.dst);
            }
        }
        if !purge {
            loop {
                let before = live.len();
                for e in &self.edges {
                    if e.port.is_none()
                        && live.contains(&e.src)
                        && !self.items[e.dst].name.starts_with('$')
                    {
                        live.insert(e.dst);
                    }
                }
                if live.len() == before {
                    break;
                }
            }
        }
        let dead = (0..self.items.len())
            .filter(|i| !live.contains(i))
            .collect();
        self.discard(&dead)
    }
    fn collect_memory(&mut self) -> Res<()> {
        for mem in (0..self.items.len())
            .filter(|&i| self.items[i].kind == 'm')
            .collect::<Vec<_>>()
        {
            let module = &self.items[mem].module;
            let name = &self.items[mem].name;
            let ports: Set = self
                .items
                .iter()
                .enumerate()
                .filter_map(|(i, o)| {
                    (o.module == *module
                        && o.cell.starts_with("$mem")
                        && o.parameters
                            .get("MEMID")
                            .is_some_and(|s| s.trim_matches('"').trim_start_matches('\\') == name))
                    .then_some(i)
                })
                .collect();
            self.items[mem].kind = 'c';
            self.items[mem].cell = "$mem_v2".into();
            for e in &mut self.edges {
                if let Some((i, pin, _)) = &e.port {
                    if !ports.contains(i) {
                        continue;
                    }
                    let rd = self.items[*i].cell.starts_with("$memrd");
                    if e.src == *i {
                        e.src = mem;
                    } else {
                        e.dst = mem;
                    }
                    e.port = Some((
                        mem,
                        format!("{}_{pin}", if rd { "RD" } else { "WR" }),
                        false,
                    ));
                }
            }
            for i in ports {
                self.items[i].kind = '-';
            }
        }
        let dead = (0..self.items.len())
            .filter(|&i| self.items[i].kind == '-')
            .collect();
        self.discard(&dead)
    }

    // Recover the driving objects of procedural assignments using the
    // already parsed expressions. A plain wire copy is just an edge.
    fn value(&mut self, m: &str, e: &Expr, out: Option<usize>) -> Res<Option<usize>> {
        let (kind, args): (&str, Vec<(&str, &Expr)>) = match e {
            Expr::Id(n) => {
                let net = self.lookup(m, n);
                if let (Some(src), Some(dst)) = (net, out) {
                    if src != dst {
                        self.edges.push(Edge {
                            src,
                            dst,
                            port: None,
                        });
                    }
                }
                return Ok(net);
            }
            Expr::Unary(op, x) => (
                match op.as_str() {
                    "~" => "$not",
                    "!" => "$logic_not",
                    "|" => "$reduce_or",
                    "&" => "$reduce_and",
                    "^" => "$reduce_xor",
                    "-" => "$neg",
                    _ => "$pos",
                },
                vec![("A", x)],
            ),
            Expr::Binary(op, x, y) => (
                match op.as_str() {
                    "&" => "$and",
                    "|" => "$or",
                    "^" => "$xor",
                    "+" => "$add",
                    "-" => "$sub",
                    "*" => "$mul",
                    "/" => "$div",
                    "%" => "$mod",
                    "==" | "case" => "$eq",
                    "!=" => "$ne",
                    "===" => "$eqx",
                    "!==" => "$nex",
                    "&&" => "$logic_and",
                    "||" => "$logic_or",
                    ">>" => "$shr",
                    "<<" => "$shl",
                    "<" => "$lt",
                    ">" => "$gt",
                    "<=" => "$le",
                    ">=" => "$ge",
                    _ => return Err(format!("unknown selection operator {op}")),
                },
                vec![("A", x), ("B", y)],
            ),
            Expr::Choice(s, x, y) => ("$mux", vec![("S", s), ("B", x), ("A", y)]),
            Expr::Slice(base, ..) => return self.value(m, base, out),
            Expr::Join(list) => {
                let dst = if let Some(n) = out {
                    n
                } else {
                    self.generated(m, "", list.len())?
                };
                for part in list {
                    self.value(m, part, Some(dst))?;
                }
                return Ok(Some(dst));
            }
            Expr::Repeat(_, data) | Expr::CaseKey(data, _) => return self.value(m, data, out),
            Expr::Call(_, _) => {
                return Err("function must be elaborated for object reconstruction".into())
            }
        };
        let dst = if let Some(n) = out {
            n
        } else {
            self.generated(m, "", 1)?
        };
        let width = self.items[dst].width;
        let cell = self.generated(m, kind, width)?;
        for (pin, x) in args {
            if let Some(net) = self.value(m, x, None)? {
                self.link_pin(cell, net, pin, false, true);
            }
        }
        self.link_pin(cell, dst, "Y", true, true);
        Ok(Some(dst))
    }
    fn action(&mut self, m: &str, a: &Action, output: Option<usize>) -> Res<()> {
        match a {
            Action::List(xs) => {
                for x in xs {
                    self.action(m, x, output)?;
                }
            }
            Action::Covered(_, x) | Action::Active(_, x, _) => self.action(m, x, output)?,
            Action::Assign(dst, src, _) => {
                if let Some(cell) = output {
                    if let Some(net) = self.value(m, src, None)? {
                        self.link_pin(cell, net, "D", false, false);
                    }
                } else if let Expr::Id(name) = dst {
                    if let Some(n) = self.lookup(m, name) {
                        self.value(m, src, Some(n))?;
                    }
                }
            }
            Action::Branch(cond, a, b) => {
                let mut targets = std::collections::BTreeSet::new();
                elab::writes(a, &mut targets)?;
                elab::writes(b, &mut targets)?;
                for key in targets {
                    let Some(dst) = self.lookup(m, &key) else {
                        continue;
                    };
                    let cell = self.generated(m, "$mux", self.items[dst].width)?;
                    if let Some(net) = self.value(m, cond, None)? {
                        self.link_pin(cell, net, "S", false, true);
                    }
                    if let Some(ff) = output {
                        let temp = self.generated(m, "", self.items[dst].width)?;
                        self.link_pin(cell, temp, "Y", true, true);
                        self.link_pin(ff, temp, "D", false, false);
                    } else {
                        self.link_pin(cell, dst, "Y", true, true);
                    }
                    self.action(m, a, Some(cell))?;
                    self.action(m, b, Some(cell))?;
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn processes(&mut self, lib: &Library) -> Res<()> {
        let dead: Set = self
            .items
            .iter()
            .enumerate()
            .filter_map(|(i, o)| (o.kind == 'p').then_some(i))
            .collect();
        self.discard(&dead)?;
        let modules: Vec<_> = self.modules.keys().cloned().collect();
        for name in modules {
            let Some(m) = lib.get(&name) else { continue };
            let driven: Set = self.edges.iter().map(|e| e.dst).collect();
            for a in &m.body {
                if let Action::Assign(Expr::Id(n), ..) = a {
                    if self.lookup(&name, n).is_some_and(|x| driven.contains(&x)) {
                        continue;
                    }
                }
                self.action(&name, a, None)?;
            }
            for p in &m.synchronous {
                let mut dest = std::collections::BTreeSet::new();
                elab::writes(&p.code, &mut dest)?;
                for q in dest {
                    let Some(dst) = self.lookup(&name, &q) else {
                        continue;
                    };
                    if self.items[dst].kind != 'w' {
                        continue;
                    }
                    let ty = match p.events.len() {
                        1 => "$dff",
                        2 => "$adff",
                        _ => "$dffsr",
                    };
                    let cell = self.generated(&name, ty, self.items[dst].width)?;
                    for (i, (pin, _)) in p.events.iter().enumerate() {
                        if let Some(k) = self.lookup(&name, pin) {
                            self.link_pin(
                                cell,
                                k,
                                if i == 0 { "CLK" } else { "ARST" },
                                false,
                                false,
                            );
                        }
                    }
                    self.link_pin(cell, dst, "Q", true, false);
                    self.action(&name, &p.code, Some(cell))?;
                }
            }
        }
        Ok(())
    }

    fn simplemap(&mut self) -> Res<()> {
        let mut dead = Set::new();
        for i in 0..self.items.len() {
            let cell = &self.items[i];
            let ty = match cell.cell.as_str() {
                "$and" => "$_AND_",
                "$or" => "$_OR_",
                "$xor" => "$_XOR_",
                "$xnor" => "$_XNOR_",
                "$mux" => "$_MUX_",
                "$not" => "$_NOT_",
                "$dff"
                    if cell
                        .parameters
                        .get("CLK_POLARITY")
                        .is_some_and(|p| super::number(p) == Some(0)) =>
                {
                    "$_DFF_N_"
                }
                "$dff" => "$_DFF_P_",
                _ => continue,
            };
            let module = cell.module.clone();
            let size = cell
                .parameters
                .get("Y_WIDTH")
                .or_else(|| cell.parameters.get("WIDTH"))
                .and_then(|x| super::number(x))
                .unwrap_or(cell.width.max(1) as i128);
            if !(1..=8192).contains(&size) {
                return Err("invalid simplemap width".into());
            }
            let pins: Vec<_> = self
                .edges
                .iter()
                .filter_map(|e| match &e.port {
                    Some((id, p, comb)) if *id == i => Some((
                        if e.src == i { e.dst } else { e.src },
                        p.clone(),
                        e.src == i,
                        *comb,
                    )),
                    _ => None,
                })
                .collect();
            for _ in 0..size {
                let new = self.generated(&module, ty, 1)?;
                for (net, p, dir, comb) in &pins {
                    self.link_pin(new, *net, if p == "CLK" { "C" } else { p }, *dir, *comb);
                }
            }
            dead.insert(i);
        }
        self.discard(&dead)
    }

    // Reconstruct the bit-level combinational network from the same
    // elaborated frame as SAT. Gate names are native identities.
    fn synthesized(&mut self, lib: &Library, top: &str, internal: bool, mapped: bool) -> Res<()> {
        let mut design = lib.clone();
        let mut f = Logic::new(false);
        f.synth = [!mapped; 2];
        f.internal_cells = internal;
        if internal {
            crate::flipflop::lower(&mut design, &f, false)?;
            crate::hierarchy::lower_dffs(&mut design, false)?;
        }
        crate::hierarchy::link(&mut design, top, &f)?;
        let d = Design::build(&design, top, &f, 0)?;
        let inputs = crate::equiv::fresh(&f, &d.inputs);
        let state = crate::equiv::fresh(&f, &d.regs);
        let frame = d.frame(&f, &inputs, &state)?;
        if !frame.writes.is_empty() {
            return Err("unresolved memory port in selected design".into());
        }
        let mut g = Self::default();
        g.modules.insert(
            top.into(),
            self.modules.get(top).cloned().unwrap_or_default(),
        );
        let mut signals = BTreeMap::new();
        for (name, bits) in inputs.iter().chain(&state) {
            let reg = state.contains_key(name);
            let wire = g.add(Item {
                module: top.into(),
                name: name.clone(),
                kind: 'w',
                width: bits.len(),
                direction: if !reg {
                    "input"
                } else if d.outputs.contains_key(name) {
                    "output"
                } else {
                    ""
                }
                .into(),
                attrs: self
                    .lookup(top, name)
                    .map(|i| self.items[i].attrs.clone())
                    .unwrap_or_default(),
                ..Default::default()
            })?;
            for bit in bits {
                signals.insert(bit.one, wire);
            }
        }
        let mut roots: Vec<_> = frame.next.values().flatten().map(|b| b.one).collect();
        for name in d.outputs.keys() {
            roots.extend(frame.signals[name].iter().map(|b| b.one));
        }
        let mut nets = BTreeMap::new();
        for (name, word) in &frame.signals {
            if inputs.contains_key(name) || state.contains_key(name) || word.is_empty() {
                continue;
            }
            if !d.outputs.contains_key(name) && self.lookup(top, name).is_none() {
                continue;
            }
            let wi = g.add(Item {
                module: top.into(),
                name: name.clone(),
                kind: 'w',
                width: word.len(),
                direction: if d.outputs.contains_key(name) {
                    "output"
                } else {
                    ""
                }
                .into(),
                attrs: self
                    .lookup(top, name)
                    .map(|i| self.items[i].attrs.clone())
                    .unwrap_or_default(),
                ..Default::default()
            })?;
            for b in word {
                nets.entry(b.one).or_insert(wi);
            }
        }
        let resolve =
            |g: &mut Graph, signals: &mut BTreeMap<i32, usize>, lit: i32| -> Res<Option<usize>> {
                if lit.abs() <= 1 {
                    return Ok(None);
                }
                if let Some(&i) = signals.get(&lit) {
                    return Ok(Some(i));
                }
                let source = *signals.get(&-lit).ok_or("missing synthesis input")?;
                let wire = if let Some(&i) = nets.get(&lit) {
                    i
                } else {
                    g.generated(top, "", 1)?
                };
                let inv = g.generated(top, "$_NOT_", 1)?;
                g.link_pin(inv, source, "A", false, true);
                g.link_pin(inv, wire, "Y", true, true);
                signals.insert(lit, wire);
                Ok(Some(wire))
            };
        for (i, node) in f.replay_cone(roots) {
            let (kind, a, b) = match node {
                Op::And(a, b) => ("$_AND_", a, b),
                Op::Parity(a, b) => ("$_XOR_", a, b),
                Op::Input => continue,
            };
            let cell = g.generated(top, kind, 1)?;
            for (p, lit) in [("A", a), ("B", b)] {
                if let Some(net) = resolve(&mut g, &mut signals, lit)? {
                    g.link_pin(cell, net, p, false, true);
                }
            }
            let wi = if let Some(&id) = nets.get(&(i as i32)) {
                id
            } else {
                g.generated(top, "", 1)?
            };
            g.link_pin(cell, wi, "Y", true, true);
            signals.insert(i as i32, wi);
        }
        for (name, word) in &frame.signals {
            if let Some(dst) = g.lookup(top, name) {
                if state.contains_key(name) || inputs.contains_key(name) {
                    continue;
                }
                for bit in word {
                    if !signals.contains_key(&bit.one.abs()) && !d.outputs.contains_key(name) {
                        continue;
                    }
                    if let Some(src) = resolve(&mut g, &mut signals, bit.one)? {
                        if src != dst {
                            g.edges.push(Edge {
                                src,
                                dst,
                                port: None,
                            });
                        }
                    }
                }
            }
        }
        for (name, word) in &frame.next {
            let dst = g.lookup(top, name).ok_or("missing state word")?;
            let k = if mapped {
                "$dff"
            } else if d.edge.as_ref().is_some_and(|(_, p)| !*p) {
                "$_DFF_N_"
            } else {
                "$_DFF_P_"
            };
            for group in word.chunks(if mapped { word.len() } else { 1 }) {
                let cell = g.generated(top, k, group.len())?;
                g.link_pin(cell, dst, "Q", true, false);
                if let Some((clk, _)) = &d.edge {
                    if let Some(net) = g.lookup(top, clk) {
                        g.link_pin(cell, net, if mapped { "CLK" } else { "C" }, false, false);
                    }
                }
                for bit in group {
                    if let Some(net) = resolve(&mut g, &mut signals, bit.one)? {
                        g.link_pin(cell, net, "D", false, false);
                    }
                }
            }
        }
        g.clean(false)?;
        *self = g;
        Ok(())
    }

    pub fn rebuild(
        &mut self,
        commands: &[Vec<String>],
        top: &str,
        lib: &Library,
        internal: bool,
    ) -> Res<()> {
        // Saved selections are names, never positions in a previous graph.
        let names = |set: &Set| {
            set.iter()
                .map(|&i| (self.items[i].module.clone(), self.items[i].name.clone()))
                .collect::<Vec<_>>()
        };
        let saved: Vec<_> = self
            .saved
            .iter()
            .map(|(k, v)| (k.clone(), names(v)))
            .collect();
        let current = names(&self.current);
        let full = current.len() == self.items.len();
        let active = self.active.clone();
        let mut lowered = self.lowered;
        for cmd in commands {
            let kind = cmd[0].as_str();
            let flatten = cmd.iter().any(|w| w == "-flatten");
            if matches!(kind, "hierarchy" | "prep" | "synth") {
                self.reachable(top)?;
            }
            if matches!(kind, "prep" | "proc" | "synth") && !lowered {
                self.processes(lib)?;
                lowered = true;
            }
            if kind == "flatten" || flatten {
                self.flatten(top)?;
            }
            match kind {
                "memory_collect" => self.collect_memory()?,
                "memory" if cmd.iter().any(|w| w == "-nomap") => self.collect_memory()?,
                "synth" => self.synthesized(lib, top, internal, false)?,
                "memory" | "memory_map" => self.synthesized(lib, top, internal, true)?,
                "simplemap" => self.simplemap()?,
                "opt" | "opt_clean" | "clean" => self.clean(cmd.iter().any(|w| w == "-purge"))?,
                "prep" => {
                    self.clean(false)?;
                    self.collect_memory()?;
                }
                _ => {}
            }
        }
        self.lowered = lowered;
        self.active = active;
        let find = |keys: Vec<(String, String)>| {
            keys.iter()
                .filter_map(|k| self.index.get(k).copied())
                .collect()
        };
        let restored = saved.into_iter().map(|(k, v)| (k, find(v))).collect();
        self.current = if full {
            (0..self.items.len()).collect()
        } else {
            find(current)
        };
        self.saved = restored;
        Ok(())
    }
}
