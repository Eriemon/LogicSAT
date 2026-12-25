//! Structural checks on the elaborated design, before a SAT or BLIF
//! result may be used. Writes in a process share an owner, separate
//! processes and instance outputs never get an implicit priority.
use super::*;

#[derive(Default)]
struct Coverage {
    // Scalar ranges and complete, statically addressed memory words.
    lanes: BTreeSet<(String, usize)>,
    words: BTreeSet<String>,
    dynamic: BTreeSet<String>,
}

impl Eval<'_, '_> {
    fn claims(&self, code: &Action, out: &mut Coverage) -> Res<()> {
        let s = &self.design.template;
        match code {
            Action::List(items) => {
                for a in items {
                    self.claims(a, out)?;
                }
            }
            Action::Branch(test, a, b) => {
                // A constant generate iteration can make a branch unreachable.
                // Unknown inputs still require both paths.
                if let Ok(x) = self.index(test, s) {
                    self.claims(if x == 0 { b } else { a }, out)?;
                } else {
                    self.claims(a, out)?;
                    self.claims(b, out)?;
                }
            }
            Action::Covered(_, a) | Action::Active(_, a, _) => self.claims(a, out)?,
            Action::Loop(..) => {
                let mut expanded = code.clone();
                if crate::hierarchy::expand_writes(
                    &mut expanded,
                    self.design.lib,
                    self.design.module,
                    self.circuit,
                    &mut 8192,
                )
                .is_ok()
                {
                    self.claims(&expanded, out)?;
                } else {
                    let mut targets = BTreeSet::new();
                    writes(code, &mut targets)?;
                    for name in targets {
                        if s.arrays.contains_key(&name) {
                            out.dynamic.insert(name);
                        } else if let Some(&w) = s.widths.get(&name) {
                            out.lanes.extend((0..w).map(|j| (name.clone(), j)));
                        }
                    }
                }
            }
            Action::Assign(dest, _, _) => {
                let parts = if let Expr::Join(v) = dest {
                    v.as_slice()
                } else {
                    std::slice::from_ref(dest)
                };
                for part in parts {
                    let name = root(part)?;
                    if s.arrays.contains_key(name) {
                        if self
                            .design
                            .module
                            .names
                            .iter()
                            .any(|d| d.name == name && d.kind == "input")
                        {
                            return Err(format!("driven array input {name}"));
                        }
                        let mut path = vec![];
                        let mut base = part;
                        while let Expr::Slice(prev, index, _) = base {
                            path.push(index);
                            base = prev;
                        }
                        let mut word = name.to_owned();
                        while s.arrays.contains_key(&word) {
                            let Some(k) = path.pop().and_then(|expr| self.index(expr, s).ok())
                            else {
                                out.dynamic.insert(name.to_owned());
                                break;
                            };
                            word = varname(&word, k as isize);
                        }
                        if !s.widths.contains_key(&word) {
                            continue;
                        }
                        if path.is_empty() {
                            out.words.insert(word);
                        } else {
                            out.dynamic.insert(name.to_owned());
                        }
                    } else if s.widths.contains_key(name) {
                        let a = Action::Assign(part.clone(), Expr::Id("0".into()), false);
                        self.driven_lanes(&a, s, &mut out.lanes, &BTreeSet::new())?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
}

impl Design<'_> {
    pub(crate) fn indexed_memory(&self, f: &Logic) -> Res<Option<String>> {
        if self.template.arrays.is_empty() {
            return Ok(None);
        }
        let ev = Eval {
            circuit: f,
            design: self,
            level: 0,
        };
        let mut claims = Coverage::default();
        for proc in &self.module.synchronous {
            ev.claims(&proc.code, &mut claims)?;
        }
        Ok(claims
            .dynamic
            .into_iter()
            .find(|name| self.template.arrays.contains_key(name)))
    }

    pub fn check_drivers(&self, f: &Logic) -> Res<()> {
        let ev = Eval {
            circuit: f,
            design: self,
            level: 0,
        };
        let mut comb = Coverage::default();
        let mut aliases = BTreeMap::new();
        let mut continuous = Coverage::default();
        // Initial values of variables are not continuous drivers. Wire
        // declaration assignments, in contrast, are separate drivers.
        let nets: BTreeSet<_> = self
            .module
            .names
            .iter()
            .filter(|d| d.kind == "wire")
            .map(|d| d.name.as_str())
            .collect();
        for code in self
            .setup
            .iter()
            .filter(|a| matches!(a,Action::Assign(Expr::Id(n),..) if nets.contains(n.as_str())))
            .chain(&self.module.body)
        {
            // Repeated identical continuous wire aliases denote one net.
            if let Action::Assign(Expr::Id(net), Expr::Id(src), false) = code {
                if aliases.insert(net, src) == Some(src) {
                    continue;
                }
            }
            let mut owned = Coverage::default();
            ev.claims(code, &mut owned)?;
            if let Some((name, bit)) = owned.lanes.intersection(&comb.lanes).next() {
                return Err(format!(
                    "conflicting combinational drivers for {name}[{bit}]"
                ));
            }
            if let Some((name, bit)) = owned
                .lanes
                .iter()
                .find(|(n, _)| self.inputs.contains_key(n))
            {
                return Err(format!("driven input {name}[{bit}]"));
            }
            if let Some(row) = owned.words.intersection(&comb.words).next() {
                return Err(format!("conflicting memory drivers for {row}"));
            }
            if !self.module.start.is_empty() && matches!(code, Action::Assign(..)) {
                continuous.lanes.extend(owned.lanes.iter().cloned());
                continuous.words.extend(owned.words.iter().cloned());
            }
            comb.lanes.extend(owned.lanes);
            comb.words.extend(owned.words);
            comb.dynamic.extend(owned.dynamic);
        }
        // A procedural initialization cannot drive a variable that
        // already has a continuous driver. A register's initial value
        // and its subsequent clocked update remain distinct.
        for init in &self.module.start {
            let mut at_start = Coverage::default();
            ev.claims(init, &mut at_start)?;
            for (name, bit) in at_start.lanes.intersection(&continuous.lanes) {
                // A direct alias of a state word receives its initial
                // value on that word during design construction.
                if aliases
                    .get(name)
                    .is_some_and(|src| self.regs.get(*src) == self.template.widths.get(name))
                {
                    continue;
                }
                return Err(format!("initial and continuous drivers for {name}[{bit}]"));
            }
            if let Some(word) = at_start.words.intersection(&continuous.words).next() {
                return Err(format!("initial and continuous memory drivers for {word}"));
            }
        }
        let mut assigned = BTreeSet::new();
        let mut indexed = BTreeSet::new();
        for p in &self.module.synchronous {
            let mut owned = Coverage::default();
            ev.claims(&p.code, &mut owned)?;
            if let Some((name, bit)) = owned.lanes.intersection(&comb.lanes).next() {
                return Err(format!(
                    "clocked and combinational drivers for {name}[{bit}]"
                ));
            }
            if let Some(word) = owned.words.intersection(&assigned).next() {
                return Err(format!("multiple clocked writers for {word}"));
            }
            if let Some(word) = owned.words.intersection(&comb.words).next() {
                return Err(format!("clocked and combinational writers for {word}"));
            }
            assigned.extend(owned.words);
            indexed.extend(owned.dynamic);
        }
        // An unspecified row does not become a free register just
        // because a different address has a writer. Only construct a
        // symbolic frame when such a row actually exists.
        let missing: Vec<_> = self
            .regs
            .keys()
            .filter(|id| {
                id.split_once('[').is_some_and(|(base, _)| {
                    self.template.arrays.contains_key(base)
                        && !indexed.contains(base)
                        && !assigned.contains(*id)
                        && !self.initial.contains_key(*id)
                })
            })
            .collect();
        if missing.is_empty() {
            return Ok(());
        }
        let state = crate::equiv::fresh(f, &self.regs);
        let mut unused = BTreeMap::new();
        for id in missing {
            for b in &state[id] {
                unused.insert(b.one.abs(), id);
            }
        }
        let frame = self.frame(f, &crate::equiv::fresh(f, &self.inputs), &state)?;
        for name in self.outputs.keys() {
            for pin in f.support(&frame.signals[name]) {
                if let Some(missing) = unused.get(&pin) {
                    return Err(format!("undriven memory word {missing} feeds {name}"));
                }
            }
        }
        Ok(())
    }
}
