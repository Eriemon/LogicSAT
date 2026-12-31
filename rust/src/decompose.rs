//! Word-level identities and independently checked SAT groups.
use crate::logic::{Bit, Logic, Op, F, T};
use crate::rtl::Res;
use crate::sat::{Answer, Lit};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::{Duration, Instant};

// Boolean variables are idempotent. The largest variable must be eliminated
// first so terms from separate fanout paths can cancel before expansion.
struct Polynomial {
    rows: BTreeMap<Vec<Lit>, u128>,
    mask: u128,
    left: usize,
}
impl Polynomial {
    fn add(&mut self, mut key: Vec<Lit>, weight: u128) -> Option<()> {
        if weight & self.mask == 0 || key.contains(&F) {
            return Some(());
        }
        self.left = self.left.checked_sub(1)?;
        if key.len() > 24 || self.rows.len() >= 8192 {
            return None;
        }
        if let Some(i) = key.iter().position(|&x| x < 0) {
            let x = key.swap_remove(i);
            self.add(key.clone(), weight)?;
            key.push(-x);
            return self.add(key, weight.wrapping_neg());
        }
        key.retain(|&x| x != T);
        key.sort_unstable_by(|a, b| b.cmp(a));
        key.dedup();
        let v = self
            .rows
            .get(&key)
            .copied()
            .unwrap_or(0)
            .wrapping_add(weight)
            & self.mask;
        if v == 0 {
            self.rows.remove(&key);
        } else {
            self.rows.insert(key, v);
        }
        Some(())
    }

    fn cancel(mut self, f: &Logic, cut: &HashSet<Lit>) -> Option<()> {
        let graph = f.operations();
        while let Some((mut key, w)) = self.rows.pop_last() {
            // Inputs and cut literals may have larger IDs than a remaining
            // gate. Find the next expandable term without dropping constants.
            let Some(i) = key
                .iter()
                .position(|z| !cut.contains(z) && !matches!(graph[*z as usize], Op::Input))
            else {
                // An unmatched monomial is not a counterexample. SAT decides.
                return None;
            };
            let z = key.swap_remove(i);
            match graph[z as usize] {
                Op::Input => return None,
                Op::And(x, y) => {
                    key.extend([x, y]);
                    self.add(key, w)?;
                }
                Op::Parity(x, y) => {
                    let mut one = key.clone();
                    one.push(x);
                    self.add(one, w)?;
                    let mut other = key.clone();
                    other.push(y);
                    self.add(other, w)?;
                    key.extend([x, y]);
                    self.add(key, w.wrapping_mul(2).wrapping_neg())?;
                }
            }
        }
        Some(())
    }
}

// Compare modulo 2^width. A cut is a shared symbolic value, never an
// assumption about carry, sign extension, or divisibility.
pub(crate) fn identity(f: &Logic, op: &str, a: &[Bit], b: &[Bit], y: &[Bit]) -> bool {
    let width = y.len();
    if width == 0
        || width > 128
        || a.len() != width
        || (op != "=" && b.len() != width)
        || !a.iter().chain(b).chain(y).all(|x| x.known())
    {
        return false;
    }
    // Full adders also admit independent one-column certificates. Using
    // the actual carry cut avoids expanding the entire borrow chain.
    if matches!(op, "-" | "+") {
        let mut carry = if op == "-" { T } else { F };
        let mut matched = true;
        for j in 0..width {
            let x = a[j].one;
            let v = if op == "-" { -b[j].one } else { b[j].one };
            let parity = f.xor(x, v);
            if f.xor(parity, carry) != y[j].one {
                matched = false;
                break;
            }
            carry = f.or(f.and(x, v), f.and(parity, carry));
        }
        if matched {
            return true;
        }
    }
    let mut p = Polynomial {
        rows: BTreeMap::new(),
        mask: u128::MAX >> (128 - width),
        left: if op == "=" { 6000 } else { 120_000 },
    };
    let cut = if op == "=" {
        HashSet::new()
    } else {
        a.iter().chain(b).map(|x| x.one.abs()).collect()
    };
    let result = (|| {
        for j in 0..width {
            let w = 1u128 << j;
            p.add(vec![y[j].one], w.wrapping_neg())?;
            match op {
                "=" => p.add(vec![a[j].one], w)?,
                "+" | "-" => {
                    p.add(vec![a[j].one], w)?;
                    p.add(vec![b[j].one], if op == "+" { w } else { w.wrapping_neg() })?;
                }
                "*" => {
                    for k in 0..width - j {
                        p.add(vec![a[j].one, b[k].one], w << k)?;
                    }
                }
                _ => return None,
            }
        }
        p.cancel(f, &cut)
    })();
    result.is_some()
}

pub(crate) fn query(f: &Logic, goals: &[Lit], stop: Instant) -> Res<Answer> {
    let mut session =
        crate::sat::Projection::circuit(&f.operations(), goals, &[], &[], false).session();
    match session.ask(&[], stop)? {
        Answer::Sat(m) => {
            let mut full = session.expand(&m);
            f.replay(&mut full, goals)?;
            Ok(Answer::Sat(full))
        }
        other => Ok(other),
    }
}

#[derive(Default)]
pub(crate) struct Groups {
    pub guard: Option<Lit>,
    pub total: usize,
    pub algebra: usize,
    pub groups: usize,
    pub sat: usize,
    pub exhaustive: usize,
    pub pending: Vec<(String, Vec<Lit>)>,
}
impl Groups {
    pub fn compare(
        &mut self,
        f: &Logic,
        name: String,
        reference: &[Bit],
        candidate: &[Bit],
    ) -> Res<()> {
        if reference.len() != candidate.len() || reference.is_empty() {
            return Err(format!("invalid endpoint width {name}"));
        }
        self.total += reference.len();
        for (i, (a, b)) in reference.chunks(32).zip(candidate.chunks(32)).enumerate() {
            if a == b {
                continue;
            }
            if a.len() >= 4 && a.len() <= 32 && identity(f, "=", a, &[], b) {
                self.algebra += 1;
                continue;
            }
            let bits: Vec<_> = a
                .iter()
                .zip(b)
                .map(|(x, y)| -f.same(&[*x], &[*y], false))
                .collect();
            self.add(&name, i * 32, &bits);
        }
        Ok(())
    }
    pub fn add(&mut self, name: &str, offset: usize, bits: &[Lit]) {
        for (i, group) in bits.chunks(8).enumerate() {
            if group.iter().any(|&x| x != F) {
                self.pending
                    .push((format!("{name}[{}]", offset + 8 * i), group.to_vec()));
            }
        }
    }

    // Resolve common intermediate functions once, before replicating
    // arbitration and update logic across control cofactors. A simulation
    // class only proposes a match. Each merge needs an unconditional proof.
    pub(crate) fn reference(
        &mut self,
        f: &Logic,
        pins: &BTreeMap<String, Lit>,
        outputs: &BTreeMap<String, Lit>,
        selector: &[Lit],
        deadline: Instant,
    ) -> Res<Answer> {
        let mut original = Vec::new();
        if !self.pending.is_empty()
            && selector.is_empty()
            && (1024..=131072).contains(&f.operations().len())
        {
            original.extend(
                self.pending
                    .iter()
                    .flat_map(|(_, bits)| bits.iter().copied()),
            );
            let map = crate::sweep::reduce(
                f,
                &original,
                deadline.min(Instant::now() + Duration::from_secs(1)),
            )?;
            for (_, bits) in &mut self.pending {
                for x in bits {
                    *x = map[x.unsigned_abs() as usize] * x.signum();
                }
            }
            self.pending
                .retain(|(_, bits)| bits.iter().any(|&x| x != F));
        }
        let mut result = if selector.is_empty() || self.pending.len() < 8 {
            self.split(f, pins, outputs, deadline)?
        } else {
            println!("c internal selector bits={}", selector.len());
            self.split_on(f, selector, deadline)?
        };
        if let Answer::Sat(model) = &mut result {
            if !original.is_empty() {
                f.replay(model, &[self.guard.unwrap_or(T)])?;
                if !original.iter().any(|&x| crate::sat::holds(model, x)) {
                    return Err("original endpoint witness failed".into());
                }
            }
        }
        Ok(result)
    }

    // Split on a small control word. Every assignment has to close,
    // including encodings not seen in simulation. Rebuild the joint
    // cone once per assignment and replay any witness on the original.
    pub fn split(
        &mut self,
        f: &Logic,
        pins: &BTreeMap<String, Lit>,
        outputs: &BTreeMap<String, Lit>,
        deadline: Instant,
    ) -> Res<Answer> {
        if self.pending.len() < 8 {
            return self.solve(f, deadline);
        }
        let mut buses: BTreeMap<&str, Vec<Lit>> = BTreeMap::new();
        for (k, &x) in pins {
            if let Some((word, _)) = k.rsplit_once('_') {
                if !word.contains('[')
                    && (word.starts_with("i_") || word.starts_with("q_"))
                {
                    buses.entry(word).or_default().push(x);
                }
            }
        }
        // Count distinct next-state endpoints reached by a small word.
        // A heavily replicated address decoder can dominate direct fanout.
        // Track up to one machine word of candidates, never a name prefix
        // of a larger set. A tie leaves the ordinary SAT path available.
        let candidates: Vec<_> = buses.iter()
            .filter(|(key,b)| key.starts_with("q_") && (2..=4).contains(&b.len()))
            .map(|(_,b)| b).collect();
        let mut control = Vec::new();
        if !candidates.is_empty() && candidates.len() <= 64 {
            let ops = f.operations();
            let mut mask = vec![0u64; ops.len()];
            for (i,bus) in candidates.iter().enumerate() {
                for &x in bus.iter() {
                    mask[x.unsigned_abs() as usize] |= 1u64 << i;
                }
            }
            for (i,op) in ops.iter().enumerate() {
                if let Op::And(a,b) | Op::Parity(a,b) = *op {
                    mask[i] = mask[a.unsigned_abs() as usize] | mask[b.unsigned_abs() as usize];
                }
            }
            let mut scores = vec![0usize; candidates.len()];
            for (key, &x) in outputs {
                if !key.starts_with("d_") { continue; }
                let mut drivers = mask[x.unsigned_abs() as usize];
                while drivers != 0 {
                    scores[drivers.trailing_zeros() as usize] += 1;
                    drivers &= drivers - 1;
                }
            }
            let mut best = 0;
            for (i,score) in scores.into_iter().enumerate() {
                if score > best {
                    best = score;
                    control = candidates[i].clone();
                } else if score == best {
                    control.clear();
                }
            }
        }
        // A memory read can depend on several small independent address buses.
        // Restrict all bits of these ports together, never a subset of values.
        if f.operations().len() > 8192 && control.is_empty() {
            let primary: Vec<_> = buses
                .iter()
                .filter(|(k, b)| k.starts_with("i_") && (2..=4).contains(&b.len()))
                .flat_map(|(_, b)| b.iter().copied())
                .collect();
            // Small primary controls cost more repeated propagation than they save.
            if primary.len() >= 6 && primary.len() + control.len() <= 10 {
                control.extend(primary);
            }
        }
        if control.is_empty() {
            return self.solve(f, deadline);
        }
        self.split_on(f, &control, deadline)
    }

    // Enumerate the selector's whole domain. An internal literal has
    // a defining equation. In each cofactor first reconstruct its driver,
    // add the exact equality to the guard, then specialize its fanout.
    pub(crate) fn split_on(
        &mut self,
        f: &Logic,
        control: &[Lit],
        deadline: Instant,
    ) -> Res<Answer> {
        if control.is_empty() || control.len() > 10 {
            return Err("invalid control partition width".into());
        }
        let guard = self.guard.unwrap_or(T);
        let cone = f.replay_cone(
            self.pending
                .iter()
                .flat_map(|p| p.1.iter().copied())
                .chain([guard])
                .chain(control.iter().copied()),
        );
        println!(
            "c control partition cases={} nodes={}",
            1 << control.len(),
            cone.len()
        );
        let graph = f.operations();
        let leaves: Vec<_> = graph
            .iter()
            .enumerate()
            .skip(2)
            .filter_map(|(i, op)| matches!(op, Op::Input).then_some(i))
            .collect();
        // Positive conjunctions force these primary literals on every
        // satisfying path. Do not substitute an unproven internal gate.
        let mut stack = vec![guard];
        let mut fixed = BTreeMap::new();
        let mut visited = HashSet::new();
        while let Some(l) = stack.pop() {
            if l.abs() <= 1 || !visited.insert(l) {
                continue;
            }
            match graph[l.unsigned_abs() as usize] {
                Op::And(a, b) if l > 0 => stack.extend([a, b]),
                Op::Input => {
                    fixed.insert(l.unsigned_abs() as usize, l.signum());
                }
                _ => (),
            }
        }
        let mut chosen = HashMap::new();
        for (j, &v) in control.iter().enumerate() {
            if v <= 1 || v as usize >= graph.len() || chosen.insert(v as usize, j).is_some() {
                return Err("invalid control variable".into());
            }
        }
        let internal = control
            .iter()
            .any(|&v| !matches!(graph[v as usize], Op::Input));
        let mut open = false;
        for pattern in 0..1usize << control.len() {
            if Instant::now() >= deadline {
                return Ok(Answer::Open);
            }
            let g = Logic::new(false);
            let mut aliases = vec![0; graph.len()];
            aliases[1] = 1;
            let mut branch = T;
            let polarity = |j: usize| if pattern >> j & 1 != 0 { T } else { F };
            for (j, &x) in control.iter().enumerate() {
                if matches!(graph[x as usize], Op::Input) {
                    aliases[x as usize] = polarity(j);
                }
            }
            for (&j, &constant) in &fixed {
                if aliases[j] == 0 {
                    aliases[j] = constant;
                }
            }
            for &j in &leaves {
                if aliases[j] == 0 {
                    aliases[j] = g.inputs(1)[0].one;
                }
            }
            for &(j, o) in &cone {
                let at = |x: Lit| aliases[x.unsigned_abs() as usize] * x.signum();
                let driver = match o {
                    Op::And(a, b) => g.and(at(a), at(b)),
                    Op::Parity(a, b) => g.xor(at(a), at(b)),
                    Op::Input => unreachable!(),
                };
                aliases[j] = driver;
                if internal {
                    if let Some(&index) = chosen.get(&j) {
                        let sign = polarity(index);
                        branch = g.and(branch, sign * driver);
                        aliases[j] = sign;
                    }
                }
            }
            let at = |x: Lit| aliases[x.unsigned_abs() as usize] * x.signum();
            let premise = g.and(branch, at(guard));
            if premise == F {
                continue;
            }
            let mut part = Groups {
                guard: Some(premise),
                ..Default::default()
            };
            for (name, ls) in &self.pending {
                let bits: Vec<_> = ls.iter().copied().map(at).collect();
                if bits.iter().any(|&x| x != F) {
                    part.pending.push((name.clone(), bits));
                }
            }
            let answer = part.solve(&g, deadline)?;
            self.groups += part.groups;
            self.sat += part.sat;
            self.exhaustive += part.exhaustive;
            match answer {
                Answer::Open => open = true,
                Answer::Unsat => (),
                Answer::Sat(local) => {
                    let mut full = vec![false; graph.len()];
                    for (j, &v) in aliases.iter().enumerate().skip(2) {
                        if matches!(graph[j], Op::Input) {
                            full[j] = crate::sat::holds(&local, v);
                        }
                    }
                    f.replay(&mut full, &[guard])?;
                    if control
                        .iter()
                        .enumerate()
                        .any(|(j, &lit)| !crate::sat::holds(&full, lit * polarity(j)))
                    {
                        return Err("selector witness failed replay".into());
                    }
                    if !self
                        .pending
                        .iter()
                        .flat_map(|p| p.1.iter())
                        .any(|&x| crate::sat::holds(&full, x))
                    {
                        return Err("partition witness failed".into());
                    }
                    return Ok(Answer::Sat(full));
                }
            }
        }
        if open {
            Ok(Answer::Open)
        } else {
            Ok(Answer::Unsat)
        }
    }
    pub fn solve(&mut self, f: &Logic, deadline: Instant) -> Res<Answer> {
        let mut pending = std::mem::take(&mut self.pending);
        // A block shares only its unconditional CNF and the proved invariant.
        // Assumption conflicts go through the same incremental RUP checker.
        if pending.len() >= 16 {
            let mut retry = vec![];
            for block in pending.chunks(64) {
                if Instant::now() >= deadline {
                    return Ok(Answer::Open);
                }
                let goals: Vec<_> = block
                    .iter()
                    .map(|(_, g)| f.any(g.iter().copied()))
                    .collect();
                let guard = self.guard.unwrap_or(T);
                let mut session =
                    crate::sat::Projection::circuit(&f.operations(), &[guard], &goals, &[], false)
                        .session();
                for (item, &goal) in block.iter().zip(&goals) {
                    if Instant::now() >= deadline {
                        return Ok(Answer::Open);
                    }
                    self.groups += 1;
                    self.sat += 1;
                    let stop = deadline.min(Instant::now() + Duration::from_millis(750));
                    match session.ask(&[goal], stop)? {
                        Answer::Unsat => (),
                        Answer::Open => retry.push(item.clone()),
                        Answer::Sat(local) => {
                            let mut full = session.expand(&local);
                            f.replay(&mut full, &[guard, goal])?;
                            let bit = item
                                .1
                                .iter()
                                .position(|&x| crate::sat::holds(&full, x))
                                .ok_or("batch replay failed")?;
                            println!("c mismatch group={} offset={bit}", item.0);
                            return Ok(Answer::Sat(full));
                        }
                    }
                }
            }
            pending = retry;
        }
        let mut unresolved = false;
        while let Some((key, group)) = pending.pop() {
            if Instant::now() >= deadline {
                return Ok(Answer::Open);
            }
            self.groups += 1;
            let bad = f.and(self.guard.unwrap_or(T), f.any(group.iter().copied()));
            if bad == F {
                continue;
            }
            if f.exhaustive_false(bad).is_some() {
                self.exhaustive += 1;
                continue;
            }
            self.sat += 1;
            let stop = if group.len() > 1 {
                deadline.min(Instant::now() + Duration::from_millis(450))
            } else {
                deadline.min(Instant::now() + Duration::from_secs(2))
            };
            match query(f, &[bad], stop)? {
                Answer::Unsat => (),
                Answer::Sat(m) => {
                    let bit = group
                        .iter()
                        .position(|&v| crate::sat::holds(&m, v))
                        .ok_or("group replay failed")?;
                    println!("c mismatch group={key} offset={bit}");
                    return Ok(Answer::Sat(m));
                }
                Answer::Open if group.len() > 1 => {
                    let mid = group.len() / 2;
                    pending.push((format!("{key}+{mid}"), group[mid..].to_vec()));
                    pending.push((key, group[..mid].to_vec()));
                }
                Answer::Open => unresolved = true,
            }
        }
        if unresolved {
            Ok(Answer::Open)
        } else {
            Ok(Answer::Unsat)
        }
    }
}
