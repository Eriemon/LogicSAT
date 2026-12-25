//! Prove a relation inductive. Shared data registers remain universally free.
//! The control relation is the closure of the reset pair, discovered by SAT.
use crate::elab::{Design, Signals};
use crate::equiv::*;
use crate::logic::*;
use crate::rtl::Res;
use crate::sat::{holds, Lit, Verdict};
use std::collections::{BTreeSet, VecDeque};

pub fn events(f: &Logic, p: &Plan, a: &Design, b: &Design) -> Res<bool> {
    if a.initial != b.initial || a.regs != b.regs {
        if p.eqy_depth.is_some() && p.sync == [true, true] && a.separate_events && b.separate_events
        {
            return crate::refinement::events(f, p, a, b);
        }
        return Err("event state mapping or initial values differ".into());
    }
    f.initial_step.set(None);
    let input = fresh(f, &a.inputs);
    let other = translate(p, &input);
    let states = fresh(f, &a.regs);
    let x = a.frame(f, &input, &states)?;
    let y = b.frame(f, &other, &states)?;
    let mut guards = out(f, p, a, &x, Some(&y))?;
    let left = a.reactions(f, &input, &states)?;
    let right = b.reactions(f, &other, &states)?;
    if left.len() != right.len() {
        return Err("different number of event processes".into());
    }
    for (group, opposite) in left.iter().zip(&right) {
        if group.keys().ne(opposite.keys()) {
            return Err("event or write mapping differs".into());
        }
        for (id, word) in group {
            let rhs = &opposite[id];
            if word.len() != rhs.len() {
                return Err("event response width".into());
            }
            if word != rhs {
                guards.push((id.clone(), -f.same(word, rhs, false)));
            }
        }
    }
    for (name, bad) in guards {
        if bad != F && !matches!(test(f, &[bad], p.deadline)?, Verdict::Refuted(_)) {
            println!("UNKNOWN event boundary {name}");
            return Ok(false);
        }
    }
    println!("s EVENT_INDUCTIVE processes={}", left.len());
    Ok(true)
}

pub fn prove(f: &Logic, p: &Plan, a: &Design, b: Option<&Design>) -> Res<bool> {
    if a.edge.is_none() {
        return Err("induction requires a sampled clock".into());
    }
    if b.is_none() {
        return temporal(f, p, a);
    }
    if p.settings.keys().any(|(t, _)| *t != 0) {
        return Err("time-specific constraint in pair induction".into());
    }
    let start = initial(f, p, a, false)?;
    let b = b.unwrap();
    if p.assumes {
        return Err("unmatched assumptions in pair induction".into());
    }
    let other = initial(f, p, b, true)?;
    if p.eqy_depth.is_some()
        && p.gold_x
        && p.recode.is_empty()
        && p.settings.is_empty()
        && a.uniform_events()
        && b.uniform_events()
        && a.asynchronous.is_none()
    {
        if let Some(verdict) = crate::refinement::prove(f, p, a, b, &start, &other)? {
            return Ok(verdict);
        }
    }
    // Try the identity relation before enumerating a large control space.
    // Initial equality and the exact same sampled event are preconditions.
    if a.regs == b.regs
        && start == other
        && !p.undef
        && p.settings.is_empty()
        && p.recode.is_empty()
        && a.uniform_events()
        && b.uniform_events()
        && a.asynchronous.is_none()
    {
        f.initial_step
            .set(if p.reset.is_none() { None } else { Some(ZERO) });
        let inputs = sample(f, p, a)?;
        let free = fresh(f, &a.regs);
        let frame = |design: &Design, pins: &Signals| {
            design
                .transition(f, pins, &free, true)
                .or_else(|_| design.frame(f, pins, &free))
        };
        let l = frame(a, &inputs)?;
        let r = frame(b, &translate(p, &inputs))?;
        let mut shared = BTreeSet::new();
        for (name, w) in &l.signals {
            if r.signals.get(name) == Some(w) {
                shared.extend(w.iter().map(|b| b.one.abs()).filter(|&id| id > 1));
            }
        }
        let mut goals = out(f, p, a, &l, Some(&r))?
            .into_iter()
            .map(|(_, bad)| bad)
            .collect::<Vec<_>>();
        // Equal ordered write intents preserve every row of an equal
        // memory. Never assume the write addresses or enables correspond.
        if l.writes.len() != r.writes.len() {
            goals.push(T);
        }
        for ((lname, la, ld, le), (rname, ra, rd, re)) in l.writes.iter().zip(&r.writes) {
            if lname != rname || la.len() != ra.len() || ld.len() != rd.len() {
                goals.push(T);
                break;
            }
            goals.push(f.xor(*le, *re));
            goals.push(f.and(*le, -f.same(la, ra, false)));
            goals.push(f.and(*le, -f.same(ld, rd, false)));
        }
        for (id, word) in &l.next {
            if *word != r.next[id] {
                goals.extend(
                    word.iter()
                        .zip(&r.next[id])
                        .map(|(x, y)| -f.same(&[*x], &[*y], false)),
                );
            }
        }
        goals.sort_unstable();
        goals.dedup();
        goals.retain(|&bad| bad != F);
        let mut closed = goals.is_empty();
        if !closed {
            let bad = f.any(goals);
            if crate::diagram::constant(f, bad, &shared) == Some(false) {
                closed = true;
            } else {
                let (n, cnf) = f.cut_formula(&[bad], &[], &shared);
                let limit = std::time::Instant::now() + std::time::Duration::from_secs(5);
                let budget = Some(p.deadline.map_or(limit, |t| t.min(limit)));
                closed = matches!(crate::sat::checked(n, &cnf, budget)?, Verdict::Refuted(_));
            }
        }
        if closed {
            println!("s INDUCTIVE shared_state={}", a.regs.len());
            return Ok(true);
        }
    }
    // Renamed or differently scoped state can have a simple functional
    // correspondence even when explicit reachable-pair enumeration explodes.
    if (p.eqy_depth.is_some() || (!p.undef && p.reset.is_none() && a.regs != b.regs))
        && state_projection(f, p, a, b, &start, &other)?
    {
        return Ok(true);
    }
    for (name, table) in &p.recode {
        let x = *a.regs.get(name).ok_or("missing reference state")?;
        let y = *b.regs.get(name).ok_or("missing implementation state")?;
        let valid = |v: &str, w: usize| v.len() == w && v.bytes().all(|b| b == b'0' || b == b'1');
        if table.keys().all(|k| k == "*")
            || table
                .iter()
                .any(|(k, v)| (k != "*" && !valid(k, x)) || !valid(v, y))
        {
            return Err("bad recode width or value".into());
        }
    }
    // Split small feedback cones out of the identity relation. Self-dependent
    // control with few external inputs often has many unreachable encodings.
    f.initial_step.set(Some(ZERO));
    let arbitrary = fresh(f, &a.regs);
    let probe = a.frame(f, &sample(f, p, a)?, &arbitrary)?;
    let common: BTreeSet<_> = start
        .iter()
        .filter_map(|(key, bits)| {
            if other.get(key) != Some(bits) || p.recode.contains_key(key) {
                return None;
            }
            let state = &arbitrary[key];
            if bits.len() == 1 && a.regs.len() <= 8 {
                return None;
            }
            if (2..=10).contains(&bits.len()) {
                let support = f.support(&probe.next[key]);
                let feedback = state.iter().filter(|b| support.contains(&b.one)).count();
                if feedback > 0 && support.len() - feedback <= 2 {
                    return None;
                }
            }
            Some(key.clone())
        })
        .collect();
    let select = |x: Signals| {
        x.into_iter()
            .filter(|(n, _)| !common.contains(n))
            .collect::<Signals>()
    };
    let mut queue = VecDeque::from([(select(start), select(other), p.reset.is_none())]);
    let mut seen = BTreeSet::new();
    let input = sample(f, p, a)?;
    let data: Signals = common
        .iter()
        .map(|n| {
            (
                n.clone(),
                if f.undef {
                    f.inputs_x(a.regs[n])
                } else {
                    f.inputs(a.regs[n])
                },
            )
        })
        .collect();
    let mut conditions = vec![];
    for ((_, n), v) in &p.settings {
        let w = input.get(n).ok_or("non-input constraint in induction")?;
        conditions.push(f.same(w, &parse_word(f, v, w.len())?, false));
    }
    if !matches!(test(f, &conditions, p.deadline)?, Verdict::Model(_)) {
        return Err("empty input space or timeout".into());
    }
    while let Some((mut x, mut y, initial_phase)) = queue.pop_front() {
        let key: Vec<_> = x
            .values()
            .chain(y.values())
            .flatten()
            .map(|b| (b.one, b.zero))
            .collect();
        if !seen.insert((initial_phase, key)) {
            continue;
        }
        for (reg, table) in &p.recode {
            let word = |v: &Word| {
                v.iter()
                    .rev()
                    .map(|&b| {
                        if b == ONE {
                            '1'
                        } else if b == ZERO {
                            '0'
                        } else {
                            'x'
                        }
                    })
                    .collect::<String>()
            };
            if table.get(&word(&x[reg])).or_else(|| table.get("*")) != Some(&word(&y[reg])) {
                return Err(format!("recode relation violated for {reg}"));
            }
        }
        if seen.len() > 128 {
            println!("UNKNOWN control closure");
            return Ok(false);
        }
        x.extend(data.clone());
        y.extend(data.clone());
        f.initial_step
            .set(Some(if initial_phase { ONE } else { ZERO }));
        let gold = a.frame(f, &input, &x)?;
        let gate = b.frame(f, &translate(p, &input), &y)?;
        f.initial_step.set(Some(ZERO));
        let mut edges = (gold, gate);
        // A hidden register can differ while two consecutive operations cancel.
        // Extend the segment until it rejoins the relation, checking every
        // intermediate output and using fresh inputs for every edge.
        let max_span = p.eqy_depth.unwrap_or(3).min(128);
        for distance in 1..=max_span {
            for (name, fail) in out(f, p, a, &edges.0, Some(&edges.1))? {
                if fail == F {
                    continue;
                }
                let mut c = conditions.clone();
                c.push(fail);
                if !matches!(test(f, &c, p.deadline)?, Verdict::Refuted(_)) {
                    println!("UNKNOWN open output {name}");
                    return Ok(false);
                }
            }
            let mut open = false;
            for k in &common {
                let fail = -f.same(&edges.0.next[k], &edges.1.next[k], false);
                if fail == F {
                    continue;
                }
                let mut c = conditions.clone();
                c.push(fail);
                if !matches!(test(f, &c, p.deadline)?, Verdict::Refuted(_)) {
                    open = true;
                    break;
                }
            }
            if !open {
                break;
            }
            if distance == max_span || !p.settings.is_empty() || !p.recode.is_empty() {
                println!("UNKNOWN open state relation");
                return Ok(false);
            }
            let next = sample(f, p, a)?;
            edges = (
                a.frame(f, &next, &edges.0.next)?,
                b.frame(f, &translate(p, &next), &edges.1.next)?,
            );
        }
        let u = select(edges.0.next);
        let v = select(edges.1.next);
        if u.is_empty() && v.is_empty() && !initial_phase {
            continue;
        }
        let mut allowed = conditions.clone();
        loop {
            match test(f, &allowed, p.deadline)? {
                Verdict::Open => {
                    println!("UNKNOWN");
                    return Ok(false);
                }
                Verdict::Refuted(_) => break,
                Verdict::Model(m) => {
                    let mut block = vec![];
                    let mut evaluate = |state: &Signals| -> Signals {
                        state
                            .iter()
                            .map(|(k, w)| {
                                let val: Word = w
                                    .iter()
                                    .map(|bit| Bit {
                                        one: if holds(&m, bit.one) { T } else { F },
                                        zero: if holds(&m, bit.zero) { T } else { F },
                                    })
                                    .collect();
                                block.push(-f.same(w, &val, false));
                                (k.clone(), val)
                            })
                            .collect()
                    };
                    let next = (evaluate(&u), evaluate(&v), false);
                    queue.push_back(next);
                    if queue.len() > 512 {
                        println!("UNKNOWN control frontier");
                        return Ok(false);
                    }
                    allowed.push(f.any(block));
                }
            }
        }
    }
    println!("s INDUCTIVE relation={}", seen.len());
    Ok(true)
}

// The base follows the specified reset/initial state. A separate unrestricted
// symbolic path supplies the induction step, without importing a time-specific
// stimulus that would incorrectly constrain an arbitrary starting position.
fn temporal(f: &Logic, p: &Plan, a: &Design) -> Res<bool> {
    if p.props.is_empty() && !p.assertions {
        return Err("induction requires a property".into());
    }
    let prefix = p.steps.unwrap_or(0);
    let max = p.max_steps.unwrap_or(128);
    if prefix > 4096 || max > 4096 || max == 0 {
        return Err("induction expansion limit".into());
    }
    let mut step_plan = p.clone();
    step_plan.fminit.retain_stationary();
    step_plan.settings.retain(|(t, _), _| *t == 0);
    step_plan.defined.retain(|(t, _, _)| *t == 0);
    let mut base = if p.step_only {
        Signals::new()
    } else {
        initial(f, p, a, false)?
    };
    let mut arbitrary: Signals = a
        .regs
        .iter()
        .map(|(k, &w)| {
            (
                k.clone(),
                if p.undef && !p.defined_step {
                    f.inputs_x(w)
                } else {
                    f.inputs(w)
                },
            )
        })
        .collect();
    let mut initial_constraints = vec![];
    let mut environment = vec![];
    let mut induction_constraints = vec![];
    let mut previous: Vec<Signals> = Vec::new();
    let mut first_phase = F;
    let stationary = p.settings.keys().all(|(t, _)| *t == 0)
        && p.defined.iter().all(|(t, _, _)| *t == 0)
        && (!p.assumes || p.fminit.stationary());
    let mut dump = true;
    if !p.step_only {
        for i in 1..=prefix {
            f.initial_step.set(Some(if i == 1 && p.reset.is_none() {
                ONE
            } else {
                ZERO
            }));
            let frame = a.frame(f, &sample(f, p, a)?, &base)?;
            constraints(f, p, a, &frame, i, &mut initial_constraints)?;
            base = frame.next;
        }
    }
    for k in 1..=max {
        if !p.step_only {
            let t = prefix + k;
            if k == 1 {
                environment = initial_constraints.clone();
            }
            f.initial_step.set(Some(if t == 1 && p.reset.is_none() {
                ONE
            } else {
                ZERO
            }));
            let frame = a.frame(f, &sample(f, p, a)?, &base)?;
            let count = initial_constraints.len();
            constraints(f, p, a, &frame, t, &mut initial_constraints)?;
            environment.extend_from_slice(&initial_constraints[count..]);
            let bad = f.any(out(f, p, a, &frame, None)?.iter().map(|(_, l)| *l));
            if k > p.induction_skip {
                if !environment.is_empty() {
                    match test(f, &environment, p.deadline)? {
                        Verdict::Refuted(_) => return Err("base environment unreachable".into()),
                        Verdict::Open => {
                            println!("UNKNOWN timeout");
                            return Ok(false);
                        }
                        _ => {}
                    }
                }
                initial_constraints.push(bad);
                let result = test(f, &initial_constraints, p.deadline)?;
                initial_constraints.pop();
                match result {
                    Verdict::Model(_) => {
                        let mut witness = p.clone();
                        witness.induct = false;
                        witness.steps = Some(t);
                        witness.skip = prefix + p.induction_skip;
                        witness.settings.retain(|(at, _), _| *at <= t);
                        witness.defined.retain(|(at, _, _)| *at <= t);
                        let result = run(&witness, a, None, f)?;
                        p.negative_result.set(witness.negative_result.get());
                        return Ok(result);
                    }
                    Verdict::Open => {
                        println!("UNKNOWN timeout");
                        return Ok(false);
                    }
                    Verdict::Refuted(_) => {}
                }
            }
            initial_constraints.push(-bad);
            base = frame.next;
        }
        if p.base_only {
            continue;
        }
        let low = if k == 1 { 1 } else { k + 1 };
        for i in low..=k + 1 {
            // A first transition can depend on $initstate even when the
            // property itself does not. All later transitions are ordinary.
            let free_phase = i == 1 && prefix == 0 && p.reset.is_none();
            f.initial_step
                .set(if free_phase { None } else { Some(ZERO) });
            let frame = a.frame(f, &sample(f, &step_plan, a)?, &arbitrary)?;
            if free_phase {
                first_phase = f.initial_step.get().unwrap_or(ZERO).one;
            }
            constraints(f, &step_plan, a, &frame, i, &mut induction_constraints)?;
            let bad = f.any(out(f, p, a, &frame, None)?.iter().map(|(_, l)| *l));
            // A shortest violation cannot revisit an identical state on a
            // stationary path. Simple paths can be required in the step.
            if k > 1 && stationary {
                for (idx, prior) in previous.iter().enumerate() {
                    let diff = f.any(
                        arbitrary
                            .iter()
                            .map(|(id, w)| -f.same(w, &prior[id], false)),
                    );
                    induction_constraints.push(if idx == 0 {
                        f.or(diff, first_phase)
                    } else {
                        diff
                    });
                }
            }
            previous.push(arbitrary);
            arbitrary = frame.next;
            if i == k + 1 && k > p.induction_skip && k > p.start_steps && k % p.step_size == 0 {
                induction_constraints.push(bad);
                if dump && !p.dump.is_empty() {
                    let (n, c) = f.formula(&induction_constraints);
                    std::fs::write(&p.dump, dimacs(n, &c)).map_err(|e| e.to_string())?;
                    dump = false;
                }
                let result = test(f, &induction_constraints, p.deadline)?;
                induction_constraints.pop();
                match result {
                    Verdict::Refuted(_) => {
                        if p.step_only {
                            println!("s STEP_PROVED {k}");
                        } else if p.induction_skip > 0 || (p.defined_step && p.undef) {
                            println!(
                                "s CONDITIONAL_INDUCTION {k} assumed={} defined_step={}",
                                p.induction_skip,
                                p.defined_step && p.undef
                            );
                        } else {
                            println!("s INDUCTIVE {k} prefix={prefix}");
                        }
                        return Ok(true);
                    }
                    Verdict::Open => {
                        println!("UNKNOWN timeout");
                        return Ok(false);
                    }
                    Verdict::Model(_) => {}
                }
            }
            induction_constraints.push(-bad);
        }
    }
    if p.base_only {
        if max <= p.induction_skip {
            return Err("no base steps checked".into());
        }
        println!(
            "s BASE_CHECKED {} skipped={}",
            prefix + max,
            p.induction_skip
        );
        return Ok(true);
    }
    println!("UNKNOWN induction depth {max}");
    Ok(false)
}

// A correspondence need not pair register names. An implementation can store
// a transformed value and expose the original state as a combinational net.
// Propose a relation from matched signals, then prove both initiation and
// closure, quantifying next-cycle inputs independently.
fn state_projection(
    f: &Logic,
    p: &Plan,
    a: &Design,
    b: &Design,
    left: &Signals,
    right: &Signals,
) -> Res<bool> {
    if !p.recode.is_empty() || !p.settings.is_empty() || a.regs.is_empty() {
        return Ok(false);
    }
    let input = sample(f, p, a)?;
    let free = fresh(f, &a.regs);
    let impl_state = fresh(f, &b.regs);
    f.initial_step.set(Some(ZERO));
    let probe = a.frame(f, &input, &free)?;
    let target = b.frame(f, &translate(p, &input), &impl_state)?;
    let mut mapping = std::collections::BTreeMap::new();
    for (reg, word) in &free {
        let candidate = p
            .rules
            .links
            .get(reg)
            .filter(|id| {
                target
                    .signals
                    .get(*id)
                    .is_some_and(|v| v.len() == word.len())
            })
            .cloned()
            .or_else(|| {
                a.outputs
                    .keys()
                    .find(|name| probe.signals.get(*name) == Some(word))
                    .map(|id| p.other_name(id).to_string())
            });
        // Unmatched internal names are not partition cuts. A positional
        // state hypothesis is allowed only if it passes the same obligations.
        let candidate = candidate
            .or_else(|| {
                if b.regs.get(reg) == Some(&word.len()) {
                    return Some(reg.clone());
                }
                let leaf = reg.rsplit('.').next()?;
                let mut matching = b
                    .regs
                    .iter()
                    .filter(|(n, w)| n.rsplit('.').next() == Some(leaf) && **w == word.len());
                let (id, _) = matching.next()?;
                matching.next().is_none().then(|| id.clone())
            })
            .or_else(|| {
                let index = a.regs.keys().position(|name| name == reg)?;
                let (name, &width) = b.regs.iter().nth(index)?;
                (a.regs.len() == b.regs.len() && width == word.len()).then(|| name.clone())
            });
        let Some(id) = candidate else {
            return Ok(false);
        };
        if target.signals[&id].len() != word.len() {
            return Ok(false);
        }
        mapping.insert(reg.clone(), id);
    }
    let deadline = p
        .deadline
        .or_else(|| Some(std::time::Instant::now() + std::time::Duration::from_secs(15)));
    let discharge = |bad: Lit| -> Res<bool> {
        if bad == F {
            return Ok(true);
        }
        if let Some(value) = crate::diagram::constant(f, bad, &BTreeSet::new()) {
            return Ok(!value);
        }
        Ok(matches!(test(f, &[bad], deadline)?, Verdict::Refuted(_)))
    };
    f.initial_step.set(Some(ONE));
    let first = a.frame(f, &input, left)?;
    let start = b.frame(f, &translate(p, &input), right)?;
    for (_, bad) in out(f, p, a, &first, Some(&start))? {
        if !discharge(bad)? {
            return Ok(false);
        }
    }
    f.initial_step.set(Some(ZERO));
    let second = b.frame(f, &translate(p, &sample(f, p, a)?), &start.next)?;
    for (reg, name) in &mapping {
        if !discharge(-f.same(&left[reg], &start.signals[name], p.gold_x))?
            || !discharge(-f.same(&first.next[reg], &second.signals[name], p.gold_x))?
        {
            return Ok(false);
        }
    }
    let binary = |s: &Signals| s.values().flatten().all(|v| v.known());
    if !binary(right) || !binary(&target.next) {
        return Ok(false);
    }
    let permit_x = p.gold_x && (!binary(left) || !binary(&probe.next));
    let mut state = Signals::new();
    for (reg, name) in &mapping {
        let value = &target.signals[name];
        if !value.iter().all(|b| b.known()) {
            return Ok(false);
        }
        let v = if permit_x {
            value
                .iter()
                .zip(f.inputs(value.len()))
                .map(|(&bit, mask)| f.mux(mask, &[bit], &[X])[0])
                .collect()
        } else {
            value.clone()
        };
        state.insert(reg.clone(), v);
    }
    f.initial_step.set(Some(ZERO));
    let active = a.frame(f, &input, &state)?;
    for (_, bad) in out(f, p, a, &active, Some(&target))? {
        if !discharge(bad)? {
            return Ok(false);
        }
    }
    let future = b.frame(f, &translate(p, &sample(f, p, a)?), &target.next)?;
    // Break only identical nodes common to the paired live cones.
    // UNSAT over independent cut values implies UNSAT over the actual cones.
    // SAT over cuts does not imply a real counterexample.
    let mut shared = BTreeSet::new();
    for (name, word) in &active.signals {
        if target.signals.get(name) == Some(word) {
            shared.extend(
                word.iter()
                    .flat_map(|b| [b.one.abs(), b.zero.abs()])
                    .filter(|&v| v > 1),
            );
        }
    }
    for (reg, name) in &mapping {
        if f.balanced(&active.next[reg], &future.signals[name]) {
            continue;
        }
        for (bit, (gold, gate)) in active.next[reg]
            .iter()
            .zip(&future.signals[name])
            .enumerate()
        {
            let difference = -f.same(&[*gold], &[*gate], p.gold_x);
            if difference == F || crate::diagram::constant(f, difference, &shared) == Some(false) {
                continue;
            }
            if !discharge(difference)? {
                println!("c state candidate open {reg} -> {name} bit {bit}");
                return Ok(false);
            }
        }
    }
    println!("s INDUCTIVE projected_state={}", mapping.len());
    Ok(true)
}
