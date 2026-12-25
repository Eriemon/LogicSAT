//! Induction under the EQY reference don't-care relation.
use crate::elab::{Design, Signals};
use crate::equiv::{fresh, sample, test, translate, Plan};
use crate::logic::*;
use crate::rtl::Res;
use crate::sat::{Lit, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

fn report(
    p: &Plan,
    name: &str,
    l: &Word,
    r: &Word,
    m: &[bool],
    pins: &Signals,
    q: &Signals,
    extra: &Signals,
) {
    println!(
        "s PARTITION_COUNTEREXAMPLE {}.{} gold={} gate={} reachable=unchecked",
        p.top,
        name,
        show(l, m),
        show(r, m)
    );
    for (k, v) in pins.iter().chain(q) {
        println!("v cut {k} {}", show(v, m));
    }
    for (k, v) in extra {
        if q.get(k) != Some(v) {
            println!("v gate {k} {}", show(v, m));
        }
    }
    p.negative_result.set(true);
}

// If a side adds private state, keep that state independent. The result is a
// witness at the matched D boundary, never a proof of reachable divergence.
pub fn events(f: &Logic, p: &Plan, a: &Design, b: &Design) -> Res<bool> {
    f.initial_step.set(Some(ZERO));
    let input = fresh(f, &a.inputs);
    let q = fresh(f, &a.regs);
    let mut extra = fresh(f, &b.regs);
    for (k, w) in &q {
        if b.regs.get(k) == Some(&w.len()) {
            extra.insert(k.clone(), w.clone());
        }
    }
    let l = a.reactions(f, &input, &q)?;
    let r = b.reactions(f, &translate(p, &input), &extra)?;
    // A free private Q must not contradict an asserted asynchronous reset.
    // Hold every secondary event inactive for the sampled partition.
    let mut inactive = vec![];
    for process in l.iter().chain(&r) {
        for (k, pin) in process {
            if k.starts_with("event:") && !k.starts_with("event:0:") {
                inactive.push(if k.ends_with(":true") {
                    pin[0].zero
                } else {
                    pin[0].one
                });
            }
        }
    }
    for group in &l {
        for (id, w) in group {
            let Some(name) = id.strip_prefix("next:") else {
                continue;
            };
            if p.rules
                .links
                .get(name)
                .or_else(|| p.rename.get(name))
                .is_none_or(|k| k != name)
                || q.get(name) != extra.get(name)
            {
                continue;
            }
            let mut candidates = r.iter().filter(|other| other.contains_key(id));
            let Some(peer) = candidates.next() else {
                continue;
            };
            if candidates.next().is_some() {
                continue;
            }
            let events = |k: &&String| k.starts_with("event:");
            if group.keys().filter(events).ne(peer.keys().filter(events)) {
                continue;
            }
            let mut guards = inactive.clone();
            for k in group.keys().filter(events) {
                let pin = group[k][0];
                guards.push(f.same(&group[k], &peer[k], false));
                if k.starts_with("event:0:") {
                    guards.push(if k.ends_with(":true") {
                        pin.one
                    } else {
                        pin.zero
                    });
                }
            }
            let v = &peer[id];
            if v == w || v.len() != w.len() {
                continue;
            }
            guards.push(-f.same(w, v, true));
            if let Verdict::Model(m) = test(f, &guards, p.deadline)? {
                report(p, name, w, v, &m, &input, &q, &extra);
                return Ok(false);
            }
        }
    }
    println!("UNKNOWN unmatched event state");
    Ok(false)
}

pub fn prove(
    f: &Logic,
    p: &Plan,
    a: &Design,
    b: &Design,
    start: &Signals,
    other: &Signals,
) -> Res<Option<bool>> {
    let input = sample(f, p, a)?;
    let mut q = fresh(f, &a.regs);
    let gate = fresh(f, &b.regs);
    let mut mapping = BTreeMap::new();
    for (k, w) in &mut q {
        let Some(n) = gate.keys().find(|n| {
            n.trim_start_matches('\\') == k.trim_start_matches('\\') && gate[*n].len() == w.len()
        }) else {
            println!("c unmatched register {k} width={}", w.len());
            continue;
        };
        if start[k]
            .iter()
            .zip(&other[n])
            .any(|(&l, &r)| l != X && l != r)
        {
            continue;
        }
        *w = gate[n].clone();
        mapping.insert(k.clone(), n.clone());
    }
    if mapping.values().collect::<BTreeSet<_>>().len() != mapping.len() {
        return Err("non-injective register correspondence".into());
    }
    if mapping.is_empty() {
        return Ok(None);
    }
    // For monotone ternary operators a concrete extension of any reference
    // Q can only add known bits. Check the stronger step on that extension.
    // Gate values must be binary and the reference cannot observe X itself.
    f.initial_step.set(None);
    let r = b.frame(f, &translate(p, &input), &gate)?;
    // A constant gate D is also a candidate invariant on all *defined*
    // reference values. The arbitrary power-up gate Q can disagree with
    // the constant only where reference Q is still unknown.
    for (name, key) in &mapping {
        for (i, &c) in r.next[key].iter().enumerate() {
            if (c == ZERO || c == ONE) && (start[name][i] == X || start[name][i] == c) {
                let v = gate[key][i];
                q.get_mut(name).unwrap()[i] = if c == ZERO {
                    Bit {
                        one: F,
                        zero: v.zero,
                    }
                } else {
                    Bit {
                        one: v.one,
                        zero: F,
                    }
                };
            }
        }
    }
    let l = a.frame(f, &input, &q)?;
    if f.x_sensitive.get()
        || !r.next.values().flatten().all(|b| b.known())
        || !l.domain.is_empty()
        || !r.domain.is_empty()
    {
        println!(
            "c unsupported refinement x_sensitive={}",
            f.x_sensitive.get()
        );
        return Ok(None);
    }
    let mut goals = vec![];
    let mut seen = BTreeSet::new();
    let mut writes: BTreeMap<Lit, Vec<(usize, Lit, Lit)>> = BTreeMap::new();
    let mut audit = String::from(
        "endpoint\tgold\tgate\twidth\tidentical\tgold_x\tsimplified\tduplicate\tqueries\n",
    );
    for (endpoint, id, peer, x, y) in a
        .outputs
        .keys()
        .map(|n| {
            (
                "output",
                n,
                p.other_name(n),
                &l.signals[n],
                &r.signals[p.other_name(n)],
            )
        })
        .chain(
            mapping
                .iter()
                .map(|(n, k)| ("next", n, k.as_str(), &l.next[n], &r.next[k])),
        )
    {
        let expected = if endpoint == "output" {
            a.outputs[id]
        } else {
            a.regs[id]
        };
        if expected == 0 || x.len() != expected || y.len() != expected {
            return Err(format!("incomplete {endpoint} mapping for {id}"));
        }
        let (mut identical, mut masked, mut simplified, mut duplicate) =
            (0usize, 0usize, 0usize, 0usize);
        let begin = goals.len();
        for (i, (u, v)) in x.iter().zip(y).enumerate() {
            let bad = -f.same(&[*u], &[*v], true);
            if bad == F {
                if u == v {
                    identical += 1;
                } else if *u == X {
                    masked += 1;
                } else {
                    simplified += 1;
                }
            } else if !seen.insert(bad) {
                duplicate += 1;
            } else {
                if p.gate_cells && u.known() && v.known() {
                    if let Some(old) = q.get(id).and_then(|w| w.get(i)).filter(|b| b.known()) {
                        if let (Some((left, x)), Some((right, y))) = (
                            f.conditional_update(u.one, old.one),
                            f.conditional_update(v.one, old.one),
                        ) {
                            writes
                                .entry(f.xor(x, y))
                                .or_default()
                                .push((goals.len(), left, right));
                        }
                    }
                }
                goals.push((id, i, bad));
            }
        }
        let queries = goals.len() - begin;
        if identical + masked + simplified + duplicate + queries != expected {
            return Err("incomplete proof accounting".into());
        }
        audit.push_str(&format!("{endpoint}\t{id}\t{peer}\t{expected}\t{identical}\t{masked}\t{simplified}\t{duplicate}\t{queries}\n"));
    }
    println!(
        "c relation matched={}/{} gate={} bit_goals={}",
        mapping.len(),
        q.len(),
        gate.len(),
        goals.len()
    );
    let mut cut = BTreeSet::new();
    for (id, x) in &l.signals {
        if r.signals.get(id) == Some(x) {
            cut.extend(
                x.iter()
                    .flat_map(|b| [b.one.abs(), b.zero.abs()])
                    .filter(|&i| i > 1),
            );
        }
    }
    let deadline = p
        .deadline
        .unwrap_or_else(|| Instant::now() + Duration::from_secs(365));
    let mut first_open = None;
    let raw: Vec<_> = goals.iter().map(|o| o.2).collect();
    let mut frontier = BTreeSet::new();
    let mut obligations: Vec<_> = raw.iter().map(|&v| [v, F]).collect();
    let reduced = if p.gate_cells {
        // Equal enables per destination and equal data whenever ANY of
        // those enables fires imply equality of every individual D bit.
        let mut shared = 0;
        for (diff, group) in writes {
            if group.len() < 2 {
                continue;
            }
            shared += group.len();
            let active = f.any(group.iter().map(|&(_, en, _)| en));
            let data_bad = f.and(active, diff);
            for (j, left, right) in group {
                obligations[j] = [f.xor(left, right), data_bad];
            }
        }
        let mut roots = raw.clone();
        roots.extend(obligations.iter().flatten().copied());
        let _measure = crate::profile::group("simplification");
        roots.sort_unstable();
        roots.dedup();
        let table = crate::sweep::reduce(f, &roots, deadline)?;
        let at = |l: Lit| table[l.unsigned_abs() as usize] * l.signum();
        for goal in obligations.iter_mut().flatten() {
            *goal = at(*goal);
        }
        println!("c shared write targets={shared}");
        let mut right = BTreeSet::new();
        let mut stack: Vec<_> = r
            .next
            .values()
            .chain(b.outputs.keys().map(|k| &r.signals[k]))
            .flatten()
            .map(|x| at(x.one).abs())
            .collect();
        while let Some(v) = stack.pop() {
            if v <= 1 || !right.insert(v) {
                continue;
            }
            if let Op::And(a, b) | Op::Parity(a, b) = f.node(v) {
                stack.extend([a.abs(), b.abs()]);
            }
        }
        for (name, w) in &l.signals {
            if w.len() < 4 || q.contains_key(name) || !w.iter().all(|b| b.known()) {
                continue;
            }
            let nodes: Vec<_> = w
                .iter()
                .map(|b| at(b.one).abs())
                .filter(|&v| v > 1 && right.contains(&v) && !matches!(f.node(v), Op::Input))
                .collect();
            if !nodes.is_empty() {
                println!("c candidate cut {name} bits={}", nodes.len());
            }
            frontier.extend(nodes);
        }
        raw.iter().map(|&x| at(x)).collect()
    } else {
        raw
    };
    let mut closed = vec![false; goals.len()];
    if !frontier.is_empty() {
        let _measure = crate::profile::group("cuts");
        let jobs = p.rules.workers.clamp(1, 8);
        let mut ids = BTreeMap::new();
        let mut distinct = vec![];
        for &bad in obligations.iter().flatten().filter(|&&v| v != F) {
            ids.entry(bad).or_insert_with(|| {
                distinct.push(bad);
                distinct.len() - 1
            });
        }
        println!("c distinct cut queries={}", distinct.len());
        let mut done = vec![false; distinct.len()];
        for (group, scores) in distinct.chunks(64).zip(done.chunks_mut(64)) {
            if Instant::now() >= deadline {
                break;
            }
            let batch: Vec<_> = group
                .iter()
                .map(|&v| f.cut_formula(&[v], &[], &frontier))
                .collect();
            let results = crate::sat::refute_batch(&batch, jobs, deadline, Duration::from_secs(8))?;
            scores.copy_from_slice(&results);
        }
        // These are sufficient conditions only. On SAT or timeout fall
        // back to the original bit goal, never a witness from a free cut.
        for (j, pair) in obligations.iter().enumerate() {
            closed[j] = pair.iter().all(|v| *v == F || done[ids[v]]);
        }
        println!("c proved cuts={}", closed.iter().filter(|b| **b).count());
    }
    for (j, &(id, i, original)) in goals.iter().enumerate() {
        let bad = reduced[j];
        if bad == F || closed[j] {
            continue;
        }
        if !cut.is_empty() {
            let (n, db) = f.cut_formula(&[bad], &[], &cut);
            if matches!(
                crate::sat::checked(
                    n,
                    &db,
                    Some(deadline.min(Instant::now() + Duration::from_millis(15)))
                )?,
                Verdict::Refuted(_)
            ) {
                continue;
            }
        }
        match test(
            f,
            &[bad],
            Some(deadline.min(Instant::now() + Duration::from_millis(1500))),
        )? {
            Verdict::Refuted(_) => continue,
            Verdict::Model(m) => {
                println!("c relation open {id}[{i}] index={j} model");
                if bad == original {
                    first_open = Some(m);
                } else if let Verdict::Model(full) = test(f, &[original], Some(deadline))? {
                    first_open = Some(full);
                }
            }
            Verdict::Open => {
                println!("c relation timeout {id}[{i}] index={j}");
            }
        }
        if let Some(m) = first_open {
            // A failed step over free Q alone is not a reachable mismatch.
            // Check the actual initialized transition before spending the
            // remaining budget on alternate state correspondences.
            if a.outputs.contains_key(id) && p.eqy_depth.is_some() && p.defined.is_empty() {
                let mut left = start.clone();
                let mut right = other.clone();
                let mut frames = vec![];
                for t in 1..=2 {
                    f.initial_step.set(Some(if t == 1 { ONE } else { ZERO }));
                    let pins = sample(f, p, a)?;
                    let x = a.frame(f, &pins, &left)?;
                    let y = b.frame(f, &translate(p, &pins), &right)?;
                    let xv = x.signals[id].clone();
                    let yv = y.signals[p.other_name(id)].clone();
                    let violation = -f.same(&xv, &yv, true);
                    frames.push((pins, xv, yv));
                    if violation != F {
                        if let Verdict::Model(witness) = test(f, &[violation], p.deadline)? {
                            p.negative_result.set(true);
                            println!("s COUNTEREXAMPLE output={id} frame={t}");
                            for (step, (pins, x, y)) in frames.iter().enumerate() {
                                for (key, bits) in pins {
                                    println!("v {} {key} {}", step + 1, show(bits, &witness));
                                }
                                println!(
                                    "v {} {id} gold={} gate={}",
                                    step + 1,
                                    show(x, &witness),
                                    show(y, &witness)
                                );
                            }
                            return Ok(Some(false));
                        }
                    }
                    left = x.next;
                    right = y.next;
                }
            }
            // Look for a failing matched combinational boundary in this cone.
            for (name, x) in &l.signals {
                if q.contains_key(name)
                    || a.outputs.contains_key(name)
                    || !p.rules.links.contains_key(name)
                {
                    continue;
                }
                let Some(y) = r.signals.get(name) else {
                    continue;
                };
                if x.len() != y.len() || x == y {
                    continue;
                }
                let differs = x.iter().zip(y).any(|(u, v)| {
                    (crate::sat::holds(&m, u.one) && crate::sat::holds(&m, v.zero))
                        || (crate::sat::holds(&m, u.zero) && crate::sat::holds(&m, v.one))
                });
                if differs
                    && p.rules.links[name] == *name
                    && l.next.get(id).is_some_and(|d| f.cone_intersects(d, x))
                {
                    report(p, name, x, y, &m, &input, &q, &gate);
                    return Ok(Some(false));
                }
            }
        }
        return Ok(None);
    }
    if let Some(dir) = &p.rules.directory {
        std::fs::write(dir.join("refinement.tsv"), audit).map_err(|e| e.to_string())?;
    }
    println!(
        "s INDUCTIVE refined_state={} outputs={}",
        mapping.len(),
        a.outputs.len()
    );
    Ok(Some(true))
}
