//! Reachable witnesses for bounded RTL queries. A frame observes outputs
//! before its active edge. Frame zero, if present, is the reset transaction.
use crate::elab::{Design, Signals};
use crate::equiv::Plan;
use crate::logic::{show, Logic, Op, Word, F, T};
use crate::rtl::Res;
use crate::sat::{holds, Answer, Lit, Projection};
use std::collections::BTreeMap;

pub(crate) struct Observation {
    pub input: Signals,
    pub display: Vec<(String, Word, Option<Word>)>,
    pub failures: Vec<(String, Lit)>,
}

fn first(frames: &[Observation], model: &[bool]) -> Res<usize> {
    frames
        .iter()
        .position(|row| row.failures.iter().any(|&(_, l)| holds(model, l)))
        .ok_or_else(|| "replayed model has no failing observation".into())
}

/// For short failures, exclude later output cones. All time-dependent guards
/// remain permanent, even when their frame lies beyond the current window.
/// Give each window a checked incremental session and double it on demand.
pub(crate) fn shortest(
    f: &Logic,
    p: &Plan,
    frames: &[Observation],
    goals: &[Lit],
    prefix: &[Lit],
) -> Res<Answer> {
    let guards = &goals[..goals.len() - 1];
    let mut lower = p.skip;
    let mut end = (lower + 8).min(prefix.len());
    loop {
        let projection =
            Projection::circuit(&f.operations(), guards, &prefix[lower..end], &[], false);
        let mut session = projection.session();
        let mut high = end;
        let mut witness = None;
        while lower < high {
            let probe = if witness.is_some() {
                lower + (high - lower) / 2
            } else if lower < p.skip + 8 {
                lower
            } else {
                end - 1
            };
            match session.ask_before(&[prefix[probe]], p.deadline)? {
                Answer::Unsat => lower = probe + 1,
                Answer::Open => return Ok(Answer::Open),
                Answer::Sat(local) => {
                    let mut m = session.expand(&local);
                    f.replay(&mut m, goals)?;
                    high = first(frames, &m)?;
                    if high < lower || high > probe {
                        return Err("inconsistent prefix witness".into());
                    }
                    witness = Some(m);
                }
            }
        }
        if let Some(m) = witness {
            return Ok(Answer::Sat(m));
        }
        if end == prefix.len() {
            return Ok(Answer::Unsat);
        }
        end = (end * 2).min(prefix.len());
    }
}

/// Preserve the selected first difference and the entire environment. On
/// binary inputs replay each proposed deletion without opening unrelated
/// decisions. Four-state zero is a predicate, so use checked assumptions.
pub(crate) fn minimize(
    f: &Logic,
    p: &Plan,
    frames: &[Observation],
    goals: &[Lit],
    prefix: &[Lit],
    model: &mut Vec<bool>,
) -> Res<usize> {
    let hi = first(frames, model)?;
    let inputs = frames[..=hi]
        .iter()
        .flat_map(|r| r.input.values().flatten());
    if p.max_unknown || inputs.clone().all(|b| holds(model, b.zero)) {
        return Ok(hi + 1);
    }
    let mut fixed = goals.to_vec();
    *fixed.last_mut().unwrap() = prefix[hi];
    if inputs.clone().all(|b| b.known()) {
        let ops = f.operations();
        let mut active = inputs
            .filter(|b| holds(model, b.one))
            .map(|b| b.one.unsigned_abs() as usize)
            .filter(|&id| id > 1 && matches!(ops[id], Op::Input))
            .collect::<Vec<_>>();
        let cone = f.replay_cone(fixed.iter().copied());
        let expired = || {
            p.deadline
                .is_some_and(|limit| std::time::Instant::now() >= limit)
        };
        while !active.is_empty() && !expired() {
            let old = active.len();
            active.retain(|&id| {
                if expired() {
                    return true;
                }
                model[id] = !model[id];
                if Logic::replay_ops(cone.iter().copied(), model, &fixed).is_ok() {
                    false
                } else {
                    model[id] = !model[id];
                    true
                }
            });
            if active.len() == old {
                break;
            }
        }
    } else {
        let pins = inputs
            .map(|b| b.zero)
            .filter(|&l| l != T && l != F)
            .collect::<Vec<_>>();
        let mut session = Projection::circuit(&f.operations(), &fixed, &pins, &[], false).session();
        let (mut keep, rest): (Vec<_>, Vec<_>) = pins.into_iter().partition(|&l| holds(model, l));
        for l in rest.into_iter().rev() {
            keep.push(l);
            if holds(model, l) {
                continue;
            }
            match session.ask_before(&keep, p.deadline)? {
                Answer::Open => break,
                Answer::Unsat => {
                    keep.pop();
                }
                Answer::Sat(m) => {
                    session.expand_into(&m, model);
                    f.replay(model, &fixed)?;
                    if !keep.iter().all(|&x| holds(model, x)) {
                        return Err("replayed input mismatch".into());
                    }
                }
            }
        }
    }
    f.replay(model, goals)?;
    if first(frames, model)? != hi {
        return Err("input minimization moved the first difference".into());
    }
    Ok(hi + 1)
}

type Waves = BTreeMap<String, Vec<String>>;

/// Keep sampled data and the reconstructed edge on separate channels.
/// An implicit event never constrains the input when used as RTL data.
pub(crate) fn display(
    p: &Plan,
    design: &Design,
    frames: &[Observation],
    model: &[bool],
    proof: bool,
) -> Res<Waves> {
    let mut waves = Waves::new();
    let dump = !p.vcd.is_empty() || !p.json.is_empty();
    let reset = p.reset.as_ref().filter(|_| proof);
    let clock = design.edge.as_ref().filter(|(name, _)| {
        proof
            && design.inputs.contains_key(name)
            && !design.separate_events
            && !reset.is_some_and(|(pin, _)| pin == name)
    });
    let mut sample = String::new();
    if proof {
        let at = first(frames, model)?;
        let names = frames[at]
            .failures
            .iter()
            .filter(|(_, l)| holds(model, *l))
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>();
        println!("c first_diff frame={} signals={}", at + 1, names.join(","));
    }
    if let Some((name, rising)) = clock {
        let edge = if *rising { "posedge" } else { "negedge" };
        sample = format!("{name}$sample");
        while frames[0].display.iter().any(|(key, _, _)| key == &sample) {
            sample.push('$');
        }
        println!("c clock {name} {edge} outputs=before_edge sampled_input={sample}");
    }
    if let Some((name, active)) = reset {
        println!("c reset frame=0 signal={name} active={}", *active as u8);
        println!("v 0 {name} {}", *active as u8);
    }
    let from = usize::from(reset.is_none());
    for t in from..=frames.len() {
        if let Some((name, rising)) = clock {
            let (off, on) = (!*rising as u8, *rising as u8);
            println!("v {t} {name} {off}->{on}");
            if dump {
                waves
                    .entry(name.clone())
                    .or_default()
                    .extend([off.to_string(), on.to_string()]);
            }
        }
        if t == 0 {
            continue;
        }
        let row = &frames[t - 1];
        let mut record = |name: String, value: String| {
            if !dump {
                return;
            }
            let wave = waves.entry(name.clone()).or_default();
            let samples = if clock.is_some() { 2 } else { 1 };
            if t == 1 {
                if let Some((pin, active)) = reset {
                    let init = if *pin == name {
                        (*active as u8).to_string()
                    } else {
                        "x".repeat(value.len())
                    };
                    wave.extend(std::iter::repeat_n(init, samples));
                }
            }
            wave.extend(std::iter::repeat_n(value, samples));
        };
        for (name, left, right) in &row.display {
            let value = show(left, model);
            if let Some(word) = right {
                let gate = show(word, model);
                println!("v {t} {name} gold={value} gate={gate}");
                record(format!("gold.{name}"), value);
                record(format!("gate.{name}"), gate);
            } else if clock.is_some_and(|(pin, _)| pin == name) {
                println!("v {t} {sample} {value}");
                record(sample.clone(), value);
            } else {
                println!("v {t} {name} {value}");
                record(name.clone(), value);
            }
        }
        if let Some((name, _)) = reset {
            if !row.display.iter().any(|(key, _, _)| key == name) {
                let value = show(&row.input[name], model);
                println!("v {t} {name} {value}");
                record(name.clone(), value);
            }
        }
    }
    Ok(waves)
}
