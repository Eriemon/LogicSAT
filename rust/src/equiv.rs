//! Build a query over complete RTL frames. Clocked designs use one sampled
//! edge per transition. Transitions replace the state only after observation.
use crate::counterexample::{self, Observation};
use crate::elab::{literal, Design, Frame, Signals, Widths};
use crate::logic::*;
use crate::rtl::Res;
use crate::sat::{self, Lit, Verdict};
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

#[derive(Default, Clone)]
pub struct Plan {
    pub yosys: bool,
    pub simulator: Option<crate::sim::Job>,
    pub pdk: Option<[std::path::PathBuf; 2]>,
    // A checked counterexample, or UNSAT for a plain model request.
    // An inconclusive search must never satisfy -falsify.
    pub negative_result: std::cell::Cell<bool>,
    pub synth: [bool; 2],
    pub preserve: [Vec<String>; 2],
    pub rules: crate::rules::Rules,
    pub ip_boundary: Option<String>,
    pub interface_pins: usize,
    pub mode: String,
    pub top: String,
    pub other: String,
    pub left: Vec<String>,
    pub right: Vec<String>,
    pub rename: BTreeMap<String, String>,
    pub steps: Option<usize>,
    pub reset: Option<(String, bool)>,
    pub gold_x: bool,
    pub undef: bool,
    pub induct: bool,
    pub assertions: bool,
    pub assumes: bool,
    pub verify: bool,
    pub falsify: bool,
    pub tolerate_timeout: bool,
    pub max_unknown: bool,
    pub formal_defined: bool,
    pub sample_properties: bool,
    pub evert: bool,
    pub transforms: Vec<crate::script::Transform>,
    pub stats: [bool; 2],
    pub sync: [bool; 2],
    pub miter: Option<crate::hierarchy::Miter>,
    pub inline: Option<String>,
    pub internal_cells: bool,
    pub gate_cells: bool,
    pub xilinx: bool,
    pub hide_outputs: Vec<String>,
    pub warmup: Option<(String, crate::sim::Job)>,
    pub implicit_clock: bool,
    pub formal_init: bool,
    pub expected_init: Option<usize>,
    pub fminit: crate::formal::Initial,
    pub sample_edges: [bool; 2],
    // None means no formal mapping. Otherwise record whether edge
    // sampling preceded memory_map on that side.
    pub formal_memory: [Option<bool>; 2],
    pub clock_conversion: Option<Vec<crate::clocking::Step>>,
    pub ignore_zero: bool,
    pub abstract_cells: bool,
    pub base_only: bool,
    pub step_only: bool,
    pub defined_step: bool,
    pub induction_skip: usize,
    pub max_steps: Option<usize>,
    pub start_steps: usize,
    pub step_size: usize,
    pub dump: String,
    pub deadline: Option<Instant>,
    pub init: Vec<(String, String)>,
    pub zero: bool,
    pub init_free: bool,
    pub init_unknown: bool,
    pub settings: BTreeMap<(usize, String), String>,
    pub order: Vec<(usize, String)>,
    pub props: Vec<(String, String, bool)>,
    pub show: BTreeSet<String>,
    pub limit: usize,
    pub partition: bool,
    pub groups: BTreeMap<String, String>,
    pub recode: BTreeMap<String, BTreeMap<String, String>>,
    pub eqy_depth: Option<usize>,
    pub def_inputs: bool,
    pub defined: Vec<(usize, String, String)>,
    pub skip: usize,
    pub vcd: String,
    pub json: String,
}

pub fn parse_word(f: &Logic, value: &str, width: usize) -> Res<Word> {
    let mut b = literal(value, width, f)?;
    if b.iter().skip(width).any(|&bit| bit != ZERO) {
        return Err(format!("{value} exceeds {width} bits"));
    }
    b.truncate(width);
    Ok(b)
}

impl Plan {
    pub fn parse(args: &[String]) -> Res<Self> {
        Self::parse_with_source(args, None)
    }

    pub fn parse_with_source(args: &[String], inline: Option<String>) -> Res<Self> {
        let mut plan = Plan {
            inline,
            mode: args[0].clone(),
            top: args.get(1).ok_or("missing top")?.clone(),
            limit: 1,
            step_size: 1,
            ..Plan::default()
        };
        let mut it = args[2..].iter();
        let mut second = false;
        while let Some(t) = it.next() {
            let mut arg = || {
                it.next()
                    .cloned()
                    .ok_or_else(|| format!("missing argument for {t}"))
            };
            match t.as_str() {
                "--" if !second => second = true,
                "-top-gate" => plan.other = arg()?,
                "-ip-boundary" => plan.ip_boundary = Some(arg()?),
                "-set" | "-set-at" | "-unset-at" => {
                    let time = if t == "-set" { 0 } else { positive(&arg()?)? };
                    let name = arg()?;
                    let value = if t == "-unset-at" {
                        String::new()
                    } else {
                        arg()?
                    };
                    plan.order.push((time, name.clone()));
                    plan.settings.insert((time, name), value);
                }
                "-set-init-zero" => plan.zero = true,
                "-set-init-def" => plan.init_free = true,
                "-set-init-undef" => {
                    plan.init_unknown = true;
                    plan.undef = true;
                }
                "-set-init" => {
                    let id = arg()?;
                    plan.init.push((id, arg()?));
                }
                "-reset" => {
                    let pin = arg()?;
                    let v = match arg()?.as_str() {
                        "1" => true,
                        "0" => false,
                        _ => return Err("reset polarity".into()),
                    };
                    plan.reset = Some((pin, v));
                }
                "-seq" => {
                    let n = arg()?.parse::<usize>().map_err(|_| "bad sequence length")?;
                    plan.steps = (n != 0).then_some(n);
                }
                "-show" => {
                    plan.show.insert(arg()?.to_owned());
                }
                "-show-inputs" | "-show-outputs" | "-show-ports" | "-show-regs"
                | "-show-public" | "-show-all" => {
                    plan.show.insert(t.clone());
                }
                "-prove" | "-prove-x" => {
                    plan.undef |= t == "-prove-x";
                    plan.props.push((arg()?, arg()?, t == "-prove-x"));
                }
                "-prove-asserts" => plan.assertions = true,
                "-set-assumes" => plan.assumes = true,
                "-enable_undef" => plan.undef = true,
                "-set-def-inputs" => {
                    plan.def_inputs = true;
                    plan.undef = true;
                }
                "-set-def" | "-set-any-undef" | "-set-all-undef" | "-set-def-at"
                | "-set-any-undef-at" | "-set-all-undef-at" => {
                    plan.undef = true;
                    let at = if t.ends_with("-at") {
                        positive(&arg()?)?
                    } else {
                        0
                    };
                    plan.defined
                        .push((at, t.trim_end_matches("-at").to_string(), arg()?));
                }
                "-prove-skip" => plan.skip = arg()?.parse().map_err(|_| "invalid proof skip")?,
                "-dump_vcd" => plan.vcd = arg()?,
                "-dump_json" => plan.json = arg()?,
                "-gold-x" => {
                    plan.undef = true;
                    plan.gold_x = true;
                }
                "-tempinduct"
                | "-tempinduct-def"
                | "-tempinduct-baseonly"
                | "-tempinduct-inductonly" => {
                    plan.induct = true;
                    plan.defined_step |= t == "-tempinduct-def";
                    plan.base_only |= t == "-tempinduct-baseonly";
                    plan.step_only |= t == "-tempinduct-inductonly";
                }
                "-initsteps" => {
                    plan.start_steps = arg()?.parse().map_err(|_| "invalid initsteps")?
                }
                "-maxsteps" => plan.max_steps = Some(positive(&arg()?)?),
                "-stepsize" => {
                    plan.step_size = arg()?.parse::<usize>().map_err(|_| "bad step size")?.max(1)
                }
                "-tempinduct-skip" => {
                    plan.induction_skip = arg()?.parse().map_err(|_| "invalid induction skip")?
                }
                "-max_undef" => {
                    plan.max_unknown = true;
                    plan.undef = true;
                }
                "-set-def-formal" => {
                    plan.formal_defined = true;
                    plan.undef = true;
                }
                "-ignore-div-by-zero" | "-ignore_div_by_zero" => plan.ignore_zero = true,
                "-ignore-unknown-cells" | "-ignore_unknown_cells" => plan.abstract_cells = true,
                "-select-solver" => {
                    let name = arg()?;
                    if name != "logicsat" {
                        return Err(format!("unavailable solver {name}, installed: logicsat"));
                    }
                }
                "-verify" | "-verify-no-timeout" | "-falsify" | "-falsify-no-timeout" => {
                    plan.verify |= t.starts_with("-verify");
                    plan.falsify |= t.starts_with("-falsify");
                    plan.tolerate_timeout = t.ends_with("-no-timeout");
                }
                "-timeout" => {
                    let seconds = arg()?.parse::<u64>().map_err(|_| "timeout seconds")?;
                    if seconds > 0 {
                        plan.deadline = Some(
                            Instant::now()
                                .checked_add(Duration::from_secs(seconds))
                                .ok_or("timeout overflow")?,
                        );
                    }
                }
                "-all" => plan.limit = usize::MAX,
                // This upstream revision counts reruns after the first model.
                "-max" => {
                    plan.limit = arg()?
                        .parse::<usize>()
                        .map_err(|_| "invalid rerun count")?
                        .saturating_add(1)
                }
                "-dump_cnf" => plan.dump = arg()?,
                "-partition" => plan.partition = true,
                x if !x.starts_with('-') || x.starts_with("-I=") || x.starts_with("-D") => {
                    if second {
                        plan.right.push(t.clone());
                    } else {
                        plan.left.push(t.clone());
                    }
                }
                _ => return Err(format!("unsupported option {t}")),
            }
        }
        if [plan.zero, plan.init_free, plan.init_unknown]
            .iter()
            .filter(|&&x| x)
            .count()
            > 1
        {
            return Err("conflicting initialization options".into());
        }
        if plan.init_free && !plan.right.is_empty() {
            return Err("use explicit initial correspondence for paired designs".into());
        }
        if plan.other.is_empty() {
            plan.other = plan.top.clone();
        }
        if plan.mode == "induct" {
            plan.induct = true;
        }
        if plan.verify && plan.falsify {
            return Err("contradictory outcome checks".into());
        }
        if plan.base_only && plan.step_only || plan.base_only && plan.max_steps.is_none() {
            return Err("base-only induction needs a finite maximum and no step-only mode".into());
        }
        if plan.induct && (plan.limit > 1 || plan.max_unknown || plan.skip > 0) {
            return Err("model enumeration or prove-skip with induction".into());
        }
        if !plan.induct
            && (plan.max_steps.is_some()
                || plan.start_steps > 0
                || plan.step_size != 1
                || plan.induction_skip > 0)
        {
            return Err("induction controls without induction".into());
        }
        if (plan.left.is_empty() && plan.inline.is_none()) || second != (!plan.right.is_empty()) {
            return Err("missing RTL input".into());
        }
        if !matches!(
            plan.mode.as_str(),
            "sat" | "equiv" | "prove" | "induct" | "read" | "cnf" | "check"
        ) {
            return Err("unsupported command".into());
        }
        if matches!(plan.mode.as_str(), "equiv" | "prove" | "induct") && !second {
            return Err("missing comparison design".into());
        }
        if !second && (!plan.other.eq(&plan.top) || plan.gold_x || plan.partition) {
            return Err("comparison option requires two designs".into());
        }
        if second && (!plan.props.is_empty() || plan.assertions) {
            return Err("use sat for single-design properties".into());
        }
        Ok(plan)
    }

    pub fn other_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.rename.get(name).map(String::as_str).unwrap_or(name)
    }
}

fn positive(s: &str) -> Res<usize> {
    s.parse()
        .ok()
        .filter(|n| *n != 0)
        .ok_or("expected positive integer".into())
}

pub fn fresh(f: &Logic, widths: &Widths) -> Signals {
    widths
        .iter()
        .map(|(key, &w)| (key.clone(), f.inputs(w)))
        .collect()
}

pub fn translate(plan: &Plan, signals: &Signals) -> Signals {
    signals
        .iter()
        .map(|(key, bits)| (plan.other_name(key).to_owned(), bits.clone()))
        .collect()
}

fn compatible(plan: &Plan, a: &Widths, b: &Widths) -> bool {
    if plan.rename.is_empty() {
        return a == b;
    }
    let keys: BTreeMap<_, _> = a
        .iter()
        .map(|(n, w)| (plan.other_name(n).to_string(), *w))
        .collect();
    keys.len() == a.len() && &keys == b
}

fn init(f: &Logic, plan: &Plan, d: &Design) -> Res<Signals> {
    let mut state = d.initial.clone();
    for (name, &w) in &d.regs {
        if !state.contains_key(name) {
            if plan.init_free {
                state.insert(name.clone(), f.inputs(w));
                continue;
            }
            if plan.init_unknown {
                state.insert(name.clone(), vec![X; w]);
                continue;
            }
            if plan.eqy_depth.is_some() && !plan.zero {
                let value = if d.is_gate { f.inputs(w) } else { vec![X; w] };
                state.insert(name.clone(), value);
                continue;
            }
            let default = if plan.zero {
                ZERO
            } else {
                Bit { one: 0, zero: 0 }
            };
            state.insert(name.clone(), vec![default; w]);
        }
    }
    for (names, text) in &plan.init {
        let fields: Vec<_> = signal_parts(&state, names)
            .into_iter()
            .rev()
            .map(|v| coordinates(&state, d.offsets(), v))
            .collect::<Res<_>>()?;
        let width = fields.iter().map(|(_, l, h)| h - l).sum();
        let parser = Logic::new(true);
        let bits = rhs_constant(&parser, text, width, plan.yosys)?;
        let mut index = 0;
        for (name, l, h) in fields {
            if !d.regs.contains_key(name) {
                return Err(format!("unknown register {name}"));
            }
            state.get_mut(name).unwrap()[l..h].copy_from_slice(&bits[index..index + h - l]);
            index += h - l;
        }
    }
    for (name, w) in &state {
        if w.iter().any(|b| b.one == 0 || b.zero == 0) {
            return Err(format!(
                "uninitialized register {name}: specify an initial value or reset"
            ));
        }
    }
    Ok(state)
}

// Resolve a declared escaped name before treating its commas as
// concatenation separators. A following bit or part select belongs to it.
fn exact_signal(signals: &Signals, id: &str) -> bool {
    signals.contains_key(id) || id.strip_suffix(']')
        .and_then(|text| text.rsplit_once('['))
        .is_some_and(|(base, _)| signals.contains_key(base))
}

fn signal_parts<'a>(signals: &Signals, mut text: &'a str) -> Vec<&'a str> {
    let mut parts = Vec::new();
    while let Some(first) = text.find(',') {
        let mut end = first;
        if text.starts_with('\\') {
            if exact_signal(signals, text) {
                break;
            }
            for (i, _) in text.rmatch_indices(',') {
                if i == first || exact_signal(signals, &text[..i]) {
                    end = i;
                    break;
                }
            }
        }
        parts.push(&text[..end]);
        text = &text[end + 1..];
    }
    parts.push(text);
    parts
}

fn coordinates<'a>(
    signals: &Signals,
    offsets: &BTreeMap<String, (isize, isize)>,
    id: &'a str,
) -> Res<(&'a str, usize, usize)> {
    // An escaped RTL identifier can itself contain punctuation. Resolve
    // the declared spelling before trying the command-line shorthand.
    let id = if let Some(short) = id.strip_prefix('\\') {
        if exact_signal(signals, id) { id } else { short }
    } else {
        id
    };
    let (key, lo, hi) = if let Some(v) = signals.get(id) {
        (id, 0, v.len())
    } else {
        let (base, range) = id
            .strip_suffix(']')
            .and_then(|t| t.rsplit_once('['))
            .ok_or_else(|| format!("unknown signal {id}"))?;
        let w = signals
            .get(base)
            .ok_or_else(|| format!("unknown signal {base}"))?;
        let &(msb, lsb) = offsets.get(base).unwrap_or(&(w.len() as isize - 1, 0));
        let index = |s: &str| -> Res<usize> {
            let n = s.parse::<isize>().map_err(|_| "signal bit index")?;
            if !(msb.min(lsb)..=msb.max(lsb)).contains(&n) {
                return Err("bit index out of bounds".into());
            }
            Ok(n.abs_diff(lsb))
        };
        let (high, low) = range.split_once(':').unwrap_or((range, range));
        (base, index(low)?, index(high)? + 1)
    };
    if hi <= lo {
        Ok((key, hi - 1, lo + 1))
    } else {
        Ok((key, lo, hi))
    }
}

fn selection<'a>(frame: &'a Frame, id: &'a str) -> Res<(&'a str, usize, &'a [Bit])> {
    let (key, lo, hi) = coordinates(&frame.signals, &frame.offsets, id)?;
    let bits = &frame.signals[key][lo..hi];
    if bits.iter().any(|b| b.one == 0 || b.zero == 0) {
        return Err(format!("not fully driven: {id}"));
    }
    Ok((key, lo, bits))
}

// A SigSpec lists high chunks first. Constraint precedence and removal
// remain per underlying bit, even across overlapping concatenations.
fn chunks<'a>(frame: &'a Frame, id: &'a str) -> Res<Vec<(&'a str, usize, &'a [Bit])>> {
    if !id.contains(',') {
        return Ok(vec![selection(frame, id)?]);
    }
    signal_parts(&frame.signals, id).into_iter()
        .rev()
        .map(|part| selection(frame, part))
        .collect()
}

fn rhs_constant(f: &Logic, text: &str, width: usize, truncate: bool) -> Res<Word> {
    if text == "~0" {
        return Ok(vec![ONE; width]);
    }
    if let Some(raw) = text.strip_prefix('-') {
        let magnitude = raw
            .parse::<u128>()
            .map_err(|_| "invalid negative constant")?;
        let low = number(magnitude.wrapping_neg(), width.min(128));
        let mut bits = low;
        bits.resize(width, if magnitude == 0 { ZERO } else { ONE });
        return Ok(bits);
    }
    if truncate {
        return Ok(fit(literal(text, width, f)?, width));
    }
    parse_word(f, text, width)
}

pub(crate) fn signal<'a>(frame: &'a Frame, id: &'a str) -> Res<&'a [Bit]> {
    Ok(selection(frame, id)?.2)
}

fn value(f: &Logic, frame: &Frame, raw: &str, width: usize, truncate: bool) -> Res<Word> {
    if raw.contains(',') && !(raw.starts_with('\\') && exact_signal(&frame.signals, raw)) {
        let mut out = vec![];
        for part in signal_parts(&frame.signals, raw).into_iter().rev() {
            if part.starts_with(|c: char| c.is_ascii_digit() || c == '\'') {
                let size = literal(part, 0, f)?.len();
                out.extend(value(f, frame, part, size, truncate)?);
            } else {
                out.extend_from_slice(signal(frame, part)?);
            }
        }
        if out.len() < width {
            return Err("right side too narrow".into());
        }
        out.truncate(width);
        return Ok(out);
    }
    if raw == "~0" || raw.starts_with(|c: char| c.is_ascii_digit() || c == '\'' || c == '-') {
        let bits = rhs_constant(f, raw, width, truncate)?;
        if !f.undef
            && raw
                .to_ascii_lowercase()
                .split_once('\'')
                .is_some_and(|(_, s)| s.contains(['x', 'z']))
        {
            return Err("unknown constant requires -enable_undef".into());
        }
        return Ok(bits);
    }
    let rhs = signal(frame, raw)?;
    if rhs.len() != width {
        return Err("signal widths do not match".into());
    }
    Ok(rhs.to_vec())
}

pub fn constraints(
    f: &Logic,
    p: &Plan,
    a: &Design,
    frame: &Frame,
    t: usize,
    goals: &mut Vec<Lit>,
) -> Res<()> {
    let mut sets = BTreeMap::new();
    for phase in [0, 1, 2] {
        for (at, id) in &p.order {
            let Some(text) = p.settings.get(&(*at, id.clone())) else {
                continue;
            };
            let precedence = if *at == 0 {
                0
            } else if text.is_empty() {
                2
            } else {
                1
            };
            if precedence != phase || (*at != 0 && *at != t) {
                continue;
            }
            let parts = chunks(frame, id)?;
            let rhs = if text.is_empty() {
                None
            } else {
                Some(value(
                    f,
                    frame,
                    text,
                    parts.iter().map(|x| x.2.len()).sum(),
                    p.yosys,
                )?)
            };
            let mut k = 0;
            for (base, offset, actual) in parts {
                if !p.right.is_empty() && !a.inputs.contains_key(base) {
                    return Err("compare only accepts shared input constraints".into());
                }
                for (i, bit) in actual.iter().enumerate() {
                    if let Some(v) = &rhs {
                        sets.insert((base, offset + i), f.same(&[*bit], &[v[k]], false));
                    } else {
                        sets.remove(&(base, offset + i));
                    }
                    k += 1;
                }
            }
        }
    }
    goals.extend(sets.into_values());
    for (time, op, name) in &p.defined {
        if (*time != 0 && *time != t)
            || (*time == 0 && p.defined.iter().any(|(step, _, n)| *step == t && n == name))
        {
            continue;
        }
        if !p.right.is_empty() && !a.inputs.contains_key(name) {
            return Err("only shared input constraints allowed".into());
        }
        let known = chunks(frame, name)?
            .into_iter()
            .flat_map(|part| part.2)
            .map(|b| f.or(b.one, b.zero));
        goals.push(match op.as_str() {
            "-set-def" => f.all(known),
            "-set-any-undef" => -f.all(known),
            _ => -f.any(known),
        });
    }
    goals.extend(&frame.domain);
    if p.def_inputs {
        for id in a.inputs.keys() {
            if !p.defined.iter().any(|(at, _, name)| *at == t && id == name) {
                goals.push(f.all(signal(frame, id)?.iter().map(|b| f.or(b.one, b.zero))));
            }
        }
    }
    if p.assumes {
        goals.extend(&frame.assumes);
        p.fminit.constrain(f, frame, t, goals)?;
    }
    Ok(())
}

pub fn out(
    f: &Logic,
    p: &Plan,
    a: &Design,
    frame: &Frame,
    other: Option<&Frame>,
) -> Res<Vec<(String, Lit)>> {
    let mut failed = vec![];
    if let Some(b) = other {
        for name in a.outputs.keys() {
            failed.push((
                name.clone(),
                -f.same(
                    signal(frame, name)?,
                    signal(b, p.other_name(name))?,
                    p.gold_x,
                ),
            ));
        }
    } else {
        for (name, val, wild) in &p.props {
            let bits: Word = chunks(frame, name)?
                .into_iter()
                .flat_map(|part| part.2)
                .copied()
                .collect();
            failed.push((
                name.clone(),
                -f.same(&bits, &value(f, frame, val, bits.len(), p.yosys)?, *wild),
            ));
        }
        if p.assertions {
            if frame.checks.is_empty() {
                return Err("no assertions".into());
            }
            for (i, &l) in frame.checks.iter().enumerate() {
                failed.push((format!("assert{i}"), -l));
            }
        }
    }
    Ok(failed)
}

pub fn test(f: &Logic, goals: &[Lit], deadline: Option<Instant>) -> Res<Verdict> {
    let (n, db) = f.formula(goals);
    let mut verdict = sat::checked(n, &db, deadline)?;
    if let Verdict::Model(ref mut model) = verdict {
        f.replay(model, goals)?;
    }
    Ok(verdict)
}

pub fn run(p: &Plan, a: &Design, b: Option<&Design>, f: &Logic) -> Res<bool> {
    if p.skip >= p.steps.unwrap_or(1) && p.skip > 0 {
        return Err("all proof frames skipped".into());
    }
    if !p.induct && p.defined.iter().any(|(t, _, _)| *t > p.steps.unwrap_or(1)) {
        return Err("time constraint outside scope".into());
    }
    if let Some(g) = b {
        if p.rename
            .keys()
            .any(|k| !a.inputs.contains_key(k) && !a.outputs.contains_key(k))
            || p.groups.keys().any(|k| !a.outputs.contains_key(k))
        {
            return Err("unmatched port or partition".into());
        }
        if !compatible(p, &a.inputs, &g.inputs) || !compatible(p, &a.outputs, &g.outputs) {
            return Err("port mismatch".into());
        }
        let edge = a
            .edge
            .as_ref()
            .map(|(name, bit)| (p.other_name(name).to_owned(), *bit));
        if !(a.separate_events && g.separate_events) && edge != g.edge {
            return Err("clock mismatch".into());
        }
        if !(a.separate_events && g.separate_events)
            && a.asynchronous
                .as_ref()
                .map(|(name, v)| (p.other_name(name).to_owned(), *v))
                != g.asynchronous
        {
            return Err("asynchronous reset mismatch".into());
        }
    }
    if p.rules.setup && p.induct {
        if let Some(dir) = &p.rules.directory {
            let goals = a
                .outputs
                .keys()
                .map(|k| format!("state {k}\n"))
                .collect::<String>();
            std::fs::write(dir.join("partition.list"), goals).map_err(|e| e.to_string())?;
        }
        println!("SETUP state_outputs={}", a.outputs.len());
        return Ok(true);
    }
    if p.evert {
        let g = b.ok_or("missing implementation for exposed DFFs")?;
        if !a.uniform_events()
            || !g.uniform_events()
            || a.regs != g.regs
            || a.separate_events
            || g.separate_events
            || a.regs.is_empty()
        {
            return Err(
                "exposed registers need identical state names, widths and common event controls"
                    .into(),
            );
        }
        f.initial_step.set(None);
        let q = fresh(f, &a.regs);
        let input = fresh(f, &a.inputs);
        let l = a.frame(f, &input, &q)?;
        let r = g.frame(f, &translate(p, &input), &q)?;
        let mut diff = out(f, p, a, &l, Some(&r))?;
        for (id, d) in &l.next {
            diff.push((format!("D.{id}"), -f.same(d, &r.next[id], false)));
        }
        let bad = f.any(diff.iter().map(|(_, b)| *b));
        return match test(f, &[bad], p.deadline)? {
            Verdict::Refuted(_) => {
                println!("s PROVED exposed_state={}", q.len());
                Ok(true)
            }
            Verdict::Model(m) => {
                let (key, _) = diff
                    .iter()
                    .find(|(_, v)| sat::holds(&m, *v))
                    .ok_or("missing boundary difference")?;
                p.negative_result.set(true);
                println!("s COUNTEREXAMPLE exposed={key}");
                for (key, value) in input.iter().chain(&q) {
                    println!("v 1 {key} {}", show(value, &m));
                }
                Ok(false)
            }
            Verdict::Open => {
                println!("UNKNOWN exposed boundary");
                Ok(false)
            }
        };
    }
    if p.mode == "read" {
        let fr = a.frame(f, &fresh(f, &a.inputs), &fresh(f, &a.regs))?;
        if let Some(id) = &p.ip_boundary {
            println!(
                "IP_BOUNDARY module={id} pins={} wrapper_elaborated=true internal_verified=false",
                p.interface_pins
            );
            return Ok(true);
        }
        if !f.floating.borrow().is_empty() {
            eprintln!(
                "> WARNING: [frontend] undriven nets retain free values in read mode: {:?}",
                f.floating.borrow()
            );
        }
        println!(
            "READ inputs={} outputs={} registers={} assertions={}",
            a.inputs.len(),
            a.outputs.len(),
            a.regs.len(),
            fr.checks.len()
        );
        return Ok(true);
    }
    if a.edge.is_some() && p.steps.is_none() && matches!(p.mode.as_str(), "prove" | "cnf" | "check")
    {
        let g = b.ok_or("a clock boundary requires a design pair")?;
        if !p.settings.is_empty()
            || p.reset.is_some()
            || p.assumes
            || !p.defined.is_empty()
            || p.zero
            || !p.init.is_empty()
        {
            return Err("use equiv -seq for constrained state comparison".into());
        }
        if p.init_free || p.init_unknown || a.regs != g.regs || a.initial != g.initial {
            return Err("different state layout, use induction".into());
        }
        // The state boundary must cover both power-up and later events.
        f.initial_step.set(None);
        let vars = fresh(f, &a.inputs);
        let state = fresh(f, &a.regs);
        let vars2 = translate(p, &vars);
        let l = a.frame(f, &vars, &state)?;
        let r = g.frame(f, &vars2, &state)?;
        let mut bad = out(f, p, a, &l, Some(&r))?
            .into_iter()
            .map(|(_, v)| v)
            .collect::<Vec<_>>();
        let left = a.reactions(f, &vars, &state)?;
        let right = g.reactions(f, &vars2, &state)?;
        if left.len() != right.len() {
            return Err("different event structure".into());
        }
        for (x, y) in left.iter().zip(&right) {
            if x.keys().ne(y.keys()) {
                return Err("different process targets".into());
            }
            for (k, w) in x {
                if w.len() != y[k].len() {
                    return Err("different state width".into());
                }
                bad.push(-f.same(w, &y[k], false));
            }
        }
        let (n, db) = f.formula(&[f.any(bad)]);
        if p.mode == "cnf" {
            print!("{}", dimacs(n, &db));
            return Ok(true);
        }
        if p.mode == "check" {
            return crate::check_proof(n, db);
        }
        if !p.dump.is_empty() {
            std::fs::write(&p.dump, dimacs(n, &db)).map_err(|e| e.to_string())?;
        }
        if let Verdict::Refuted(cert) = sat::checked(n, &db, p.deadline)? {
            print!("c PROVED boundary\n{}", sat::lines(&cert));
            return Ok(true);
        }
        println!("UNKNOWN open state boundary");
        return Ok(false);
    }
    if a.separate_events
        || b.is_some_and(|d| d.separate_events)
        || (p.induct && a.asynchronous.is_some() && p.reset.is_none())
    {
        if !p.induct
            || p.init_unknown
            || p.init_free
            || !p.defined.is_empty()
            || !p.recode.is_empty()
            || !p.settings.is_empty()
            || p.reset.is_some()
            || !p.init.is_empty()
            || p.zero
            || p.assumes
        {
            return Err(
                "use induct without a fixed clock or extra constraints for separate events".into(),
            );
        }
        return crate::induction::events(
            f,
            p,
            a,
            b.ok_or("event comparison requires two modules")?,
        );
    }
    if let Some((pin, level)) = &a.asynchronous {
        if p.reset.as_ref() != Some(&(pin.clone(), *level)) {
            return Err(format!(
                "asynchronous reset requires -reset {pin} {}",
                *level as u8
            ));
        }
    }
    if p.induct {
        if b.is_some()
            && (!p.defined.is_empty()
                || p.ignore_zero
                || p.step_only
                || p.base_only
                || p.induction_skip != 0)
        {
            return Err("property induction options require a single design".into());
        }
        let proved = crate::induction::prove(f, p, a, b)?;
        if !proved && !p.negative_result.get() && b.is_some() && p.eqy_depth.is_some() {
            // A failed induction step may refer to unreachable state. Only
            // the bounded replay from the specified initial condition is a witness.
            for depth in 1..=p.eqy_depth.unwrap().min(32) + 1 {
                let mut finite = p.clone();
                finite.induct = false;
                finite.partition = false;
                finite.steps = Some(depth);
                let safe = run(&finite, a, b, f)?;
                if finite.negative_result.get() {
                    p.negative_result.set(true);
                    break;
                }
                if !safe {
                    break;
                }
            }
        }
        return Ok(proved);
    }
    let steps = p.steps.unwrap_or(1);
    if steps > 4096 || p.settings.keys().any(|(t, _)| *t > steps) {
        return Err("invalid time bound".into());
    }
    if a.edge.is_some() && p.steps.is_none() {
        return Err("clocked designs need -seq or induct".into());
    }
    let mut left = initial(f, p, a, false)?;
    let mut right = if let Some(g) = b {
        initial(f, p, g, true)?
    } else {
        Signals::new()
    };
    let mut goals = vec![];
    let mut frames = vec![];
    let mut jobs = BTreeMap::new();
    for t in 1..=steps {
        f.initial_step.set(Some(if t == 1 && p.reset.is_none() {
            ONE
        } else {
            ZERO
        }));
        let mut input = sample(f, p, a)?;
        if b.is_none() {
            bind_stimulus(f, p, t, &mut input)?;
        }
        let frame = a.frame(f, &input, &left)?;
        let other = if let Some(g) = b {
            // Frame construction only borrows primary inputs. An identity
            // mapping needs neither a second map nor copies of the words.
            let mapped;
            let gate_input = if p.rename.is_empty() {
                &input
            } else {
                mapped = translate(p, &input);
                &mapped
            };
            Some(g.frame(f, gate_input, &right)?)
        } else {
            None
        };
        if p.mode == "equiv"
            && !p.partition
            && p.steps.is_none()
            && p.dump.is_empty()
            && p.settings.is_empty()
            && !p.assumes
            && !p.ignore_zero
            && p.defined.is_empty()
            && !p.gold_x
        {
            if let Some(g) = &other {
                let _span = crate::profile::start(crate::profile::Stage::Arithmetic);
                let pairs: Vec<_> = a
                    .outputs
                    .keys()
                    .map(|id| {
                        (
                            frame.signals[id].clone(),
                            g.signals[p.other_name(id)].clone(),
                        )
                    })
                    .collect();
                if pairs.iter().any(|(x, y)| x != y) {
                    if pairs.iter().all(|(x, y)| x == y || f.balanced(x, y)) {
                        println!("c checked modular output weights");
                        println!("s EQUIVALENT");
                        return Ok(true);
                    }
                    if let Some(count) = crate::division::prove(f, &input, &pairs, p.deadline) {
                        println!("c division {count} verified stages and zero-divisor branch");
                        println!("s EQUIVALENT");
                        return Ok(true);
                    }
                }
            }
        }
        constraints(f, p, a, &frame, t, &mut goals)?;
        if let Some(g) = &other {
            goals.extend(&g.domain);
        }
        if p.eqy_depth.is_some() && p.partition {
            jobs = crate::rules::partitions(
                f,
                p,
                a,
                &frame,
                other.as_ref().ok_or("missing EQY side")?,
                &goals,
            )?;
        }
        let failures = if t > p.skip {
            out(f, p, a, &frame, other.as_ref())?
        } else {
            vec![]
        };
        let mut display = vec![];
        // Escaped names can be resolved only after elaborating the frame.
        let expanded;
        let shown = if p.show.iter().any(|s| s.contains(',')) {
            expanded = p.show.iter().flat_map(|s| signal_parts(&frame.signals, s))
                .map(str::to_owned).collect::<BTreeSet<_>>();
            &expanded
        } else {
            &p.show
        };
        let mut selected: BTreeSet<_> = a
            .inputs
            .keys()
            .chain(a.outputs.keys())
            .chain(shown.iter().filter(|n| !n.starts_with('-')))
            .collect();
        let all = p.show.contains("-show-all") || p.show.contains("-show-public");
        if all {
            selected.extend(frame.signals.keys());
        }
        if p.show.contains("-show-regs") {
            selected.extend(a.regs.keys());
        }
        for name in selected {
            let is_input = a.inputs.contains_key(name);
            let keep = all
                || p.show.is_empty()
                || shown.contains(name)
                || p.show.contains("-show-ports")
                || p.show.contains("-show-regs") && a.regs.contains_key(name)
                || (is_input && p.show.contains("-show-inputs"))
                || (!is_input && p.show.contains("-show-outputs"));
            if keep {
                let second = if let Some(g) = &other {
                    if !is_input {
                        Some(signal(g, p.other_name(name))?.to_vec())
                    } else {
                        None
                    }
                } else {
                    None
                };
                display.push((name.clone(), signal(&frame, name)?.to_vec(), second));
            }
        }
        frames.push(Observation {
            input,
            display,
            failures,
        });
        left = frame.next;
        if let Some(g) = other {
            right = g.next;
        }
    }
    let proof = frames.iter().any(|r| !r.failures.is_empty());
    if proof && !goals.is_empty() {
        match test(f, &goals, p.deadline)? {
            Verdict::Refuted(_) => return Err("unsatisfiable assumptions".into()),
            Verdict::Open => {
                println!("UNKNOWN");
                return Ok(false);
            }
            Verdict::Model(_) => {}
        }
    }
    // Keep the order of the original miter, including the DIMACS numbering.
    let mut bad = F;
    let mut prefix = Vec::with_capacity(steps);
    for row in &frames {
        for &(_, l) in &row.failures {
            bad = f.or(bad, l);
        }
        prefix.push(bad);
    }
    if ((p.mode == "equiv" && b.is_some()) || (p.mode == "sat" && p.miter.is_some()))
        && proof
        && p.steps.is_none()
        && !p.partition
        && p.dump.is_empty()
        && goals.iter().all(|&l| l == T)
        && bad != F
        && !f.corner_difference(bad)
    {
        let success = if b.is_some() { "EQUIVALENT" } else { "PROVED" };
        let phase = crate::profile::start(crate::profile::Stage::Cofactor);
        if let Some(rows) = f.exhaustive_false(bad) {
            println!("c exhaustive assignments={rows}");
            println!("s {success}");
            return Ok(true);
        }
        if let Some(parts) = f.cofactor_proof(bad, frames[0].input.values(), p.miter.is_some()) {
            println!("c verified control cofactors={parts}");
            println!("s {success}");
            return Ok(true);
        }
        drop(phase);
        let _span = crate::profile::start(crate::profile::Stage::Diagram);
        if crate::diagram::port_identity(f, bad, &frames[0].input) {
            println!("c verified interleaved decision diagram");
            println!("s {success}");
            return Ok(true);
        }
    }
    if proof {
        goals.push(bad);
    }
    // Enumerate distinct observations, never the auxiliary CNF variables.
    // A single ordinary answer needs no projection and no blocking clause.
    // Display and recheck still use the complete original frames.
    let observed: Vec<Bit> = if p.limit > 1 || p.max_unknown {
        frames
            .iter()
            .flat_map(|row| {
                row.display.iter().flat_map(|(_, bits, other)| {
                    bits.iter().copied().chain(other.iter().flatten().copied())
                })
            })
            .collect()
    } else {
        Vec::new()
    };
    let mut projection = vec![];
    if p.limit > 1 || p.max_unknown {
        projection.extend(observed.iter().flat_map(|b| [b.one, b.zero]));
    }
    let mut unknowns = vec![];
    if p.max_unknown {
        unknowns = observed.iter().map(|b| -f.or(b.one, b.zero)).collect();
        projection.extend(&unknowns);
        if proof && p.limit == 1 {
            projection.extend(&prefix);
        }
    }
    let (n, mut db) = f.with_projections(&goals, &projection);
    if !p.dump.is_empty() {
        std::fs::write(&p.dump, dimacs(n, &db)).map_err(|e| e.to_string())?;
    }
    if p.mode == "cnf" {
        print!("{}", dimacs(n, &db));
        return Ok(true);
    }
    if p.mode == "check" {
        return crate::check_proof(n, db);
    }
    if p.eqy_depth.is_some() && p.partition {
        if jobs.is_empty() {
            return Err("no output partitions".into());
        }
        let (mismatch, unknown) = crate::rules::schedule(f, p, &jobs)?;
        if p.rules.setup {
            println!("SETUP partitions={}", jobs.len());
            return Ok(true);
        }
        if !mismatch {
            if unknown {
                println!("UNKNOWN strategy coverage");
                return Ok(false);
            }
            println!("s EQUIVALENT");
            return Ok(true);
        }
        // Re-solve the complete miter to produce a top-level counterexample.
    } else if p.partition {
        let base = &goals[..goals.len() - 1];
        let mut done = true;
        let mut groups = BTreeMap::new();
        for (name, l) in frames.iter().flat_map(|row| &row.failures) {
            let key = p.groups.get(name).unwrap_or(name);
            let fail = groups.entry(key).or_insert(F);
            *fail = f.or(*fail, *l);
        }
        for (name, l) in groups {
            let mut one = base.to_vec();
            one.push(l);
            match test(f, &one, p.deadline)? {
                Verdict::Refuted(_) => println!("c partition {name} PASS"),
                _ => {
                    done = false;
                    break;
                }
            }
        }
        if done {
            println!(
                "s {}",
                if p.steps.is_some() {
                    format!("BOUNDED {steps}")
                } else {
                    "EQUIVALENT".into()
                }
            );
            return Ok(true);
        }
    }
    // Partition queries may have appended OR gates since the CNF snapshot.
    // They are not additional constraints, but full graph replay visits them.
    let n = n.max(f.operations().len() - 1);
    for i in 0..p.limit {
        // Try corner assignments only as witnesses. Every candidate goes
        // through full graph evaluation and every emitted clause is checked.
        let mut witness = None;
        if proof && p.limit == 1 && steps > 1 && bad != F {
            match counterexample::shortest(f, p, &frames, &goals, &prefix)? {
                sat::Answer::Sat(m) => witness = Some(Verdict::Model(m)),
                sat::Answer::Open => {
                    println!("UNKNOWN timeout");
                    return Ok(false);
                }
                sat::Answer::Unsat => {
                    // Keep the original complete proof path and certificate.
                    let full = sat::checked(n, &db, p.deadline)?;
                    if matches!(full, Verdict::Model(_)) {
                        return Err("prefix refutation disagrees with full miter".into());
                    }
                    witness = Some(full);
                }
            }
        }
        if i == 0 && proof && witness.is_none() {
            for fill in [false, true] {
                let mut m = vec![fill; n + 1];
                if f.replay(&mut m, &goals).is_ok()
                    && db.iter().all(|row| row.iter().any(|&l| sat::holds(&m, l)))
                {
                    witness = Some(Verdict::Model(m));
                    break;
                }
            }
        }
        let result = match witness {
            Some(w) => w,
            None => sat::checked(n, &db, p.deadline)?,
        };
        match result {
            Verdict::Refuted(cert) => {
                if i > 0 {
                    println!("c EXHAUSTED {i}");
                    return Ok(!proof);
                }
                if p.mode == "prove" {
                    print!("c PROVED boundary\n{}", sat::lines(&cert));
                } else if !proof {
                    p.negative_result.set(true);
                    println!("s UNSATISFIABLE");
                    return Ok(false);
                } else if p.steps.is_some() {
                    println!("s BOUNDED {steps}");
                } else if b.is_some() {
                    println!("s EQUIVALENT");
                } else {
                    println!("s PROVED");
                }
                return Ok(true);
            }
            Verdict::Open => {
                println!("UNKNOWN");
                return Ok(false);
            }
            Verdict::Model(mut model) => {
                f.replay(&mut model, &goals)?;
                // Enumeration blocks complete observations. A shorter display
                // there would turn distinct projections into duplicate traces.
                let count = if proof && p.limit == 1 {
                    let depth =
                        counterexample::minimize(f, p, &frames, &goals, &prefix, &mut model)?;
                    if p.max_unknown {
                        db.push(vec![prefix[depth - 1]]);
                    }
                    depth
                } else {
                    steps
                };
                // Grow an inclusion-maximal set of X bits. Every subsequent
                // query fixes all current X positions and requires a new one.
                if p.max_unknown {
                    loop {
                        let old = db.len();
                        let mut more = vec![];
                        for &l in &unknowns {
                            if sat::holds(&model, l) {
                                db.push(vec![l]);
                            } else {
                                more.push(l);
                            }
                        }
                        if more.is_empty() {
                            db.truncate(old);
                            break;
                        }
                        db.push(more);
                        let next = sat::checked(n, &db, p.deadline)?;
                        db.truncate(old);
                        match next {
                            Verdict::Model(m) => {
                                model = m;
                                f.replay(&mut model, &goals)?;
                            }
                            Verdict::Refuted(_) => break,
                            Verdict::Open => {
                                println!("UNKNOWN timeout");
                                return Ok(false);
                            }
                        }
                    }
                }
                if proof {
                    f.replay(&mut model, &goals)?;
                    if !db
                        .iter()
                        .all(|row| row.iter().any(|&l| sat::holds(&model, l)))
                    {
                        return Err("counterexample violates original CNF".into());
                    }
                }
                println!(
                    "s {}",
                    if proof {
                        "COUNTEREXAMPLE"
                    } else {
                        "SATISFIABLE"
                    }
                );
                if proof {
                    p.negative_result.set(true);
                }
                let trace = counterexample::display(p, a, &frames[..count], &model, proof)?;
                if i == 0 {
                    save_trace(p, &trace)?;
                }
                if i + 1 < p.limit {
                    let mut block = vec![];
                    for &bit in &observed {
                        let hi = sat::holds(&model, bit.one);
                        let lo = sat::holds(&model, bit.zero);
                        if p.max_unknown && !hi && !lo {
                            continue;
                        }
                        if hi {
                            block.push(-bit.one);
                        } else if lo {
                            block.push(-bit.zero);
                        } else {
                            block.extend([bit.one, bit.zero]);
                        }
                    }
                    db.push(block);
                }
            }
        }
    }
    Ok(!proof)
}

fn save_trace(p: &Plan, signals: &BTreeMap<String, Vec<String>>) -> Res<()> {
    let samples = signals.values().next().map_or(0, Vec::len);
    if signals.values().any(|wave| wave.len() != samples) {
        return Err("inconsistent trace channel lengths".into());
    }
    if !p.vcd.is_empty() {
        let mut v = String::from("$timescale 1ns $end\n$scope module logicsat $end\n");
        for (i, (name, wave)) in signals.iter().enumerate() {
            v.push_str(&format!("$var wire {} w{i} {name} $end\n", wave[0].len()));
        }
        v.push_str("$upscope $end\n$enddefinitions $end\n");
        for step in 0..samples {
            v.push_str(&format!("#{step}\n"));
            for (i, wave) in signals.values().enumerate() {
                v.push_str(&format!("b{} w{i}\n", wave[step]));
            }
        }
        std::fs::write(&p.vcd, v).map_err(|e| e.to_string())?;
    }
    if !p.json.is_empty() {
        let rows: Vec<_> = signals
            .iter()
            .map(|(name, values)| {
                let mut wave = String::new();
                let mut data = vec![];
                for value in values {
                    if data.last() == Some(&value) {
                        wave.push('.');
                        continue;
                    }
                    data.push(value);
                    wave.push(if value.len() == 1 {
                        value.as_bytes()[0] as char
                    } else {
                        '='
                    });
                }
                if values[0].len() == 1 {
                    format!("{{\"name\":{name:?},\"wave\":{wave:?}}}")
                } else {
                    format!("{{\"name\":{name:?},\"wave\":{wave:?},\"data\":{data:?}}}")
                }
            })
            .collect();
        let scale = signals.values().map(|v| v[0].len()).max().unwrap_or(1) as f64 / 4.0;
        std::fs::write(
            &p.json,
            format!(
                "{{\"signal\":[{}],\"config\":{{\"hscale\":{scale:.2}}}}}\n",
                rows.join(",")
            ),
        )
        .map_err(|e| e.to_string())?;
    }
    Ok(())
}

// Eagerly specialize only literal whole-port assignments in a sampled
// single-design query. Slices and concatenations stay on the ordinary
// per-bit precedence path. The full constraint pass still verifies them.
fn bind_stimulus(f: &Logic, p: &Plan, t: usize, ports: &mut Signals) -> Res<()> {
    if p.mode != "sat"
        || !p.undef
        || p.steps.is_none()
        || p.settings.is_empty()
        || p.settings
            .keys()
            .any(|(_, name)| !ports.contains_key(name) || name.contains([',', '[', ']']))
    {
        return Ok(());
    }
    for (name, word) in ports {
        if p.reset.as_ref().is_some_and(|(pin, _)| pin == name) {
            continue;
        }
        // An empty local override cancels the global assignment.
        let Some(raw) = p
            .settings
            .get(&(t, name.clone()))
            .or_else(|| p.settings.get(&(0, name.clone())))
        else {
            continue;
        };
        if raw.is_empty()
            || raw.contains(',')
            || !(raw == "~0"
                || raw.starts_with(|c: char| c.is_ascii_digit() || c == '-' || c == '\''))
        {
            continue;
        }
        let v = rhs_constant(f, raw, word.len(), p.yosys)?;
        if v.len() == word.len() && v.iter().all(|b| *b == ONE || *b == ZERO) {
            *word = v;
        }
    }
    Ok(())
}

pub fn sample(f: &Logic, p: &Plan, d: &Design) -> Res<Signals> {
    let mut map: Signals = d
        .inputs
        .iter()
        .map(|(name, &w)| {
            let may_x = p.undef
                && !p.gold_x
                && p.eqy_depth.is_none()
                && (!(p.def_inputs
                    || p.defined
                        .iter()
                        .any(|(at, op, id)| *at == 0 && op == "-set-def" && id == name))
                    || p.defined.iter().any(|(at, _, id)| *at != 0 && id == name));
            (
                name.clone(),
                if may_x { f.inputs_x(w) } else { f.inputs(w) },
            )
        })
        .collect();
    // A SAT time step advances storage. The physical clock net remains
    // ordinary input data. clk2fflogic encodes edge conditions explicitly.
    if let Some((pin, set)) = &p.reset {
        if d.inputs.get(pin) != Some(&1) {
            return Err("missing scalar reset input".into());
        }
        map.insert(pin.clone(), vec![if *set { ZERO } else { ONE }]);
    }
    Ok(map)
}

pub fn initial(f: &Logic, p: &Plan, d: &Design, second: bool) -> Res<Signals> {
    if let Some((pin, level)) = &p.reset {
        if p.zero || p.init_free || p.init_unknown || !p.init.is_empty() {
            return Err("reset and explicit initialization conflict".into());
        }
        let mut inputs = fresh(f, &d.inputs);
        let name = if second { p.other_name(pin) } else { pin };
        if d.inputs.get(name) != Some(&1) || d.edge.is_none() {
            return Err("reset needs a clocked design and scalar input".into());
        }
        inputs.insert(name.to_owned(), vec![if *level { ONE } else { ZERO }]);
        f.initial_step.set(Some(ONE));
        let old = fresh(f, &d.regs);
        let mut frame = d.frame(f, &inputs, &old)?;
        // For a single-design four-state trace, a bit held through reset
        // retains its declared initial value or X. Never infer a fill for
        // a data-dependent reset, a property proof or a design comparison.
        if p.mode == "sat"
            && p.steps.is_some()
            && p.undef
            && !p.induct
            && p.right.is_empty()
            && p.props.is_empty()
            && !p.assertions
            && p.miter.is_none()
            && !p.assumes
            && p.defined.is_empty()
        {
            for (name, next) in &mut frame.next {
                for (i, bit) in next.iter_mut().enumerate() {
                    if old.get(name).and_then(|word| word.get(i)) == Some(&*bit) {
                        *bit = d
                            .initial
                            .get(name)
                            .and_then(|v| v.get(i))
                            .copied()
                            .unwrap_or(X);
                        if *bit == X {
                            continue;
                        }
                    }
                    if *bit != ONE && *bit != ZERO {
                        return Err("reset does not determine every state bit".into());
                    }
                }
            }
            return Ok(frame.next);
        }
        if frame
            .next
            .values()
            .any(|v| integer(v).is_none() && v.iter().any(|b| *b != ZERO && *b != ONE))
        {
            return Err("reset does not determine every state bit".into());
        }
        return Ok(frame.next);
    }
    init(f, p, d)
}
