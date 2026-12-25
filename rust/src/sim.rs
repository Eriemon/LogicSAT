//! Edge-sampled simulation and replay of external digital waveforms.
use crate::elab::{Design, Signals};
use crate::logic::{Logic, Word, ONE, X, ZERO};
use crate::rtl::Res;
use crate::wave::{Trace, Values};
use std::collections::BTreeMap;

#[derive(Clone, Default)]
pub struct Job {
    pub clock: String,
    pub negative: bool,
    reset: Option<(String, bool)>,
    cycles: Option<u64>,
    reset_length: u64,
    input: Option<String>,
    pub vcd: Option<String>,
    fst: Option<String>,
    scope: Option<String>,
    mode: String,
    start: Option<String>,
    stop: Option<String>,
    pub expect_difference: bool,
}

impl Job {
    pub fn parse(args: &[String], expected: bool) -> Res<Self> {
        let mut job = Self {
            reset_length: 1,
            expect_difference: expected,
            ..Default::default()
        };
        let mut it = args.iter();
        while let Some(arg) = it.next() {
            let mut value = || {
                it.next()
                    .cloned()
                    .ok_or_else(|| format!("missing value after {arg}"))
            };
            match arg.as_str() {
                "-clock" | "-clockn" if job.clock.is_empty() => {
                    job.clock = value()?;
                    job.negative = arg == "-clockn";
                }
                "-reset" | "-resetn" if job.reset.is_none() => {
                    job.reset = Some((value()?, arg == "-reset"))
                }
                "-n" => {
                    job.cycles = Some(value()?.parse().map_err(|_| "invalid number of cycles")?)
                }
                "-rstlen" => {
                    job.reset_length = value()?.parse().map_err(|_| "invalid reset length")?
                }
                "-vcd" => job.vcd = Some(value()?),
                "-fst" => job.fst = Some(value()?),
                "-r" => job.input = Some(value()?),
                "-scope" => job.scope = Some(value()?),
                "-start" => job.start = Some(value()?),
                "-stop" => job.stop = Some(value()?),
                "-sim-cmp" | "-sim-gold" | "-sim-gate" if job.mode.is_empty() => {
                    job.mode = arg.clone()
                }
                _ => return Err(format!("unsupported sim flag {arg}")),
            }
        }
        if job.clock.is_empty() || job.cycles.is_some_and(|n| n > 1_000_000) {
            return Err("expected a clock and bounded length".into());
        }
        if job.input.is_none()
            && (!job.mode.is_empty()
                || job.scope.is_some()
                || job.start.is_some()
                || job.stop.is_some())
        {
            return Err("comparison options need -r".into());
        }
        if job.input.is_some() && (job.vcd.is_some() || job.fst.is_some() || job.reset.is_some()) {
            return Err("ambiguous replay options".into());
        }
        if job.vcd.is_some() && job.vcd == job.fst {
            return Err("VCD and FST cannot share a path".into());
        }
        if expected && job.mode.is_empty() {
            return Err("expected difference requires simulation comparison".into());
        }
        Ok(job)
    }

    pub fn stimulus(&self, d: &Design) -> Res<Trace> {
        let n = self.cycles.unwrap_or(1);
        let mut wave = Trace {
            exponent: -9,
            end: n * 10 + 2,
            ..Trace::default()
        };
        for k in 0..=2 * n {
            let mut row = Values::new();
            if k == 0 {
                for (id, &w) in &d.inputs {
                    row.insert(id.clone(), "x".repeat(w));
                }
            }
            let high = (k % 2 == 0) ^ self.negative;
            row.insert(
                self.clock.clone(),
                if k == 0 {
                    "x"
                } else if high {
                    "1"
                } else {
                    "0"
                }
                .into(),
            );
            if let Some((pin, positive)) = &self.reset {
                if d.inputs.get(pin) != Some(&1) || pin == &self.clock {
                    return Err("invalid reset port".into());
                }
                row.insert(
                    pin.clone(),
                    if (k / 2 < self.reset_length) == *positive {
                        "1"
                    } else {
                        "0"
                    }
                    .into(),
                );
            }
            wave.samples.insert(5 * k, row);
        }
        Ok(wave)
    }

    fn matches(&self, sim: &str, reference: &str) -> bool {
        sim.len() == reference.len()
            && sim.bytes().zip(reference.bytes()).all(|(a, b)| {
                a == b
                    || (self.mode == "-sim-gold" && a == b'x')
                    || (self.mode == "-sim-gate" && b == b'x')
            })
    }

    pub fn run(&self, f: &Logic, d: &Design, top: &str) -> Res<bool> {
        if d.separate_events
            || d.asynchronous.is_some()
            || d.inputs.get(&self.clock) != Some(&1)
            || d.edge.as_ref().is_some_and(|(n, _)| n != &self.clock)
        {
            return Err("simulation needs a single declared clock".into());
        }
        let wave = if let Some(path) = &self.input {
            crate::wave::read(path, self.scope.as_deref().unwrap_or(top))?
        } else {
            self.stimulus(d)?
        };
        let start = ticks(self.start.as_deref(), wave.exponent, 0)?;
        let end = ticks(self.stop.as_deref(), wave.exponent, wave.end)?.min(wave.end);
        if start > end {
            return Err("invalid replay window".into());
        }
        let mut state: Signals = d
            .regs
            .iter()
            .map(|(n, &w)| {
                (
                    n.clone(),
                    d.initial.get(n).cloned().unwrap_or_else(|| vec![X; w]),
                )
            })
            .collect();
        let mut history = None;
        let mut inputs = BTreeMap::new();
        let mut reference = Values::new();
        let mut output = Trace {
            end: wave.end,
            exponent: wave.exponent,
            ..Trace::default()
        };
        let mut last = Values::new();
        let mut comparisons = 0;
        let mut samples = 0;
        let mut previous_clock = None;
        for (&t, changes) in wave.samples.range(..=end) {
            reference.extend(changes.clone());
            for (id, &width) in &d.inputs {
                let data = reference
                    .get(id)
                    .ok_or_else(|| format!("missing stimulus {top}.{id}"))?;
                if data.len() != width {
                    return Err(format!("stimulus width {id}"));
                }
                let word: Word = data
                    .bytes()
                    .rev()
                    .map(|b| match b {
                        b'0' => ZERO,
                        b'1' => ONE,
                        _ => X,
                    })
                    .collect();
                inputs.insert(id.clone(), word);
            }
            let clk = inputs[&self.clock][0];
            let edge = previous_clock.is_none_or(|c| c != clk);
            if let Some((_, rise)) = &d.edge {
                if (previous_clock, clk)
                    == if *rise {
                        (Some(ZERO), ONE)
                    } else {
                        (Some(ONE), ZERO)
                    }
                {
                    state = history.take().ok_or("missing pre-edge data")?;
                }
            }
            previous_clock = Some(clk);
            f.initial_step.set(Some(if t == 0 { ONE } else { ZERO }));
            let frame = d.frame(f, &inputs, &state)?;
            history = Some(frame.next);
            if t < start || !edge {
                continue;
            }
            if self.cycles.is_some_and(|n| samples >= 2 * n + 1) {
                break;
            }
            let mut record = Values::new();
            for name in d.inputs.keys().chain(d.outputs.keys()) {
                let bits = &frame.signals[name];
                let actual: String = bits
                    .iter()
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
                    .collect();
                if d.outputs.contains_key(name) && !self.mode.is_empty() {
                    let want = reference
                        .get(name)
                        .ok_or_else(|| format!("missing reference {name}"))?;
                    if want.len() != bits.len() {
                        return Err(format!("output width {name}"));
                    }
                    if !self.matches(&actual, want) {
                        let message=format!("Signal difference at {t} for {top}.{name}: file={want} simulated={actual}");
                        if self.expect_difference {
                            println!("EXPECTED {message}");
                            return Ok(true);
                        }
                        return Err(message);
                    }
                    comparisons += 1;
                }
                if last.get(name) != Some(&actual) {
                    last.insert(name.clone(), actual.clone());
                    record.insert(name.clone(), actual);
                }
            }
            output.samples.insert(t, record);
            samples += 1;
        }
        if self.expect_difference {
            return Err("expected Signal difference did not occur".into());
        }
        if samples == 0 || (!self.mode.is_empty() && comparisons == 0) {
            return Err("empty simulation comparison".into());
        }
        if let Some(file) = &self.fst {
            output.write_fst(top, file)?;
        }
        if let Some(file) = &self.vcd {
            output.write_vcd(top, file)?;
        }
        println!(
            "SIM samples={samples} comparisons={comparisons} start={start} last={} mode={}",
            output.samples.keys().next_back().unwrap(),
            self.mode
        );
        Ok(true)
    }
}

fn ticks(text: Option<&str>, exponent: i8, default: u64) -> Res<u64> {
    let Some(s) = text else { return Ok(default) };
    let split = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
    let value = s[..split]
        .parse::<u64>()
        .map_err(|_| "invalid simulation time")?;
    let scale = match &s[split..] {
        "fs" => -15,
        "ps" => -12,
        "ns" => -9,
        "us" => -6,
        "ms" => -3,
        "s" => 0,
        "" => exponent as i32,
        _ => return Err("invalid simulation unit".into()),
    };
    let diff = scale - exponent as i32;
    let factor = 10u64
        .checked_pow(diff.unsigned_abs())
        .ok_or("time overflow")?;
    if diff >= 0 {
        value.checked_mul(factor).ok_or("time overflow".into())
    } else if value % factor == 0 {
        Ok(value / factor)
    } else {
        Err("time not aligned to FST tick".into())
    }
}
