//! Formal environment assumptions for sampled RTL scripts.
use crate::elab::{literal, Design, Frame};
use crate::equiv::{fresh, signal};
use crate::logic::{Bit, Logic, Word};
use crate::rtl::Res;
use crate::sat::Lit;

#[derive(Clone, Default)]
pub struct Initial {
    // Each command has its own clock and ordered list of RHS expressions.
    settings: Vec<(String, Vec<String>, Option<(String, bool)>)>,
    counts: Vec<(usize, usize, Option<usize>)>,
}

impl Initial {
    pub fn empty(&self) -> bool {
        self.settings.is_empty() && self.counts.is_empty()
    }
    pub fn parse(&mut self, words: &[String]) -> Res<()> {
        let mut args = words.iter();
        let mut clock = None;
        let start = self.settings.len();
        while let Some(flag) = args.next() {
            let lhs = args.next().ok_or("missing fminit signal")?.clone();
            match flag.as_str() {
                "-posedge" | "-negedge" if clock.is_none() => {
                    clock = Some((lhs, flag == "-posedge"))
                }
                "-set" | "-seq" => {
                    let rhs = args.next().ok_or("missing fminit value")?;
                    let values: Vec<_> = rhs.split(',').map(str::to_owned).collect();
                    if values.iter().any(String::is_empty)
                        || values.len() > 4096
                        || flag == "-set" && values.len() != 1
                    {
                        return Err("bad fminit sequence".into());
                    }
                    self.settings.push((lhs, values, None));
                }
                _ => return Err(format!("unknown fminit option {flag}")),
            }
        }
        if self.settings.len() == start {
            return Err("empty fminit".into());
        }
        for entry in &mut self.settings[start..] {
            entry.2 = clock.clone();
        }
        Ok(())
    }
    pub fn assert_cells(&mut self, count: &str, filter: &[String]) -> Res<()> {
        let width = match filter {
            [] => None,
            [spec, join] if join == "%i" => Some(
                spec.strip_prefix("r:A_WIDTH=")
                    .ok_or("unsupported equality selector")?
                    .parse()
                    .map_err(|_| "invalid comparison width")?,
            ),
            _ => return Err("invalid equality selector".into()),
        };
        self.counts.push((
            self.settings.len(),
            count.parse().map_err(|_| "bad cell count")?,
            width,
        ));
        Ok(())
    }

    // Parse in the RHS's own width. Z positions impose no restriction,
    // including leading Z extension. A narrower RHS constrains low bits only.
    fn operands(f: &Logic, frame: &Frame, name: &str, raw: &str) -> Res<(Word, Word)> {
        let dest = signal(frame, name)?;
        let mut care = vec![true; dest.len()];
        let data = if raw.starts_with(|c: char| c.is_ascii_digit() || c == '\'') {
            let clean = raw.to_ascii_lowercase().replace('_', "").replace("'s", "'");
            if clean == "'z" {
                return Ok((vec![], vec![]));
            }
            if let Some((_, d)) = clean.split_once('\'') {
                let size = match d.as_bytes().first() {
                    Some(b'b') => 1,
                    Some(b'o') => 3,
                    Some(b'h') => 4,
                    _ => 0,
                };
                if size > 0 && d.len() > 1 {
                    let digits = &d.as_bytes()[1..];
                    for (i, c) in care.iter_mut().enumerate() {
                        let pos = (i / size).min(digits.len() - 1);
                        *c = !matches!(digits[digits.len() - 1 - pos], b'z' | b'?');
                    }
                }
            }
            let fill = matches!(clean.as_str(), "'0" | "'1" | "'x");
            literal(&clean, if fill { dest.len() } else { 0 }, f)?
        } else {
            signal(frame, raw)?.to_vec()
        };
        let mut left = vec![];
        let mut right = vec![];
        for ((&x, y), keep) in dest.iter().zip(data).zip(care) {
            if keep {
                left.push(x);
                right.push(y);
            }
        }
        Ok((left, right))
    }

    pub fn validate(&self, f: &Logic, d: &Design) -> Res<usize> {
        if self.empty() {
            return Ok(0);
        }
        let frame = d.frame(f, &fresh(f, &d.inputs), &fresh(f, &d.regs))?;
        let mut widths = vec![];
        let mut counts = vec![0];
        for (name, values, clock) in &self.settings {
            if clock.is_some() && clock.as_ref() != d.edge.as_ref() {
                return Err("fminit clock must match the sampled edge".into());
            }
            for raw in values {
                let (left, _) = Self::operands(f, &frame, name, raw)?;
                if !left.is_empty() {
                    widths.push(left.len());
                }
            }
            counts.push(widths.len());
        }
        for &(at, want, filter) in &self.counts {
            let existing = d.flat_equalities(f)?;
            let actual = existing
                .iter()
                .chain(&widths[..counts[at]])
                .filter(|&&w| filter.is_none_or(|k| k == w))
                .count();
            if actual != want {
                return Err(format!("expected {want} equality cells, found {actual}"));
            }
        }
        Ok(widths.len())
    }
    pub fn constrain(&self, f: &Logic, frame: &Frame, t: usize, out: &mut Vec<Lit>) -> Res<()> {
        for (name, values, _) in &self.settings {
            let value = &values[(t - 1).min(values.len() - 1)];
            let (x, y) = Self::operands(f, frame, name, value)?;
            if !x.is_empty() {
                let eq: Bit = f.binary("==", x, y)[0];
                out.push(eq.one);
            }
        }
        Ok(())
    }
    // An induction step may start at any time. Only constant assumptions
    // are stationary. The full sequences are enforced in the base trace.
    pub fn stationary(&self) -> bool {
        self.settings.iter().all(|(_, v, _)| v.len() == 1)
    }
    pub fn retain_stationary(&mut self) {
        self.settings.retain(|(_, v, _)| v.len() == 1);
    }
}
