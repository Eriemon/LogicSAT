//! Recognize a signed remainder recurrence by matching actual Boolean roots.
//! Prove the other implementation over one or two incoming bits at a time.
use crate::diagram::Diagram;
use crate::elab::Signals;
use crate::logic::*;
use crate::sat::Lit;
use std::collections::BTreeSet;
use std::time::Instant;

fn non_restoring(f: &Logic, a: &Word, d: &Word) -> (Word, Word) {
    let n = a.len();
    let divisor = fit(d.clone(), n);
    let mut raw = vec![ZERO; n];
    let mut q = vec![ZERO; n];
    for j in (0..n).rev() {
        raw.rotate_right(1);
        raw[0] = a[j];
        let minus = f.binary("-", raw.clone(), divisor.clone());
        let plus = f.binary("+", raw.clone(), divisor.clone());
        raw = f.mux(raw[n - 1], &plus, &minus);
        q[j] = raw[n - 1].flip();
    }
    let corrected = f.binary("+", raw.clone(), divisor);
    let r = f.mux(raw[n - 1], &corrected, &raw);
    (q, r)
}

fn subtract(dd: &mut Diagram, x: &[Lit], y: &[Lit]) -> (Vec<Lit>, Lit) {
    let mut borrow = F;
    let mut result = vec![];
    for (&a, &b) in x.iter().zip(y) {
        let p = dd.xor(a, b);
        result.push(dd.xor(p, borrow));
        borrow = dd.mux(p, b, borrow);
    }
    (result, borrow)
}

struct Target<'a> {
    ops: &'a [Op],
    dividend: &'a Word,
    divisor: &'a Word,
    quotient: &'a Word,
    remainder: &'a Word,
    cuts: Vec<Vec<Vec<Lit>>>,
}

impl Target<'_> {
    // At entry the low bits of the preceding cut denote R, 0 <= R < D.
    // The outgoing digit and remainder must equal the restoring recurrence
    // for every D>0 and every such R, including unreachable input combinations.
    fn stage(
        &self,
        dd: &mut Diagram,
        prior: &[Lit],
        end: usize,
        stride: usize,
    ) -> Option<Vec<Lit>> {
        let m = self.divisor.len();
        let n = self.dividend.len();
        let mut map = vec![0; self.ops.len()];
        map[1] = T;
        let mut input = vec![];
        for (i, b) in self.dividend.iter().enumerate() {
            // A bijection on all dividend bits, so the current digit always
            // occupies the same variables without identifying distinct bits.
            let l = dd.input(((i + end) % n) as u32);
            map[b.one as usize] = l;
            input.push(l);
        }
        let mut d = vec![];
        let mut r = vec![];
        for (i, b) in self.divisor.iter().enumerate() {
            let l = dd.input((n + 2 * i) as u32);
            map[b.one as usize] = l;
            d.push(l);
            r.push(if prior.is_empty() {
                F
            } else {
                dd.input((n + 2 * i + 1) as u32)
            });
        }
        let (_, mut guard) = subtract(dd, &r, &d);
        for (i, &node) in prior.iter().enumerate() {
            let index = node.unsigned_abs() as usize;
            let v = r.get(i).copied().unwrap_or(F) * node.signum();
            if map[index] == 0 {
                map[index] = v;
            } else {
                let differs = dd.xor(map[index], v);
                guard = dd.and(guard, -differs);
            }
        }
        if guard == F {
            return None;
        }
        d.push(F);
        for j in (n - end..n - end + stride).rev() {
            r.insert(0, input[j]);
            let (sub, borrow) = subtract(dd, &r, &d);
            let real = dd.lift(self.ops, &mut map, self.quotient[j].one)?;
            if !dd.implies_equal(guard, real, -borrow) {
                return None;
            }
            r = (0..m).map(|i| dd.mux(borrow, r[i], sub[i])).collect();
        }
        let terminal: Vec<_> = self.remainder.iter().map(|b| b.one).collect();
        let candidates = if end == n {
            std::slice::from_ref(&terminal)
        } else {
            self.cuts[end].as_slice()
        };
        'words: for word in candidates {
            for (j, &l) in word.iter().enumerate() {
                let actual = dd.lift(self.ops, &mut map, l)?;
                if !dd.implies_equal(guard, actual, r.get(j).copied().unwrap_or(F)) {
                    continue 'words;
                }
            }
            if !dd.exhausted {
                return Some(word.clone());
            }
        }
        None
    }

    fn prove(&self, deadline: Option<Instant>) -> Option<usize> {
        for stride in [1, 2] {
            let mut cut = vec![];
            let n = self.dividend.len();
            if n % stride != 0 {
                continue;
            }
            // Reuse canonical nodes and exact operations, never the prior
            // stage's graph-to-variable map or a previous proof outcome.
            let mut dd = Diagram::new();
            for i in (stride..=n).step_by(stride) {
                if deadline.is_some_and(|t| Instant::now() >= t) {
                    return None;
                }
                let mut answer = self.stage(&mut dd, &cut, i, stride);
                if dd.exhausted {
                    dd = Diagram::new();
                    answer = self.stage(&mut dd, &cut, i, stride);
                }
                let Some(next) = answer else {
                    break;
                };
                if i == n {
                    return Some(n / stride);
                }
                cut = next;
            }
        }
        None
    }
}

pub fn prove(
    f: &Logic,
    inputs: &Signals,
    outputs: &[(Word, Word)],
    deadline: Option<Instant>,
) -> Option<usize> {
    if inputs.len() != 2 || outputs.len() != 2 || f.undef {
        return None;
    }
    let mut operands: Vec<_> = inputs.values().collect();
    operands.sort_by_key(|v| v.len());
    let d = operands[0];
    let a = operands[1];
    let n = a.len();
    let m = d.len();
    if m < 3
        || n < m + 2
        || n > 63
        || !outputs
            .iter()
            .all(|(x, y)| x.len() == n && y.len() == n && x.iter().chain(y).all(|b| b.known()))
    {
        return None;
    }
    if !a.iter().chain(d).all(|x| x.one > 1 && x.known()) {
        return None;
    }
    let (q, r) = non_restoring(f, a, d);
    let mut target = None;
    for k in [0, 1] {
        if q == outputs[k].0 && r == outputs[1 - k].0 {
            target = Some((&outputs[k].1, &outputs[1 - k].1));
        }
        if q == outputs[k].1 && r == outputs[1 - k].1 {
            target = Some((&outputs[k].0, &outputs[1 - k].0));
        }
    }
    let (quotient, remainder) = target?;
    let (ops, observed) = f.snapshot();
    // X-free division by zero is checked directly on the two output cones.
    let mut dd = Diagram::new();
    let mut map = vec![0; ops.len()];
    map[1] = T;
    let mut support = vec![0u64; ops.len()];
    for (i, b) in a.iter().enumerate() {
        map[b.one as usize] = dd.input(i as u32);
        support[b.one as usize] = 1u64 << i;
    }
    for b in d {
        map[b.one as usize] = F;
    }
    for (x, y) in outputs {
        for (l, h) in x.iter().zip(y) {
            if dd.lift(&ops, &mut map, l.one)? != dd.lift(&ops, &mut map, h.one)? || dd.exhausted {
                return None;
            }
        }
    }
    for (id, &g) in ops.iter().enumerate().skip(2) {
        if let Op::Parity(x, y) | Op::And(x, y) = g {
            support[id] = support[x.unsigned_abs() as usize] | support[y.unsigned_abs() as usize];
        }
    }
    // A support mask proposes cuts only. Every proposed bit, including padded
    // bits, is proved equal under the range invariant before reuse.
    let mut cuts = vec![vec![]; n + 1];
    let mut seen = BTreeSet::new();
    for w in observed.into_iter().rev() {
        if w.len() < m || w.len() > n + 3 || !seen.insert(w.clone()) {
            continue;
        }
        let mask = w
            .iter()
            .fold(0u64, |v, l| v | support[l.unsigned_abs() as usize]);
        if mask == 0 {
            continue;
        }
        let end = n - mask.trailing_zeros() as usize;
        if mask == ((1u64 << end) - 1) << (n - end) {
            cuts[end].push(w);
        }
    }
    Target {
        ops: &ops,
        dividend: a,
        divisor: d,
        quotient,
        remainder,
        cuts,
    }
    .prove(deadline)
}
