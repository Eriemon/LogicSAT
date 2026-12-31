//! Boolean graph and fixed-width operations. A bit records when it is definitely
//! 1 and when it is definitely 0. Neither predicate holds for an unknown bit.
use crate::sat::{Clause, Formula, Lit};
use std::cell::RefCell;
use std::collections::HashMap;

pub const T: Lit = 1;
pub const F: Lit = -1;
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Bit {
    pub one: Lit,
    pub zero: Lit,
}
pub type Word = Vec<Bit>;
pub const ZERO: Bit = Bit { one: F, zero: T };
pub const ONE: Bit = Bit { one: T, zero: F };
pub const X: Bit = Bit { one: F, zero: F };

impl Bit {
    pub fn bool(l: Lit) -> Self {
        Self { one: l, zero: -l }
    }
    pub fn flip(self) -> Self {
        Self {
            one: self.zero,
            zero: self.one,
        }
    }
    pub fn known(self) -> bool {
        self.one == -self.zero
    }
}

pub fn number(v: u128, w: usize) -> Word {
    (0..w)
        .map(|i| {
            if i < 128 && v >> i & 1 != 0 {
                ONE
            } else {
                ZERO
            }
        })
        .collect()
}

pub fn integer(v: &[Bit]) -> Option<u128> {
    let mut x = 0;
    for (i, &b) in v.iter().enumerate() {
        if b == ONE && i < 128 {
            x |= 1u128 << i;
        } else if b != ZERO {
            return None;
        }
    }
    Some(x)
}

pub fn fit(mut v: Word, w: usize) -> Word {
    v.resize(w, ZERO);
    v
}

#[derive(Clone, Copy, Hash, Eq, PartialEq)]
pub(crate) enum Op {
    Input,
    And(Lit, Lit),
    Parity(Lit, Lit),
}

type Columns = Vec<Vec<Lit>>;

#[derive(Default)]
struct Graph {
    ops: Vec<Op>,
    intern: Vec<Lit>,
    interned: usize,
    valid: HashMap<Bit, Lit>,
    weights: HashMap<Word, Columns>,
    // An unset length bit rules out a hit. Collisions only cause a
    // full vector lookup, and can never authorize reuse.
    weight_lengths: u64,
    differences: HashMap<Word, (Word, Word)>,
    quotients: HashMap<(Word, u128), Word>,
    last_division: Option<(Word, Word, Word, Word)>,
    observed: Vec<Vec<Lit>>,
    // Exact equations for compressor outputs, in construction order.
    adders: Vec<(Lit, Lit, [Lit; 3])>,
    counters: HashMap<Lit, Vec<(Lit, Vec<Lit>)>>,
}

impl Graph {
    // Slot zero is empty. Gate ids start after both reserved input nodes.
    // The key stays in ops, so collisions never identify two operations.
    fn slot(&self, op: Op) -> usize {
        let (a, b, tag) = match op {
            Op::And(a, b) => (a, b, 0u32),
            Op::Parity(a, b) => (a, b, 1u32),
            Op::Input => unreachable!("inputs are never interned"),
        };
        let hash = (a as u32).wrapping_mul(0x9e3779b1)
            ^ (b as u32).wrapping_mul(0x85ebca77)
            ^ tag;
        let mask = self.intern.len() - 1;
        let mut slot = (hash ^ (hash >> 16)) as usize & mask;
        while self.intern[slot] != 0 && self.ops[self.intern[slot] as usize] != op {
            slot = (slot + 1) & mask;
        }
        slot
    }

    fn grow_index(&mut self) {
        let size = (self.intern.len() * 2).max(64);
        let old = std::mem::replace(&mut self.intern, vec![0; size]);
        // Every non-input node is interned. Walk the dense graph when
        // shorter; a graph dominated by inputs keeps the sparse traversal.
        if self.ops.len() <= old.len() {
            for (id, &op) in self.ops.iter().enumerate() {
                if !matches!(op, Op::Input) {
                    let slot = self.slot(op);
                    self.intern[slot] = id as Lit;
                }
            }
        } else {
            for id in old {
                if id != 0 {
                    let slot = self.slot(self.ops[id as usize]);
                    self.intern[slot] = id;
                }
            }
        }
    }
}

pub struct Logic {
    data: RefCell<Graph>,
    // Present only while recording operands from the original RTL.
    pub(crate) operands: Option<RefCell<Vec<(Word, Option<u128>, Lit)>>>,
    pub undef: bool,
    pub inspect: bool,
    pub synth: [bool; 2],
    pub formal_defined: bool,
    pub ignore_zero: bool,
    pub sat_arithmetic: bool,
    pub internal_cells: bool,
    pub abstract_cells: bool,
    pub domains: RefCell<Vec<Lit>>,
    // None denotes a free starting phase. Allocate it only on first use
    // so designs without $initstate retain the same variable numbering.
    pub initial_step: std::cell::Cell<Option<Bit>>,
    pub floating: RefCell<std::collections::BTreeSet<String>>,
    pub gold_x: bool,
    pub x_sensitive: std::cell::Cell<bool>,
    pub gate: std::cell::Cell<bool>,
}

impl Logic {
    pub fn new(undef: bool) -> Self {
        Self {
            data: RefCell::new(Graph {
                ops: vec![Op::Input; 2],
                ..Graph::default()
            }),
            undef,
            operands: None,
            gold_x: false,
            x_sensitive: std::cell::Cell::new(false),
            inspect: false,
            synth: [false; 2],
            formal_defined: false,
            ignore_zero: false,
            sat_arithmetic: false,
            internal_cells: false,
            abstract_cells: false,
            domains: RefCell::new(Vec::new()),
            initial_step: std::cell::Cell::new(Some(ONE)),
            floating: RefCell::new(std::collections::BTreeSet::new()),
            gate: std::cell::Cell::new(false),
        }
    }
    pub fn unknown(&self) -> Bit {
        if self.gold_x && self.gate.get() {
            Bit::bool(self.push(Op::Input))
        } else if self.undef {
            X
        } else {
            ZERO
        }
    }
    pub fn unknowns(&self, n: usize) -> Word {
        (0..n).map(|_| self.unknown()).collect()
    }
    pub fn initial_bit(&self) -> Bit {
        self.initial_step.get().unwrap_or_else(|| {
            let bit = Bit::bool(self.push(Op::Input));
            self.initial_step.set(Some(bit));
            bit
        })
    }
    pub fn formal_word(&self, n: usize) -> Word {
        if self.undef && !self.formal_defined {
            self.inputs_x(n)
        } else {
            self.inputs(n)
        }
    }
    pub fn inputs_x(&self, n: usize) -> Word {
        (0..n)
            .map(|_| {
                let v = self.push(Op::Input);
                let defined = self.push(Op::Input);
                Bit {
                    one: self.and(v, defined),
                    zero: self.and(-v, defined),
                }
            })
            .collect()
    }
    fn push(&self, op: Op) -> Lit {
        let mut d = self.data.borrow_mut();
        let lit = d.ops.len() as Lit;
        if op != Op::Input {
            if d.interned * 4 >= d.intern.len() * 3 {
                d.grow_index();
            }
            let slot = d.slot(op);
            if d.intern[slot] != 0 {
                return d.intern[slot];
            }
            d.intern[slot] = lit;
            d.interned += 1;
        }
        assert!(lit < 4_000_000, "logic node budget");
        d.ops.push(op);
        lit
    }
    // A fresh, uninterned scalar for one time frame.
    pub(crate) fn input_lit(&self) -> Lit {
        self.push(Op::Input)
    }
    pub fn inputs(&self, n: usize) -> Word {
        (0..n).map(|_| Bit::bool(self.push(Op::Input))).collect()
    }
    pub fn and(&self, a: Lit, b: Lit) -> Lit {
        if a == F || b == F || a == -b {
            return F;
        }
        if a == T || a == b {
            return b;
        }
        if b == T {
            return a;
        }
        self.push(Op::And(a.min(b), a.max(b)))
    }
    pub fn or(&self, a: Lit, b: Lit) -> Lit {
        -self.and(-a, -b)
    }
    pub fn xor(&self, a: Lit, b: Lit) -> Lit {
        if a == b {
            return F;
        }
        if a == -b {
            return T;
        }
        if a.abs() == 1 {
            return -a * b;
        }
        if b.abs() == 1 {
            return -b * a;
        }
        let (x, y) = (a.abs(), b.abs());
        if self.synth[usize::from(self.gate.get())] {
            // Generic two-input AND/inverter lowering for a synthesized side.
            return self.and(self.or(a, b), -self.and(a, b));
        }
        self.push(Op::Parity(x.min(y), x.max(y))) * a.signum() * b.signum()
    }
    pub fn any(&self, ls: impl IntoIterator<Item = Lit>) -> Lit {
        ls.into_iter().fold(F, |a, b| self.or(a, b))
    }
    pub fn all(&self, ls: impl IntoIterator<Item = Lit>) -> Lit {
        ls.into_iter().fold(T, |a, b| self.and(a, b))
    }
    pub(crate) fn select(&self, c: Bit, a: Lit, b: Lit) -> Lit {
        if a == b {
            return a;
        }
        self.or(
            self.or(self.and(c.one, a), self.and(c.zero, b)),
            if c.known() { F } else { self.and(a, b) },
        )
    }
    // The two rails are mutually exclusive. With a binary selector the
    // validity of a mux follows only the selected arm. Keep that expression
    // instead of rediscovering it through a wide data cone in SAT.
    pub fn defined(&self, bit: Bit) -> Lit {
        if bit.known() {
            return T;
        }
        if let Some(&l) = self.data.borrow().valid.get(&bit) {
            return l;
        }
        self.or(bit.one, bit.zero)
    }
    pub fn mux(&self, c: Bit, a: &[Bit], b: &[Bit]) -> Word {
        assert_eq!(a.len(), b.len());
        if c == ONE {
            return a.to_vec();
        }
        if c == ZERO {
            return b.to_vec();
        }
        a.iter().zip(b).map(|(&x, &y)| self.mux_bit(c, x, y)).collect()
    }
    #[inline]
    pub fn mux_bit(&self, c: Bit, x: Bit, y: Bit) -> Bit {
        if c == ONE { return x; }
        if c == ZERO { return y; }
        let one = self.select(c, x.one, y.one);
        if x.known() && y.known() && c.known() {
            Bit::bool(one)
        } else {
            let bit = Bit {
                one,
                zero: self.select(c, x.zero, y.zero),
            };
            // EQY wildcard mode keeps the original rails for matching
            // independent free bits on the implementation side.
            if self.undef && !self.gold_x && c.known() && !bit.known() && bit != X {
                let valid = self.select(c, self.defined(x), self.defined(y));
                if valid == T {
                    return Bit::bool(one);
                }
                if valid == F {
                    return X;
                }
                self.data.borrow_mut().valid.insert(bit, valid);
            }
            bit
        }
    }
    pub fn bit(&self, op: &str, a: Bit, b: Bit) -> Bit {
        match op {
            "&" => Bit {
                one: self.and(a.one, b.one),
                zero: self.or(a.zero, b.zero),
            },
            "|" => Bit {
                one: self.or(a.one, b.one),
                zero: self.and(a.zero, b.zero),
            },
            _ => {
                let x = self.xor(a.one, b.one);
                if op == "^"
                    && a.known()
                    && b.known()
                    && a.one.abs() > 1
                    && b.one.abs() > 1
                    && x.abs() > 1
                {
                    self.note_counter(a.one, b.one, x);
                }
                let valid = self.and(self.or(a.one, a.zero), self.or(b.one, b.zero));
                Bit {
                    one: self.and(valid, x),
                    zero: self.and(valid, -x),
                }
            }
        }
    }
    pub fn truth(&self, a: &[Bit]) -> Bit {
        Bit {
            one: self.any(a.iter().map(|b| b.one)),
            zero: self.all(a.iter().map(|b| b.zero)),
        }
    }
    // Compare only the changed part of two cones. Under a common enable,
    // (e & x) XOR (e & y) is e & (x XOR y). This also handles shared
    // inverted edges without treating any unproved signal as a cut.
    fn difference(&self, x: Lit, y: Lit) -> Lit {
        self.factor(x, y, &mut 64)
    }
    fn mux_arms(&self, left: Lit, right: Lit) -> Option<(Lit, Lit, Lit)> {
        if left >= -1 || right >= -1 {
            return None;
        }
        let graph = self.data.borrow();
        let (Op::And(m, n), Op::And(u, v)) =
            (graph.ops[(-left) as usize], graph.ops[(-right) as usize])
        else {
            return None;
        };
        for (s, t) in [(m, n), (n, m)] {
            for (ns, e) in [(u, v), (v, u)] {
                if s == -ns {
                    return Some(if s > 0 { (s, t, e) } else { (-s, e, t) });
                }
            }
        }
        None
    }

    // Peel exact "hold old Q" arms, preserving signed edges. Each nested
    // conditional update must be enabled for the inner data to be written.
    pub fn conditional_update(&self, mut data: Lit, q: Lit) -> Option<(Lit, Lit)> {
        let mut enable = T;
        let mut found = false;
        while data.abs() > 1 {
            let Op::And(a, b) = self.node(data.abs()) else {
                break;
            };
            let Some((s, t, e)) = self.mux_arms(a, b) else {
                break;
            };
            let (t, e) = (-data.signum() * t, -data.signum() * e);
            let (guard, next) = if e == q {
                (s, t)
            } else if t == q {
                (-s, e)
            } else {
                break;
            };
            enable = self.and(enable, guard);
            data = next;
            found = true;
        }
        found.then_some((enable, data))
    }

    fn factor(&self, mut x: Lit, mut y: Lit, budget: &mut usize) -> Lit {
        let mut guards = vec![];
        while x.abs() != y.abs() && x.abs() > 1 && y.abs() > 1 {
            let (a, b, c, d, parity) = {
                let graph = self.data.borrow();
                match (
                    graph.ops[x.unsigned_abs() as usize],
                    graph.ops[y.unsigned_abs() as usize],
                ) {
                    (Op::And(a, b), Op::And(c, d)) => (a, b, c, d, false),
                    (Op::Parity(a, b), Op::Parity(c, d)) => (a, b, c, d, true),
                    _ => break,
                }
            };
            let (common, left, right) = if a == c {
                (a, b, d)
            } else if a == d {
                (a, b, c)
            } else if b == c {
                (b, a, d)
            } else if b == d {
                (b, a, c)
            } else {
                // Both muxes have the same select, but both arms may
                // differ. Compare corresponding arms under their guards.
                if !parity && *budget > 0 {
                    if let (Some((s, t, e)), Some((s2, t2, e2))) =
                        (self.mux_arms(a, b), self.mux_arms(c, d))
                    {
                        if s == s2 {
                            *budget -= 1;
                            let on = self.factor(t, t2, budget);
                            let off = self.factor(e, e2, budget);
                            x = self.or(self.and(s, on), self.and(-s, off))
                                * x.signum()
                                * y.signum();
                            y = F;
                        }
                    }
                }
                break;
            };
            if parity {
                // (p ^ a) ^ (p ^ b) = a ^ b. Preserve both edge
                // polarities, including under an enclosing AND guard.
                x = left * x.signum();
                y = right * y.signum();
            } else {
                guards.push((common, x.signum() * y.signum()));
                x = left;
                y = right;
            }
        }
        let mut result = self.xor(x, y);
        for (enable, sign) in guards.into_iter().rev() {
            result = self.and(enable, result) * sign;
        }
        result
    }

    pub fn same(&self, a: &[Bit], b: &[Bit], wild: bool) -> Lit {
        assert_eq!(a.len(), b.len());
        self.all(a.iter().zip(b).map(|(x, y)| {
            if x.known() && y.known() {
                return -self.difference(x.one, y.one);
            }
            if wild && y.known() {
                return -self.or(self.and(x.one, y.zero), self.and(x.zero, y.one));
            }
            let eq = self.and(
                -self.difference(x.one, y.one),
                -self.difference(x.zero, y.zero),
            );
            if wild {
                self.or(eq, -self.or(x.one, x.zero))
            } else {
                eq
            }
        }))
    }

    // A column represents a sum of 0/1 terms of equal weight. Reassociation is
    // exact modulo 2^width. Never lift a truncated decomposition into a wider
    // result without an upper bound establishing that no carry was dropped.
    fn columns(&self, a: &[Bit], width: usize) -> Columns {
        let d = self.data.borrow();
        for len in (1..=a.len()).rev() {
            if d.weight_lengths & (1u64 << (len % 64)) == 0 {
                if a[len - 1] != ZERO {
                    break;
                }
                continue;
            }
            if let Some(cols) = d.weights.get(&a[..len]) {
                if width <= len
                    || (len < 128
                        && cols
                            .iter()
                            .enumerate()
                            .try_fold(0u128, |v, (i, c)| {
                                v.checked_add((c.len() as u128).checked_mul(1u128 << i)?)
                            })
                            .is_some_and(|v| v < (1u128 << len)))
                {
                    let mut result = cols[..width.min(cols.len())].to_vec();
                    for t in a.iter().take(width).skip(len) {
                        result.push(vec![t.one]);
                    }
                    result.resize_with(width, Vec::new);
                    return result;
                }
            }
            if a[len - 1] != ZERO {
                break;
            }
        }
        (0..width)
            .map(|i| {
                a.get(i)
                    .filter(|&&b| b != ZERO)
                    .map_or_else(Vec::new, |b| vec![b.one])
            })
            .collect()
    }

    // Recombine separated sum and carry outputs only when both weights match.
    // For bits x,y,z the parity plus twice the majority equals x+y+z.
    fn note_counter(&self, a: Lit, b: Lit, sum: Lit) {
        let mut candidates = vec![];
        for (x, z) in [(a, b), (b, a)] {
            let halves: Vec<_> = self
                .data
                .borrow()
                .counters
                .get(&x)
                .into_iter()
                .flatten()
                .filter(|(_, v)| v.len() == 2)
                .map(|(_, v)| (v[0], v[1]))
                .collect();
            for (l, r) in halves {
                let pairs = [self.and(l, r), self.and(l, z), self.and(r, z)];
                for h in 0..3 {
                    let c = self.or(pairs[h], self.or(pairs[(h + 1) % 3], pairs[(h + 2) % 3]));
                    candidates.push((c, vec![l, r, z]));
                }
                let c = self.or(pairs[0], self.and(x, z));
                candidates.push((c, vec![l, r, z]));
            }
        }
        candidates.push((self.and(a, b), vec![a, b]));
        let mut d = self.data.borrow_mut();
        let entries = d.counters.entry(sum).or_default();
        for c in candidates {
            if c.1.iter().all(|v| v.abs() < sum.abs()) && !entries.contains(&c) {
                entries.push(c);
            }
        }
    }

    fn expand_counters(&self, terms: &mut Columns) {
        let d = self.data.borrow();
        if d.counters.is_empty() {
            return;
        }
        let mut remaining = 8192usize;
        loop {
            let mut changed = false;
            for i in (0..terms.len()).rev() {
                for j in (0..terms[i].len()).rev() {
                    let Some(groups) = d.counters.get(&terms[i][j]) else {
                        continue;
                    };
                    for (carry, inputs) in groups {
                        if i + 1 < terms.len() && *carry != F {
                            let Some(k) = terms[i + 1].iter().position(|v| v == carry) else {
                                continue;
                            };
                            terms[i + 1].swap_remove(k);
                        }
                        terms[i].swap_remove(j);
                        terms[i].extend(inputs);
                        changed = true;
                        remaining -= 1;
                        if remaining == 0 {
                            return;
                        }
                        break;
                    }
                }
            }
            if !changed {
                return;
            }
        }
    }

    pub fn resize(&self, word: Word, width: usize) -> Word {
        if word.len() > width {
            self.low(&word, width)
        } else {
            fit(word, width)
        }
    }

    pub fn concatenate(&self, words: Vec<Word>) -> Word {
        let result: Word = words.iter().flatten().copied().collect();
        if result.len() > 128 || !result.iter().all(|v| v.known()) {
            return result;
        }
        let mut terms = Vec::with_capacity(result.len());
        for word in words {
            // Preserve the wider lookup: truncated decompositions must not
            // be lifted without proving that a carry cannot have been lost.
            let width = result.len() - terms.len();
            terms.extend(self.columns(&word, width).into_iter().take(word.len()));
        }
        self.remember(&result, terms);
        result
    }

    fn remember(&self, out: &Word, terms: Columns) {
        if terms.iter().map(Vec::len).sum::<usize>() <= 8192 && out.iter().any(|b| b.one.abs() > 1)
        {
            let mut d = self.data.borrow_mut();
            if d.weights.len() < 32768 {
                d.weight_lengths |= 1u64 << (out.len() % 64);
                d.weights
                    .entry(out.clone())
                    .or_insert(terms);
            }
        }
    }

    pub fn low(&self, a: &Word, w: usize) -> Word {
        let result = a[..w].to_vec();
        if a.iter().all(|b| b.known()) {
            let terms = self.columns(a, w);
            self.remember(&result, terms);
        }
        result
    }

    fn compress(&self, mut terms: Columns) -> Word {
        self.expand_counters(&mut terms);
        // Equal addends carry into the next weight. This also normalizes
        // constant-multiply chains modulo the retained output width.
        for index in 0..terms.len() {
            let (done, higher) = terms.split_at_mut(index + 1);
            let col = &mut done[index];
            col.sort_unstable();
            let mut i = 0;
            let mut kept = 0;
            while i < col.len() {
                if i + 1 < col.len() && col[i] == col[i + 1] {
                    if let Some(next) = higher.first_mut() {
                        next.push(col[i]);
                    }
                    i += 2;
                } else {
                    col[kept] = col[i];
                    kept += 1;
                    i += 1;
                }
            }
            col.truncate(kept);
        }
        let mut carry = Vec::new();
        let mut work = Vec::new();
        let mut out = Vec::with_capacity(terms.len());
        for col in &mut terms {
            // The low-to-high pass sorted this column after all incoming
            // duplicate carries. Both compaction and retain preserve order.
            col.retain(|&l| l != F);
            // The previous column drained work, including its final sum bit.
            std::mem::swap(&mut work, &mut carry);
            let merge = !work.is_empty();
            work.extend_from_slice(col);
            if merge {
                work.sort_unstable();
            }
            while work.len() >= 2 {
                let x = work.pop().unwrap();
                let y = work.pop().unwrap();
                let z = work.pop().unwrap_or(F);
                let p = self.xor(x, y);
                let high = self.or(self.and(x, y), self.and(p, z));
                if high != F {
                    carry.push(high);
                }
                let low = self.xor(p, z);
                if [x, y, z].iter().all(|l| l.abs() < low.abs()) {
                    self.data.borrow_mut().adders.push((low, high, [x, y, z]));
                }
                work.push(low);
            }
            out.push(Bit::bool(work.pop().unwrap_or(F)));
        }
        self.remember(&out, terms);
        out
    }

    fn minus(&self, a: &[Bit], b: &[Bit]) -> (Word, Lit) {
        let mut carry = T;
        let mut out = Vec::with_capacity(a.len());
        for (x, y) in a.iter().zip(b) {
            let u = x.one;
            let v = -y.one;
            let p = self.xor(u, v);
            out.push(Bit::bool(self.xor(p, carry)));
            carry = self.or(self.and(u, v), self.and(carry, p));
        }
        (out, carry)
    }

    // Unsigned constant product, keeping exactly the requested low bits.
    fn scale(&self, x: &[Bit], mut factor: u128, width: usize) -> Word {
        if factor == 0 {
            return vec![ZERO; width];
        }
        if factor.is_power_of_two() {
            let shift = (factor.trailing_zeros() as usize).min(width);
            let count = x.len().min(width - shift);
            let mut result = vec![ZERO; width];
            result[shift..shift + count].copy_from_slice(&x[..count]);
            return result;
        }
        // Compose exact column identities at the same modulus. A widened
        // reciprocal product must use the actual, already truncated bits.
        // With no weight identity in the graph, input column i is
        // just bit i. Avoid allocating a one-element vector for each bit.
        let source = if x.len() == width && !self.data.borrow().weights.is_empty() {
            let cols = self.columns(x, width);
            (cols.iter().map(Vec::len).sum::<usize>() * factor.count_ones() as usize <= 65536)
                .then_some(cols)
        } else {
            None
        };
        let mut terms = vec![vec![]; width];
        while factor != 0 {
            let offset = factor.trailing_zeros() as usize;
            if offset >= width {
                break;
            }
            if let Some(cols) = &source {
                for (dest, col) in terms[offset..].iter_mut().zip(cols) {
                    dest.extend(col.iter().copied().filter(|&l| l != F));
                }
            } else {
                for (dest, b) in terms[offset..].iter_mut().zip(x) {
                    if b.one != F {
                        dest.push(b.one);
                    }
                }
            }
            factor &= factor - 1;
        }
        self.compress(terms)
    }

    fn divide_constant(&self, a: &Word, d: u128, remainder: bool) -> Word {
        let w = a.len();
        if d.is_power_of_two() {
            let n = d.trailing_zeros() as usize;
            return if remainder {
                fit(a[..n.min(w)].to_vec(), w)
            } else {
                shift(a, n, false)
            };
        }
        // s = w + ceil(log2 d), m = ceil(2^s/d). For x < 2^w,
        // 0 <= x*m/2^s - x/d < 1/d, so flooring the two agrees.
        let key = (a.clone(), d);
        let cached = self.data.borrow().quotients.get(&key).cloned();
        let q = cached.unwrap_or_else(|| {
            let s = w + (u128::BITS - (d - 1).leading_zeros()) as usize;
            let limit = if s == 128 {
                u128::MAX
            } else {
                (1u128 << s) - 1
            };
            let multiplier = limit / d + 1;
            let full = self.scale(a, multiplier, s + w);
            let quotient = full[s..s + w].to_vec();
            let mut g = self.data.borrow_mut();
            if g.quotients.len() < 1024 {
                g.quotients.insert(key, quotient.clone());
            }
            quotient
        });
        if remainder {
            self.minus(a, &self.scale(&q, d, w)).0
        } else {
            q
        }
    }

    // The SAT pass truncates towards zero. Taking magnitudes at the
    // original width also covers MIN / -1 with two's-complement wrap.
    pub fn signed_divide(&self, op: &str, a: Word, b: Word) -> Word {
        let sign_a = a[a.len() - 1];
        let sign_b = b[b.len() - 1];
        let signed = |x: &Word, s: Bit| {
            let negative = self.binary("-", vec![ZERO; x.len()], x.clone());
            self.mux(s, &negative, x)
        };
        let magnitude = self.binary(op, signed(&a, sign_a), signed(&b, sign_b));
        let sign = if op == "%" {
            sign_a
        } else {
            self.bit("^", sign_a, sign_b)
        };
        signed(&magnitude, sign)
    }

    fn division_by_zero(&self, op: &str, dividend: &Word) -> Word {
        if self.sat_arithmetic && !self.undef {
            if op == "%" {
                dividend.clone()
            } else {
                vec![ONE; dividend.len()]
            }
        } else {
            self.unknowns(dividend.len())
        }
    }

    pub fn binary(&self, op: &str, a: Word, b: Word) -> Word {
        if self.ignore_zero && matches!(op, "/" | "%") {
            self.domains.borrow_mut().push(self.truth(&b).one);
        }
        let w = a.len();
        if w <= 128 && b.len() <= 128 {
            if let (Some(x), Some(y)) = (integer(&a), integer(&b)) {
                let v = match op {
                    "+" => x.wrapping_add(y),
                    "-" => x.wrapping_sub(y),
                    "*" => x.wrapping_mul(y),
                    "/" if y != 0 => x / y,
                    "%" if y != 0 => x % y,
                    "<<" | "<<<" => x.checked_shl(y.min(128) as u32).unwrap_or(0),
                    ">>" | ">>>" => x.checked_shr(y.min(128) as u32).unwrap_or(0),
                    "&" => x & y,
                    "|" => x | y,
                    "^" => x ^ y,
                    "^~" | "~^" => !(x ^ y),
                    "==" | "===" => return number((x == y) as u128, 1),
                    "!=" | "!==" => return number((x != y) as u128, 1),
                    "<" => return number((x < y) as u128, 1),
                    ">" => return number((x > y) as u128, 1),
                    "<=" => return number((x <= y) as u128, 1),
                    ">=" => return number((x >= y) as u128, 1),
                    "&&" => return number((x != 0 && y != 0) as u128, 1),
                    "||" => return number((x != 0 || y != 0) as u128, 1),
                    "/" | "%" => return self.division_by_zero(op, &a),
                    _ => unreachable!(),
                };
                return number(v, w);
            }
        }
        if matches!(op, "&&" | "||") {
            return vec![self.bit(&op[..1], self.truth(&a), self.truth(&b))];
        }
        if matches!(op, "<<" | ">>" | ">>>" | "<<<") {
            let left = op.starts_with('<');
            if let Some(s) = integer(&b) {
                let k = s.min(w as u128) as usize;
                if left && a.iter().all(|b| b.known()) {
                    let mut cols = self.columns(&a, w - k);
                    cols.splice(0..0, vec![Vec::new(); k]);
                    return self.compress(cols);
                }
                return shift(&a, k, left);
            }
            let mut out = a;
            let mut next = Vec::with_capacity(w);
            for (i, &c) in b.iter().enumerate() {
                if c == ZERO {
                    continue;
                }
                // Keep the original ascending bit-construction order.
                let k = 1usize.checked_shl(i as u32).unwrap_or(w).min(w);
                next.clear();
                for (j, &old) in out.iter().enumerate() {
                    let moved = if left {
                        if j < k { ZERO } else { out[j-k] }
                    } else if j < w-k {
                        out[j+k]
                    } else {
                        ZERO
                    };
                    next.push(self.mux_bit(c, moved, old));
                }
                std::mem::swap(&mut next, &mut out);
            }
            return out;
        }
        assert_eq!(w, b.len());
        match op {
            "&" | "|" | "^" | "~^" | "^~" => {
                return a
                    .iter()
                    .zip(&b)
                    .map(|(&x, &y)| {
                        let r = self.bit(op, x, y);
                        if op.len() > 1 {
                            r.flip()
                        } else {
                            r
                        }
                    })
                    .collect()
            }
            "===" | "!==" => {
                let eq = self.same(&a, &b, false);
                return vec![Bit::bool(if op == "===" { eq } else { -eq })];
            }
            "==" | "!=" => {
                let neq = self.truth(&self.binary("^", a, b));
                return vec![if op == "==" { neq.flip() } else { neq }];
            }
            _ => {}
        }
        let known = self.all(a.iter().chain(&b).map(|v| self.defined(*v)));
        if let Some(table) = &self.operands {
            if matches!(op, "/" | "%" | "*") && (16..=64).contains(&w) {
                let mut seen = table.borrow_mut();
                let mut record = |word: &Word, divisor: Option<u128>| {
                    if seen.len() < 32 && !seen.iter().any(|(v, d, _)| *d == divisor && v == word) {
                        seen.push((word.clone(), divisor, known));
                    }
                };
                // None denotes an operand of a variable product or quotient.
                // Only record two-state words for unconditional substitution.
                if let Some(k) = integer(&b) {
                    if op != "*" && k > 1 && !k.is_power_of_two() {
                        record(&a, Some(k));
                    }
                } else if known == T && integer(&a).is_none() {
                    record(&a, None);
                    record(&b, None);
                }
            }
        }
        if known == T {
            if matches!(op, "/" | "%") {
                if let Some(d) = integer(&b).filter(|&d| d != 0 && (d.is_power_of_two() || w <= 64))
                {
                    return self.divide_constant(&a, d, op == "%");
                }
            } else if op == "*" {
                if let Some(factor) = integer(&b) {
                    return self.scale(&a, factor, w);
                }
                if let Some(factor) = integer(&a) {
                    return self.scale(&b, factor, w);
                }
            }
        }
        let arith = match op {
            "+" => {
                // Move a subtrahend across addition only when the complete
                // fixed-width difference survived, modulo the very same word.
                let difference = if known == T {
                    let g = self.data.borrow();
                    g.differences
                        .get(&a)
                        .filter(|(lhs, _)| lhs.iter().any(|&b| b != ZERO))
                        .map(|pair| (pair.clone(), &b))
                        .or_else(|| {
                            g.differences
                                .get(&b)
                                .filter(|(lhs, _)| lhs.iter().any(|&b| b != ZERO))
                                .map(|pair| (pair.clone(), &a))
                        })
                } else {
                    None
                };
                if let Some(((lhs, rhs), increment)) = difference {
                    let mut terms = self.columns(&lhs, w);
                    for (column, extra) in terms.iter_mut().zip(self.columns(increment, w)) {
                        column.extend(extra);
                    }
                    let total = self.compress(terms);
                    return self.minus(&total, &rhs).0;
                }
                let mut sums = self.columns(&a, w);
                for (c, t) in sums.iter_mut().zip(self.columns(&b, w)) {
                    c.extend(t);
                }
                self.compress(sums)
            }
            "-" => {
                let mut sums = self.columns(&a, w);
                let mut cancel = true;
                for (col, want) in sums.iter_mut().zip(self.columns(&b, w)) {
                    for t in want {
                        if t == F {
                            continue;
                        }
                        if let Some(k) = col.iter().position(|&x| x == t) {
                            col.swap_remove(k);
                        } else {
                            cancel = false;
                            break;
                        }
                    }
                    if !cancel {
                        break;
                    }
                }
                if cancel {
                    self.compress(sums)
                } else {
                    // -(x-y) = y + (-x) modulo this very same width.
                    let inner = if a.iter().all(|v| *v == ZERO) && known == T {
                        self.data.borrow().differences.get(&b).cloned()
                    } else {
                        None
                    };
                    if let Some((x, y)) = inner {
                        let neg = self.minus(&a, &x).0;
                        self.binary("+", y, neg)
                    } else {
                        let v = self.minus(&a, &b).0;
                        if known == T && self.data.borrow().differences.len() < 2048 {
                            self.data
                                .borrow_mut()
                                .differences
                                .insert(v.clone(), (a.clone(), b.clone()));
                        }
                        v
                    }
                }
            }
            "*" => {
                let mut sums = vec![vec![]; w];
                let mut aa = self.columns(&a, w);
                let mut bb = self.columns(&b, w);
                if aa.iter().map(Vec::len).sum::<usize>() * bb.iter().map(Vec::len).sum::<usize>()
                    > 65536
                {
                    aa = a.iter().map(|b| vec![b.one]).collect();
                    bb = b.iter().map(|b| vec![b.one]).collect();
                }
                for (i, xs) in aa.iter().enumerate() {
                    for (j, ys) in bb.iter().take(w - i).enumerate() {
                        for &x in xs {
                            for &y in ys {
                                let term = self.and(x, y);
                                if term != F {
                                    sums[i + j].push(term);
                                }
                            }
                        }
                    }
                }
                self.compress(sums)
            }
            "<" | ">" | "<=" | ">=" => {
                let ge = if matches!(op, "<" | ">=") {
                    self.minus(&a, &b).1
                } else {
                    self.minus(&b, &a).1
                };
                vec![Bit::bool(if op.len() == 1 { -ge } else { ge })]
            }
            "/" | "%" => {
                // Division and remainder use the same restoring network.
                // Cache raw rails only. The zero-divisor arm below must still
                // allocate fresh unknowns when the active semantics require it.
                let previous = self.data.borrow().last_division.as_ref()
                    .filter(|(x, y, _, _)| x == &a && y == &b)
                    .map(|(_, _, q, r)| if op == "/" { q.clone() } else { r.clone() });
                let value = if let Some(word) = previous {
                    word
                } else {
                    let mut divisor = b.clone();
                    divisor.push(ZERO);
                    let mut r = vec![ZERO; w + 1];
                    let mut q = vec![ZERO; w];
                    for i in (0..w).rev() {
                        r.rotate_right(1);
                        r[0] = a[i];
                        let (sub, ge) = self.minus(&r, &divisor);
                        q[i] = Bit::bool(ge);
                        r = self.mux(q[i], &sub, &r);
                        self.observe(&r);
                    }
                    r.pop();
                    if known == T {
                        self.data.borrow_mut().last_division =
                            Some((a.clone(), b.clone(), q.clone(), r.clone()));
                    }
                    if op == "/" { q } else { r }
                };
                return self.mux(
                    Bit::bool(self.and(known, self.truth(&b).one)),
                    &value,
                    &self.division_by_zero(op, &a),
                );
            }
            _ => unreachable!("unchecked binary operator"),
        };
        if known == T {
            arith
        } else {
            // Relational operators produce one bit even for wide operands.
            self.mux(Bit::bool(known), &arith, &vec![X; arith.len()])
        }
    }

    // Compare weighted outputs modulo 2^width. Each rewrite is the exact
    // integer identity low = x+y+z-2*high. Coefficients, including constant
    // contributions of complemented edges, must cancel for every literal.
    pub fn balanced(&self, x: &Word, y: &Word) -> bool {
        if x.len() != y.len() || x.len() > 127 || !x.iter().chain(y).all(|b| b.known()) {
            return false;
        }
        let mask = (1u128 << x.len()) - 1;
        let mut weights = HashMap::<Lit, u128>::new();
        let add = |w: &mut HashMap<Lit, u128>, k: Lit, value: u128| {
            let coefficient = if k < 0 {
                let term = w.entry(T).or_default();
                *term = term.wrapping_add(value) & mask;
                value.wrapping_neg()
            } else {
                value
            };
            let term = w.entry(k.abs()).or_default();
            *term = term.wrapping_add(coefficient) & mask;
        };
        for (i, (a, b)) in x.iter().zip(y).enumerate() {
            add(&mut weights, a.one, 1u128 << i);
            add(&mut weights, b.one, (1u128 << i).wrapping_neg());
        }
        let d = self.data.borrow();
        for &(sum, carry, inputs) in d.adders.iter().rev() {
            let Some(mut c) = weights.remove(&sum.abs()) else {
                continue;
            };
            if c == 0 {
                continue;
            }
            if sum < 0 {
                add(&mut weights, T, c);
                c = c.wrapping_neg();
            }
            for k in inputs {
                add(&mut weights, k, c);
            }
            add(&mut weights, carry, c.wrapping_mul(2).wrapping_neg());
        }
        weights.values().all(|&v| v == 0)
    }

    // Substitution rebuilds nodes in the affected cones. A reference to
    // a pending wire on its own DFS stack is a combinational cycle.
    pub fn resolve_feedback(
        &self,
        links: &HashMap<Lit, Lit>,
        rails: &[(Lit, Lit)],
    ) -> Result<Vec<Lit>, String> {
        match self.resolve(links) {
            Err(e) if e == "cyclic combinational dependency" => {
                let solved = crate::feedback::close(self, links, rails)?;
                self.resolve(&solved)
            }
            result => result,
        }
    }

    pub fn resolve(&self, links: &HashMap<Lit, Lit>) -> Result<Vec<Lit>, String> {
        let ops = self.data.borrow().ops.clone();
        let mut images = vec![0; ops.len()];
        let mut active = vec![false; ops.len()];
        images[1] = T;
        for root in 2..ops.len() {
            if images[root] != 0 {
                continue;
            }
            let mut work = vec![(root, false)];
            while let Some((i, exit)) = work.pop() {
                if images[i] != 0 {
                    continue;
                }
                let alias = links.get(&(i as Lit)).copied();
                if exit {
                    let at = |l: Lit| images[l.unsigned_abs() as usize] * l.signum();
                    let image = if let Some(v) = alias {
                        at(v)
                    } else {
                        match ops[i] {
                            Op::And(a, b) => self.and(at(a), at(b)),
                            Op::Parity(a, b) => self.xor(at(a), at(b)),
                            Op::Input => i as Lit,
                        }
                    };
                    if image == 0 {
                        return Err("unresolved combinational driver".into());
                    }
                    images[i] = image;
                    active[i] = false;
                } else {
                    if active[i] {
                        return Err("cyclic combinational dependency".into());
                    }
                    active[i] = true;
                    work.push((i, true));
                    if let Some(v) = alias {
                        work.push((v.unsigned_abs() as usize, false));
                    } else if let Op::And(a, b) | Op::Parity(a, b) = ops[i] {
                        work.push((a.unsigned_abs() as usize, false));
                        work.push((b.unsigned_abs() as usize, false));
                    }
                }
            }
        }
        Ok(images)
    }
    pub fn observe(&self, w: &Word) {
        if (3..=129).contains(&w.len()) && w.iter().all(|b| b.one != 0 && b.known()) {
            let mut d = self.data.borrow_mut();
            if d.observed.len() < 32768 {
                d.observed.push(w.iter().map(|b| b.one).collect());
            }
        }
    }
    pub fn node(&self, id: Lit) -> Op {
        self.data.borrow().ops[id as usize]
    }
    pub fn snapshot(&self) -> (Vec<Op>, Vec<Vec<Lit>>) {
        let d = self.data.borrow();
        (d.ops.clone(), d.observed.clone())
    }

    // A cheap witness can avoid expensive proof attempts. The caller still
    // runs the normal model and CNF checks before reporting a difference.
    pub fn corner_difference(&self, goal: Lit) -> bool {
        let n = self.data.borrow().ops.len();
        [false, true]
            .into_iter()
            .any(|fill| self.replay(&mut vec![fill; n], &[goal]).is_ok())
    }

    // Each bit position of a machine word represents one assignment. Use
    // this exact proof only when the entire input space fits the work bound.
    pub fn exhaustive_false(&self, goal: Lit) -> Option<usize> {
        let graph = self.data.borrow();
        if goal.abs() == 1 || graph.ops.len() > 32768 {
            return None;
        }
        let mut active = vec![false; graph.ops.len()];
        active[goal.unsigned_abs() as usize] = true;
        let mut count = 0;
        for i in (2..graph.ops.len()).rev() {
            if !active[i] {
                continue;
            }
            match graph.ops[i] {
                Op::Input => {
                    count += 1;
                    if count > 18 {
                        return None;
                    }
                }
                Op::And(x, y) | Op::Parity(x, y) => {
                    active[x.unsigned_abs() as usize] = true;
                    active[y.unsigned_abs() as usize] = true;
                }
            }
        }
        let rows = 1usize << count;
        let live: Vec<_> = (2..active.len()).filter(|&i| active[i]).collect();
        if rows.div_ceil(64) * live.len() > 12_000_000 {
            return None;
        }
        let mut bits = vec![0u64; graph.ops.len()];
        bits[1] = u64::MAX;
        let read = |l: Lit, v: &[u64]| {
            let value = v[l.unsigned_abs() as usize];
            if l > 0 {
                value
            } else {
                !value
            }
        };
        for base in (0..rows).step_by(64) {
            let mut variable = 0;
            for &i in &live {
                bits[i] = match graph.ops[i] {
                    Op::Input => {
                        let v = if variable < 6 {
                            [
                                0xaaaaaaaaaaaaaaaa,
                                0xcccccccccccccccc,
                                0xf0f0f0f0f0f0f0f0,
                                0xff00ff00ff00ff00,
                                0xffff0000ffff0000,
                                0xffffffff00000000,
                            ][variable]
                        } else if (base >> variable) & 1 != 0 {
                            u64::MAX
                        } else {
                            0
                        };
                        variable += 1;
                        v
                    }
                    Op::And(a, b) => read(a, &bits) & read(b, &bits),
                    Op::Parity(a, b) => read(a, &bits) ^ read(b, &bits),
                };
            }
            if read(goal, &bits) != 0 {
                return None;
            }
        }
        Some(rows)
    }

    // Check a complete Shannon split. Rebuild only the active cone in a
    // fresh graph so a failed restriction cannot constrain the next one.
    pub fn cofactor_proof<'a>(
        &self,
        goal: Lit,
        buses: impl Iterator<Item = &'a Word>,
        nested: bool,
    ) -> Option<usize> {
        let graph = self.data.borrow();
        if goal.abs() <= 1 || graph.ops.len() > 65536 {
            return None;
        }
        let mut uses = vec![0usize; graph.ops.len()];
        uses[goal.unsigned_abs() as usize] = 1;
        for i in (2..uses.len()).rev() {
            if uses[i] == 0 {
                continue;
            }
            if let Op::And(x, y) | Op::Parity(x, y) = graph.ops[i] {
                uses[x.unsigned_abs() as usize] += 1;
                uses[y.unsigned_abs() as usize] += 1;
            }
        }
        let active: Vec<_> = (2..uses.len()).filter(|&i| uses[i] != 0).collect();
        // Only input, AND and parity nodes enter this Boolean scratch graph.
        // Preserve allocations across assignments, never the node identities.
        let mut g = Logic::new(false);
        let mut map = vec![0; graph.ops.len()];
        let mut restricted = |mut work: Vec<Lit>, split: bool| {
            let storage = g.data.get_mut();
            storage.ops.truncate(2);
            storage.intern.fill(0);
            storage.interned = 0;
            map.fill(0);
            map[1] = T;
            while let Some(l) = work.pop() {
                let i = l.unsigned_abs() as usize;
                if map[i] != 0 {
                    if map[i] != l.signum() {
                        return true;
                    }
                    continue;
                }
                map[i] = l.signum();
                // Only a true AND forces both inputs. A false AND leaves
                // them unrestricted, an overapproximation safe for UNSAT.
                if l > 0 {
                    if let Op::And(x, y) = graph.ops[i] {
                        work.extend([x, y]);
                    }
                }
            }
            for &i in &active {
                if map[i] != 0 {
                    continue;
                }
                let at = |l: Lit| map[l.unsigned_abs() as usize] * l.signum();
                map[i] = match graph.ops[i] {
                    Op::Input => g.push(Op::Input),
                    Op::And(a, b) => g.and(at(a), at(b)),
                    Op::Parity(a, b) => g.xor(at(a), at(b)),
                };
            }
            let residual = map[goal.unsigned_abs() as usize] * goal.signum();
            if split
                && residual.abs() > 1
                && g.cofactor_proof(residual, std::iter::empty(), false)
                    .is_some()
            {
                return true;
            }
            residual == F
                || (residual.abs() > 1
                    && g.data.borrow().ops.len() < 1024
                    && g.data.borrow().ops.len() * 4 < graph.ops.len()
                    && crate::diagram::constant(&g, residual, &std::collections::BTreeSet::new())
                        == Some(false))
        };
        let mut selectors = buses
            .filter(|b| {
                !b.is_empty()
                    && b.len() <= 4
                    && b.iter().all(|v| {
                        v.known() && v.one > 1 && matches!(graph.ops[v.one as usize], Op::Input)
                    })
            })
            .collect::<Vec<_>>();
        selectors.sort_by_key(|b| b.len());
        for bus in selectors.into_iter().take(4) {
            let count = 1usize << bus.len();
            if (0..count).all(|value| {
                restricted(
                    bus.iter()
                        .enumerate()
                        .map(|(i, bit)| {
                            if value & (1 << i) != 0 {
                                bit.one
                            } else {
                                bit.zero
                            }
                        })
                        .collect(),
                    nested,
                )
            }) {
                return Some(count);
            }
        }
        let mut decodes: Vec<_> = active
            .iter()
            .copied()
            .filter(|&i| uses[i] >= 4 && matches!(graph.ops[i], Op::And(..)))
            .collect();
        decodes.sort_by_key(|&i| std::cmp::Reverse(uses[i]));
        for i in decodes.into_iter().take(6) {
            if restricted(vec![-(i as Lit)], false) && restricted(vec![i as Lit], false) {
                return Some(2);
            }
        }
        None
    }

    pub fn cone_intersects(&self, root: &Word, cut: &Word) -> bool {
        let targets: std::collections::HashSet<_> = cut
            .iter()
            .flat_map(|b| [b.one.abs(), b.zero.abs()])
            .filter(|l| *l > 1)
            .collect();
        let mut todo: Vec<_> = root
            .iter()
            .flat_map(|b| [b.one.abs(), b.zero.abs()])
            .collect();
        let graph = self.data.borrow();
        let mut seen = std::collections::HashSet::new();
        while let Some(l) = todo.pop() {
            if targets.contains(&l) {
                return true;
            }
            if l < 2 || !seen.insert(l) {
                continue;
            }
            match graph.ops[l as usize] {
                Op::Input => {}
                Op::And(x, y) | Op::Parity(x, y) => todo.extend([x.abs(), y.abs()]),
            }
        }
        false
    }

    pub fn support(&self, word: &Word) -> std::collections::BTreeSet<Lit> {
        let mut inputs = std::collections::BTreeSet::new();
        let mut work: Vec<_> = word
            .iter()
            .flat_map(|b| [b.one.abs(), b.zero.abs()])
            .collect();
        let mut marked = std::collections::HashSet::new();
        let d = self.data.borrow();
        while let Some(id) = work.pop() {
            if id < 2 || !marked.insert(id) {
                continue;
            }
            match d.ops[id as usize] {
                Op::Input => {
                    inputs.insert(id);
                }
                Op::And(a, b) | Op::Parity(a, b) => work.extend([a.abs(), b.abs()]),
            }
        }
        inputs
    }

    pub fn formula(&self, goals: &[Lit]) -> (usize, Formula) {
        self.with_projections(goals, &[])
    }
    pub fn with_projections(&self, goals: &[Lit], project: &[Lit]) -> (usize, Formula) {
        self.cut_formula(goals, project, &std::collections::BTreeSet::new())
    }

    /// Borrow only the immutable gate slice during a parallel projection.
    /// The owning graph stays on its original thread.
    pub(crate) fn operations(&self) -> std::cell::Ref<'_, [Op]> {
        std::cell::Ref::map(self.data.borrow(), |g| g.ops.as_slice())
    }

    pub fn cut_formula(
        &self,
        goals: &[Lit],
        project: &[Lit],
        cut: &std::collections::BTreeSet<Lit>,
    ) -> (usize, Formula) {
        Self::encode(&self.operations(), goals, project, cut)
    }

    pub(crate) fn encode(
        ops: &[Op],
        goals: &[Lit],
        project: &[Lit],
        cut: &std::collections::BTreeSet<Lit>,
    ) -> (usize, Formula) {
        let mut rows = vec![];
        Self::emit_cnf(ops, goals, project, cut, |clause| {
            rows.push(clause.to_vec())
        });
        (ops.len() - 1, rows)
    }

    // Use exactly the same gate traversal and clause ordering for exported
    // DIMACS, ordinary solvers and direct dense projections.
    pub(crate) fn emit_cnf(
        ops: &[Op],
        goals: &[Lit],
        project: &[Lit],
        cut: &std::collections::BTreeSet<Lit>,
        mut emit: impl FnMut(&[Lit]),
    ) {
        let _span = crate::profile::start(crate::profile::Stage::Cnf);
        // Every operation references smaller node IDs. Pop the highest
        // live bit first to keep clause order and skip entire unused words.
        let mut active = vec![0u64; ops.len().div_ceil(64)];
        emit(&[T]);
        let mark = |bits: &mut [u64], v: Lit| {
            let i = v.unsigned_abs() as usize;
            bits[i >> 6] |= 1u64 << (i & 63);
        };
        for &l in project {
            mark(&mut active, l);
        }
        for &l in goals {
            mark(&mut active, l);
            emit(&[l]);
        }
        for word in (0..active.len()).rev() {
            while active[word] != 0 {
                let bit = 63 - active[word].leading_zeros() as usize;
                active[word] ^= 1u64 << bit;
                let i = (word << 6) + bit;
                let y = i as Lit;
                if i < 2 || cut.contains(&y) {
                    continue;
                }
                let (a, b) = match ops[i] {
                    Op::Input => continue,
                    Op::And(a, b) => {
                        emit(&[-y, a]);
                        emit(&[-y, b]);
                        emit(&[y, -a, -b]);
                        (a, b)
                    }
                    Op::Parity(a, b) => {
                        emit(&[-y, a, b]);
                        emit(&[-y, -a, -b]);
                        emit(&[y, a, -b]);
                        emit(&[y, -a, b]);
                        (a, b)
                    }
                };
                mark(&mut active, a);
                mark(&mut active, b);
            }
        }
    }

    // Compile the exact fan-in once for a fixed set of projection queries.
    // Keep original node numbers so every sibling can use the replayed model.
    pub fn replay_cone(&self, roots: impl IntoIterator<Item = Lit>) -> Vec<(usize, Op)> {
        Self::replay_plan(&self.operations(), roots)
    }
    pub(crate) fn replay_plan(
        ops: &[Op],
        roots: impl IntoIterator<Item = Lit>,
    ) -> Vec<(usize, Op)> {
        let mut active = vec![false; ops.len()];
        for root in roots {
            active[root.unsigned_abs() as usize] = true;
        }
        let mut order = vec![];
        for i in (2..ops.len()).rev() {
            if !active[i] {
                continue;
            }
            if let Op::And(x, y) | Op::Parity(x, y) = ops[i] {
                active[x.unsigned_abs() as usize] = true;
                active[y.unsigned_abs() as usize] = true;
                order.push((i, ops[i]));
            }
        }
        order.reverse();
        order
    }

    // Evaluate all nodes again from primary assignments, including signals
    // outside the cone selected by the CNF exporter.
    pub fn replay(&self, model: &mut [bool], goals: &[Lit]) -> Result<(), String> {
        Self::replay_ops(
            self.data.borrow().ops.iter().copied().enumerate().skip(2),
            model,
            goals,
        )
    }

    pub fn replay_ops(
        ops: impl IntoIterator<Item = (usize, Op)>,
        model: &mut [bool],
        goals: &[Lit],
    ) -> Result<(), String> {
        let _span = crate::profile::start(crate::profile::Stage::ModelReplay);
        use crate::sat::holds;
        model[1] = true;
        for (i, op) in ops {
            model[i] = match op {
                Op::Input => continue,
                Op::And(a, b) => holds(model, a) && holds(model, b),
                Op::Parity(a, b) => holds(model, a) ^ holds(model, b),
            };
        }
        if goals.iter().all(|&l| holds(model, l)) {
            Ok(())
        } else {
            Err("assignment failed logic replay".into())
        }
    }
}

fn shift(a: &[Bit], k: usize, left: bool) -> Word {
    (0..a.len())
        .map(|i| {
            if left {
                i.checked_sub(k)
            } else {
                i.checked_add(k)
            }
            .and_then(|j| a.get(j))
            .copied()
            .unwrap_or(ZERO)
        })
        .collect()
}

pub fn show(bits: &[Bit], model: &[bool]) -> String {
    use crate::sat::holds;
    bits.iter()
        .rev()
        .map(|b| {
            if holds(model, b.one) {
                '1'
            } else if holds(model, b.zero) {
                '0'
            } else {
                'x'
            }
        })
        .collect()
}

pub fn dimacs(n: usize, db: &[Clause]) -> String {
    format!("p cnf {} {}\n{}", n, db.len(), crate::sat::lines(db))
}
