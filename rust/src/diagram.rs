//! A reduced ordered decision diagram used for small, local proof obligations.
//! Negative references complement an edge. Running out of space never proves a goal.
use crate::logic::{Op, F, T};
use crate::sat::Lit;
use std::collections::HashMap;

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
struct Decision {
    variable: u32,
    low: Lit,
    high: Lit,
}

pub struct Diagram {
    nodes: Vec<Decision>,
    unique: HashMap<Decision, Lit>,
    memo: HashMap<u64, Lit>,
    pub exhausted: bool,
}

impl Diagram {
    pub fn new() -> Self {
        let end = Decision {
            variable: u32::MAX,
            low: F,
            high: T,
        };
        Self {
            nodes: vec![end; 2],
            unique: HashMap::new(),
            memo: HashMap::new(),
            exhausted: false,
        }
    }
    pub fn input(&mut self, variable: u32) -> Lit {
        self.make(variable, F, T)
    }
    fn make(&mut self, variable: u32, low: Lit, high: Lit) -> Lit {
        if low == high {
            return low;
        }
        if high < 0 {
            return -self.make(variable, -low, -high);
        }
        let d = Decision {
            variable,
            low,
            high,
        };
        // Check the budget only for a new key. An existing decision is
        // still reusable at the limit and must retain its original id.
        let vacant = match self.unique.entry(d) {
            std::collections::hash_map::Entry::Occupied(e) => return *e.get(),
            std::collections::hash_map::Entry::Vacant(e) => e,
        };
        if self.nodes.len() >= 180000 || self.memo.len() >= 700000 {
            self.exhausted = true;
            return F;
        }
        let id = self.nodes.len() as Lit;
        self.nodes.push(d);
        vacant.insert(id);
        id
    }
    pub fn and(&mut self, x: Lit, y: Lit) -> Lit {
        if self.exhausted || x == F || y == F || x == -y {
            return F;
        }
        if x == T || x == y {
            return y;
        }
        if y == T {
            return x;
        }
        // Keep both signed 32-bit edges intact in the memo key.
        let k = ((x.min(y) as u32 as u64) << 32) | (x.max(y) as u32 as u64);
        if let Some(&v) = self.memo.get(&k) {
            return v;
        }
        let a = self.nodes[x.unsigned_abs() as usize];
        let b = self.nodes[y.unsigned_abs() as usize];
        let v = a.variable.min(b.variable);
        let cof = |d: Decision, l: Lit| {
            if d.variable == v {
                (d.low * l.signum(), d.high * l.signum())
            } else {
                (l, l)
            }
        };
        let (a0, a1) = cof(a, x);
        let (b0, b1) = cof(b, y);
        let low = self.and(a0, b0);
        let high = self.and(a1, b1);
        let result = self.make(v, low, high);
        self.memo.insert(k, result);
        result
    }
    pub fn or(&mut self, x: Lit, y: Lit) -> Lit {
        -self.and(-x, -y)
    }
    pub fn xor(&mut self, x: Lit, y: Lit) -> Lit {
        let a = self.and(x, -y);
        let b = self.and(y, -x);
        self.or(a, b)
    }
    pub fn mux(&mut self, c: Lit, t: Lit, e: Lit) -> Lit {
        let u = self.and(c, t);
        let v = self.and(-c, e);
        self.or(u, v)
    }
    // Convert only the transitive fan-in of the selected node. Overrides
    // are either primary assignments or previously proved cut relations.
    pub fn lift(&mut self, ops: &[Op], map: &mut [Lit], l: Lit) -> Option<Lit> {
        let root = l.unsigned_abs() as usize;
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            if self.exhausted {
                return None;
            }
            if map[i] != 0 {
                continue;
            }
            let (a, b) = match ops[i] {
                Op::And(a, b) | Op::Parity(a, b) => (a, b),
                Op::Input => return None,
            };
            let x = a.unsigned_abs() as usize;
            let y = b.unsigned_abs() as usize;
            if map[x] == 0 || map[y] == 0 {
                stack.push(i);
                if map[x] == 0 {
                    stack.push(x);
                }
                if map[y] == 0 {
                    stack.push(y);
                }
                continue;
            }
            let (p, q) = (map[x] * a.signum(), map[y] * b.signum());
            map[i] = if matches!(ops[i], Op::And(..)) {
                self.and(p, q)
            } else {
                self.xor(p, q)
            };
        }
        Some(map[root] * l.signum())
    }

    pub fn implies_equal(&mut self, guard: Lit, x: Lit, y: Lit) -> bool {
        let diff = self.xor(x, y);
        self.and(guard, diff) == F && !self.exhausted
    }
}

// Split narrow controls first. For datapaths, keeping the equal-weight
// bits of all operands adjacent avoids enumerating an entire word before
// its partner in carry chains.
pub fn port_identity(f: &crate::logic::Logic, root: Lit, inputs: &crate::elab::Signals) -> bool {
    let total = inputs.values().map(Vec::len).sum::<usize>();
    if root.abs() <= 1 || !(19..=160).contains(&total) {
        return false;
    }
    let (ops, _) = f.snapshot();
    // The same bit ordering also captures ripple carry/borrow without a
    // select port. Avoid the exponential product cones of dense datapaths.
    if ops.len() > 8000 || (inputs.values().all(|w| w.len() > 4) && ops.len() > total * 18) {
        return false;
    }
    let mut order = vec![];
    for w in inputs.values() {
        for (i, b) in w.iter().enumerate() {
            if !b.known() || b.one <= 1 || !matches!(ops[b.one as usize], Op::Input) {
                return false;
            }
            order.push((w.len() > 4, i, b.one as usize));
        }
    }
    order.sort_unstable();
    let mut map = vec![0; ops.len()];
    map[1] = T;
    let mut dd = Diagram::new();
    for (n, (_, _, id)) in order.into_iter().enumerate() {
        map[id] = dd.input(n as u32);
    }
    dd.lift(&ops, &mut map, root) == Some(F) && !dd.exhausted
}

// Try a bounded exact check before the general solver. A nonterminal
// represents both outcomes. Exhaustion must return control to the caller.
pub fn constant(
    f: &crate::logic::Logic,
    root: Lit,
    cut: &std::collections::BTreeSet<Lit>,
) -> Option<bool> {
    let (ops, _) = f.snapshot();
    if ops.len() > 180_000 {
        return None;
    }
    let mut dd = Diagram::new();
    let mut map = vec![0; ops.len()];
    map[1] = T;
    // Only variables in this obligation count toward the budget. State
    // belonging to other output cones does not increase its support.
    let mut active = vec![0usize; ops.len()];
    active[root.unsigned_abs() as usize] = 1;
    for i in (2..ops.len()).rev() {
        if active[i] == 0 || cut.contains(&(i as Lit)) {
            continue;
        }
        if let Op::And(a, b) | Op::Parity(a, b) = ops[i] {
            active[a.unsigned_abs() as usize] += 1;
            active[b.unsigned_abs() as usize] += 1;
        }
    }
    let mut variables = (2..ops.len())
        .filter(|&i| active[i] > 0 && (matches!(ops[i], Op::Input) || cut.contains(&(i as Lit))))
        .collect::<Vec<_>>();
    if variables.len() > 160 {
        return None;
    }
    // High fan-out selects precede datapath bits for shifts and decoders.
    variables.sort_by_key(|&i| std::cmp::Reverse(active[i]));
    for (n, i) in variables.into_iter().enumerate() {
        map[i] = dd.input(n as u32);
    }
    let answer = dd.lift(&ops, &mut map, root)?;
    if dd.exhausted || answer.abs() != 1 {
        None
    } else {
        Some(answer == T)
    }
}
