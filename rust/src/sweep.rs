//! Use packed simulation to propose node pairs, never to certify them.
//! A cut with unconstrained leaves over-approximates the complete circuit.
use crate::logic::{Logic, Op, F, T};
use crate::rtl::Res;
use crate::sat::{self, Lit, Verdict};
use std::collections::HashMap;
use std::time::{Duration, Instant};

// The key is the entire cut, not a simulation digest. BFS-local
// numbering retains repeated leaves, input polarity and gate kinds.
#[derive(Default)]
struct Cuts {
    ids: Vec<Lit>,
    order: Vec<Lit>,
    packed: Vec<u32>,
    cache: HashMap<Vec<u32>, bool>,
    hits: usize,
    clauses: Vec<Vec<Lit>>,
    storage: sat::CutBuffers,
}

impl Cuts {
    fn local(&mut self, l: Lit) -> Lit {
        let i = l.unsigned_abs() as usize;
        if i >= self.ids.len() {
            self.ids.resize(i + 1, 0);
        }
        if self.ids[i] == 0 {
            self.order.push(l.abs());
            self.ids[i] = self.order.len() as Lit;
        }
        self.ids[i] * l.signum()
    }

    fn small(&mut self, f: &Logic, root: Lit, limit: usize, end: Instant) -> Res<bool> {
        if root.abs() == 1 {
            return Ok(root == F);
        }
        for old in self.order.drain(..) {
            self.ids[old as usize] = 0;
        }
        self.packed.clear();
        self.local(T);
        let goal = self.local(root);
        let pack =
            |tag: u32, x: Lit, y: Lit| (tag << 20) | (((x + 512) as u32) << 10) | (y + 512) as u32;
        self.packed.push(pack(0, T, goal));
        let ops = f.operations();
        let mut pos = 1;
        while pos < self.order.len() && pos <= limit {
            let op = ops[self.order[pos] as usize];
            pos += 1;
            let record = match op {
                Op::Input => (0, 0, 0),
                Op::And(a, b) => (1, self.local(a), self.local(b)),
                Op::Parity(a, b) => (2, self.local(a), self.local(b)),
            };
            self.packed.push(pack(record.0, record.1, record.2));
        }
        // A cut expands at most 220 binary nodes, introducing at most
        // 442 local IDs. Two signed 10-bit fields and the gate tag fit
        // in one word. Equality still compares the entire ordered cut.
        assert!(self.order.len() < 512);
        if let Some(&result) = self.cache.get(&self.packed) {
            self.hits += 1;
            return Ok(result);
        }
        // Recycle the buffers across checked cuts. Expose only the
        // freshly overwritten prefix of the pool to the verifier.
        let mut used = 0;
        let mut push = |row: &[Lit]| {
            if used == self.clauses.len() {
                self.clauses.push(Vec::with_capacity(3));
            }
            let v = &mut self.clauses[used];
            v.clear();
            v.extend_from_slice(row);
            used += 1;
        };
        push(&[T]);
        push(&[goal]);
        for (i, &code) in self.packed.iter().enumerate().skip(1) {
            let kind = code >> 20;
            let a = ((code >> 10) & 1023) as Lit - 512;
            let b = (code & 1023) as Lit - 512;
            let z = (i + 1) as Lit;
            match kind {
                0 => continue,
                1 => {
                    push(&[-z, a]);
                    push(&[-z, b]);
                    push(&[z, -a, -b]);
                }
                _ => {
                    push(&[-z, a, b]);
                    push(&[-z, -a, -b]);
                    push(&[z, -a, b]);
                    push(&[z, a, -b]);
                }
            }
        }
        // A preempted proof can lose a shared representative and change
        // all downstream induction goals. Honor the global deadline and
        // give each bounded cut a little scheduling slack.
        let stop = end.min(Instant::now() + Duration::from_millis(16));
        let proved =
            match self
                .storage
                .checked(self.order.len(), &self.clauses[..used], Some(stop))?
            {
                Verdict::Open => return Ok(false),
                Verdict::Refuted(_) => true,
                Verdict::Model(_) => false,
            };
        if self.cache.len() < 16384 {
            self.cache.insert(self.packed.clone(), proved);
        }
        Ok(proved)
    }
}

// Rarely enabled paths often agree on the short initial signature.
// Stream additional independent lanes through the live cone. A mismatch
// can skip a candidate, but even a perfect hash match requires a proof.
fn screen(ops: &[Op], live: &[bool]) -> Vec<u64> {
    let mut words = vec![[0u64; 4]; ops.len()];
    let mut hashes = vec![0u64; ops.len()];
    words[1] = [u64::MAX; 4];
    let mut state = 0x3962_fa19_0a3d_1b5du64;
    for _ in 0..24 {
        for i in 2..ops.len() {
            if !live[i] {
                continue;
            }
            let at = |l: Lit| {
                let sign = if l < 0 { u64::MAX } else { 0 };
                words[l.unsigned_abs() as usize].map(|x| x ^ sign)
            };
            let w = match ops[i] {
                Op::Input => std::array::from_fn(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state
                }),
                Op::And(a, b) => {
                    let x = at(a);
                    let y = at(b);
                    std::array::from_fn(|k| x[k] & y[k])
                }
                Op::Parity(a, b) => {
                    let x = at(a);
                    let y = at(b);
                    std::array::from_fn(|k| x[k] ^ y[k])
                }
            };
            words[i] = w;
            for z in w {
                hashes[i] = hashes[i].rotate_left(11) ^ z.min(!z);
            }
        }
    }
    hashes
}

pub fn reduce(f: &Logic, roots: &[Lit], end: Instant) -> Res<Vec<Lit>> {
    let ops = f.operations().to_vec();
    let mut live = vec![false; ops.len()];
    for &v in roots {
        live[v.unsigned_abs() as usize] = true;
    }
    for i in (2..ops.len()).rev() {
        if !live[i] {
            continue;
        }
        if let Op::And(a, b) | Op::Parity(a, b) = ops[i] {
            live[a.unsigned_abs() as usize] = true;
            live[b.unsigned_abs() as usize] = true;
        }
    }
    let mut tags = vec![0u128; ops.len()];
    tags[1] = u128::MAX;
    let mut map = vec![0; ops.len()];
    map[1] = T;
    let scan = crate::profile::group("sweep_screen");
    let filter = screen(&ops, &live);
    drop(scan);
    let mut cuts = Cuts::default();
    // Only the three newest candidates in each class are consulted.
    // Store them inline. Zero cannot be a live literal.
    let mut classes: HashMap<u128, [(Lit, u64); 3]> = HashMap::new();
    let mut seed = 0x365a_ee52_47c7_57b9u64;
    let mut rand = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as u128
    };
    let mut merges = 0;
    for i in 2..ops.len() {
        if !live[i] {
            continue;
        }
        let at = |l: Lit| map[l.unsigned_abs() as usize] * l.signum();
        let tag = |l: Lit| {
            let u = tags[l.unsigned_abs() as usize];
            if l < 0 {
                !u
            } else {
                u
            }
        };
        let (mut id, s) = match ops[i] {
            Op::Input => (i as Lit, rand() | (rand() << 64)),
            Op::And(a, b) => (f.and(at(a), at(b)), tag(a) & tag(b)),
            Op::Parity(a, b) => (f.xor(at(a), at(b)), tag(a) ^ tag(b)),
        };
        tags[i] = s;
        if s != 0 && s != u128::MAX && id.abs() > 1 && Instant::now() < end {
            let sign = if s & 1 == 0 { 1 } else { -1 };
            let bucket = classes.entry(s.min(!s)).or_default();
            let mut hit = false;
            for &(other, signature) in bucket.iter() {
                if other == 0 {
                    break;
                }
                let candidate = other * sign;
                if id == candidate {
                    hit = true;
                    break;
                }
                if filter[i] != signature {
                    continue;
                }
                let bad = f.xor(id, candidate);
                if cuts.small(f, bad, 12, end)? || cuts.small(f, bad, 220, end)? {
                    id = candidate;
                    merges += 1;
                    hit = true;
                    break;
                }
            }
            if !hit {
                bucket.rotate_right(1);
                bucket[0] = (id * sign, filter[i]);
            }
        }
        map[i] = id;
    }
    crate::profile::cuts(cuts.hits, cuts.cache.len());
    let result: Vec<_> = roots
        .iter()
        .map(|l| map[l.unsigned_abs() as usize] * l.signum())
        .collect();
    println!(
        "c sweep merged={merges} pending={}",
        result.iter().filter(|&&x| x != F).count()
    );
    Ok(map)
}
