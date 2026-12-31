//! Addition-only reverse unit propagation. Watches survive a rollback;
//! assignments made under the negated candidate never do.
use crate::rtl::Res;
use crate::sat::{Clause, Lit, WatchLists};

type Key = u32;
fn key(l: Lit) -> Key {
    (l.unsigned_abs() << 1) | u32::from(l < 0)
}

#[derive(Clone, Copy)]
struct Watch {
    row: u32,
    blocker: Key,
}

pub struct Checker {
    assigned: Vec<bool>,
    trail: Vec<Key>,
    next: usize,
    binary: WatchLists<Key>,
    watched: WatchLists<Watch>,
    clauses: crate::sat::Rows<Key>,
    closed: bool,
    scratch: Vec<Key>,
}

#[inline]
fn force(assigned: &mut [bool], trail: &mut Vec<Key>, l: Key) -> bool {
    if assigned[(l ^ 1) as usize] {
        return false;
    }
    if !assigned[l as usize] {
        assigned[l as usize] = true;
        trail.push(l);
    }
    true
}

#[inline]
fn replacement(row: &[Key], assigned: &[bool]) -> usize {
    let mut k = 2;
    while k < row.len() && assigned[(row[k] ^ 1) as usize] {
        k += 1;
    }
    k
}

impl Checker {
    pub fn new(n: usize, base: &[Clause]) -> Self {
        Self::from_rows(n, base.iter().map(Vec::as_slice))
    }
    pub(crate) fn from_rows<'a>(n: usize, base: impl ExactSizeIterator<Item = &'a [Lit]>) -> Self {
        let len = 2 * n + 2;
        let mut db = Self {
            assigned: vec![false; len],
            trail: vec![],
            next: 0,
            binary: WatchLists::default(),
            watched: WatchLists::default(),
            clauses: crate::sat::Rows::new(base.len() / 2),
            closed: false,
            scratch: vec![],
        };
        db.binary.reset(len);
        db.watched.reset(len);
        for row in base {
            db.insert(row);
        }
        db
    }

    /// Change formula without carrying units, learned implications or
    /// pending propagations across the boundary. Literal bounds use the
    /// new variable count, even after a much larger previous cut.
    pub(crate) fn restart(&mut self, n: usize, base: &[Clause]) {
        let len = 2 * n + 2;
        self.assigned.clear();
        self.assigned.resize(len, false);
        self.trail.clear();
        self.next = 0;
        self.closed = false;
        self.scratch.clear();
        self.clauses.reset(base.len() / 2);
        self.binary.reset(len);
        self.watched.reset(len);
        for row in base {
            self.insert(row);
        }
    }

    fn insert(&mut self, row: &[Lit]) {
        if self.closed {
            return;
        }
        self.scratch.clear();
        for &x in row {
            let v = key(x);
            if self.assigned[v as usize] {
                return;
            }
            if !self.assigned[(v ^ 1) as usize] {
                self.scratch.push(v);
            }
        }
        self.scratch.sort_unstable();
        self.scratch.dedup();
        if self.scratch.windows(2).any(|w| w[0] ^ 1 == w[1]) {
            return;
        }
        match &self.scratch[..] {
            [] => self.closed = true,
            [lit] => {
                if !force(&mut self.assigned, &mut self.trail, *lit) || !self.propagate() {
                    self.closed = true;
                }
            }
            [a, b] => {
                self.binary.push((*a ^ 1) as usize, *b);
                self.binary.push((*b ^ 1) as usize, *a);
            }
            [a, b, ..] => {
                let row = self.clauses.len() as u32;
                self.watched.push(*a as usize, Watch { row, blocker: *b });
                self.watched.push(*b as usize, Watch { row, blocker: *a });
                self.clauses.push(&self.scratch);
            }
        }
    }

    fn propagate(&mut self) -> bool {
        while self.next < self.trail.len() {
            let l = self.trail[self.next];
            self.next += 1;
            if !self.propagate_binary(l) || !self.propagate_watched(l ^ 1) {
                return false;
            }
        }
        true
    }

    #[inline]
    fn propagate_binary(&mut self, l: Key) -> bool {
        let mut active = self.binary.span(l as usize);
        while active.start < active.end {
            let other = self.binary.data[active.start];
            if !force(&mut self.assigned, &mut self.trail, other) {
                return false;
            }
            active.start += 1;
        }
        true
    }

    #[inline]
    fn propagate_watched(&mut self, false_lit: Key) -> bool {
        let event = false_lit as usize;
        let mut active = self.watched.span(event);
        while active.start < active.end {
            let i = active.start;
            let w = self.watched.data[i];
            if self.assigned[w.blocker as usize] {
                active.start += 1;
                continue;
            }
            let row = &mut self.clauses[w.row as usize];
            if row[0] == false_lit {
                row.swap(0, 1);
            }
            debug_assert_eq!(row[1], false_lit);
            let other = row[0];
            self.watched.data[i].blocker = other;
            if !self.assigned[other as usize] {
                let k = replacement(row, &self.assigned);
                if k < row.len() {
                    row.swap(1, k);
                    self.watched.relocate(event, i, row[1] as usize);
                    active.end -= 1;
                    continue;
                }
                if !force(&mut self.assigned, &mut self.trail, other) {
                    return false;
                }
            }
            active.start += 1;
        }
        true
    }

    /// Validate a temporary implication without making the candidate permanent.
    pub fn implies(&mut self, row: &[Lit]) -> bool {
        if row
            .iter()
            .any(|&l| l == 0 || l.unsigned_abs() as usize >= self.assigned.len() / 2)
        {
            return false;
        }
        if self.closed {
            return true;
        }
        let mark = self.trail.len();
        let consistent = row
            .iter()
            .all(|&l| force(&mut self.assigned, &mut self.trail, key(l) ^ 1));
        let implied = !consistent || !self.propagate();
        for &l in &self.trail[mark..] {
            self.assigned[l as usize] = false;
        }
        self.trail.truncate(mark);
        self.next = mark;
        implied
    }
    pub fn step(&mut self, row: &[Lit]) -> bool {
        let implied = self.implies(row);
        if implied {
            self.insert(row);
        }
        implied
    }
}

// Deletion records must use the clause-identity aware verifier.
pub fn text(n: usize, base: &[Clause], proof: &str) -> Res<()> {
    let mut checker = Checker::new(n, base);
    let mut row = vec![];
    let mut end = false;
    for line in proof
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('c'))
    {
        if end {
            return Err("trailing proof step".into());
        }
        row.clear();
        for s in line.split_ascii_whitespace() {
            row.push(s.parse::<Lit>().map_err(|_| "invalid proof integer")?);
        }
        if row.pop() != Some(0) {
            return Err("unterminated proof record".into());
        }
        if !checker.step(&row) {
            return Err("invalid proof inference".into());
        }
        end = row.is_empty();
    }
    if !end {
        return Err("proof did not end in contradiction".into());
    }
    Ok(())
}
