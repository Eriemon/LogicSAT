//! Signed literals use DIMACS numbering. A refutation is a list of implied
//! clauses ending with the empty clause. No unknown result yields a certificate.
use std::sync::Arc;
use std::time::Instant;

pub type Lit = i32;
pub type Clause = Vec<Lit>;
pub type Formula = Vec<Clause>;

pub enum Verdict {
    Model(Vec<bool>),
    Refuted(Formula),
    Open,
}

pub fn holds(model: &[bool], literal: Lit) -> bool {
    model[literal.unsigned_abs() as usize] == (literal > 0)
}

pub fn parse(text: &str) -> Result<(usize, Formula), String> {
    let mut header = None;
    let mut clauses = vec![];
    let mut pending = vec![];
    for line in text.lines().map(str::trim) {
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        if header.is_none() {
            let cols: Vec<_> = line.split_whitespace().collect();
            if cols.len() != 4 || cols[..2] != ["p", "cnf"] {
                return Err("expected DIMACS p cnf header".into());
            }
            let n = cols[2].parse::<usize>().map_err(|_| "bad variable count")?;
            let m = cols[3].parse::<usize>().map_err(|_| "bad clause count")?;
            if n > 2_000_000 || m > 5_000_000 {
                return Err("formula too large".into());
            }
            header = Some((n, m));
            continue;
        }
        let (n, m) = header.unwrap();
        for token in line.split_whitespace() {
            let l = token.parse::<Lit>().map_err(|_| "bad DIMACS literal")?;
            if l.unsigned_abs() as usize > n || clauses.len() >= m {
                return Err("DIMACS count or variable out of range".into());
            }
            if l == 0 {
                clauses.push(std::mem::take(&mut pending));
            } else {
                pending.push(l);
            }
        }
    }
    let (n, m) = header.ok_or("missing DIMACS header")?;
    if !pending.is_empty() || clauses.len() != m {
        return Err("incomplete DIMACS".into());
    }
    Ok((n, clauses))
}

pub fn lines(clauses: &[Clause]) -> String {
    let mut s = String::new();
    for clause in clauses {
        for l in clause {
            s.push_str(&format!("{l} "));
        }
        s.push_str("0\n");
    }
    s
}

fn bucket(l: Lit) -> usize {
    (l.unsigned_abs() as usize) * 2 + usize::from(l < 0)
}

// Binary implications retain the clause index used for conflict analysis.
// For a long clause, a true blocker makes reading the clause unnecessary.
#[derive(Clone, Copy)]
struct Watch {
    id: u32,
    other: Lit,
}

// Stable clause numbers, contiguous literals. Watch movement changes only
// the order of a row. Search and independent replay own different arenas.
pub(crate) struct Rows<T> {
    offsets: Vec<usize>,
    data: Vec<T>,
}
impl<T: Copy> Rows<T> {
    pub(crate) fn new(rows: usize) -> Self {
        let mut offsets = Vec::with_capacity(rows + 1);
        offsets.push(0);
        Self {
            offsets,
            data: Vec::with_capacity(rows * 3),
        }
    }
    pub(crate) fn reset(&mut self, rows: usize) {
        self.data.clear();
        self.offsets.clear();
        self.offsets.reserve(rows + 1);
        self.offsets.push(0);
        self.data.reserve(rows * 3);
    }
    pub(crate) fn push(&mut self, row: &[T]) {
        self.data.extend_from_slice(row);
        self.offsets.push(self.data.len());
    }
    fn iter(&self) -> impl ExactSizeIterator<Item = &[T]> + Clone {
        self.offsets
            .windows(2)
            .map(|pair| &self.data[pair[0]..pair[1]])
    }
    pub(crate) fn len(&self) -> usize {
        self.offsets.len() - 1
    }
}
impl<T> std::ops::Index<usize> for Rows<T> {
    type Output = [T];
    fn index(&self, id: usize) -> &[T] {
        &self.data[self.offsets[id]..self.offsets[id + 1]]
    }
}
impl<T> std::ops::IndexMut<usize> for Rows<T> {
    fn index_mut(&mut self, id: usize) -> &mut [T] {
        &mut self.data[self.offsets[id]..self.offsets[id + 1]]
    }
}

// Each solver/checker owns a separate arena. Keep positions, never pointers:
// growing a destination list can relocate the entire backing allocation.
#[derive(Clone, Copy, Default)]
struct Span {
    start: usize,
    len: u32,
    capacity: u32,
}

pub(crate) struct WatchLists<T> {
    spans: Vec<Span>,
    pub(crate) data: Vec<T>,
}

impl<T> Default for WatchLists<T> {
    fn default() -> Self {
        Self {
            spans: Vec::new(),
            data: Vec::new(),
        }
    }
}

impl<T: Copy> WatchLists<T> {
    pub(crate) fn reset(&mut self, slots: usize) {
        self.spans.clear();
        self.spans.resize(slots, Span::default());
        self.data.clear();
        self.data.reserve(slots * 2);
    }

    #[inline]
    pub(crate) fn span(&self, id: usize) -> std::ops::Range<usize> {
        let s = self.spans[id];
        s.start..s.start + s.len as usize
    }

    #[inline]
    pub(crate) fn push(&mut self, id: usize, item: T) {
        let s = &mut self.spans[id];
        let len = s.len as usize;
        if s.len == s.capacity {
            let begin = self.data.len();
            s.capacity = s
                .capacity
                .checked_mul(2)
                .expect("watch capacity overflow")
                .max(2);
            self.data.extend_from_within(s.start..s.start + len);
            self.data.resize(begin + s.capacity as usize, item);
            s.start = begin;
        } else {
            self.data[s.start + len] = item;
        }
        s.len += 1;
    }

    // A replacement is not false, so its watch cannot be the source.
    // Revisit the swapped-in watch at the same position.
    #[inline]
    pub(crate) fn relocate(&mut self, src: usize, pos: usize, dst: usize) {
        debug_assert_ne!(src, dst);
        debug_assert!(self.span(src).contains(&pos));
        let watch = self.data[pos];
        let s = &mut self.spans[src];
        s.len -= 1;
        self.data[pos] = self.data[s.start + s.len as usize];
        self.push(dst, watch);
    }
}

struct Search {
    learned: Clause,
    phases: Vec<bool>,
    db: Rows<Lit>,
    binary: WatchLists<Watch>,
    watches: WatchLists<Watch>,
    values: Vec<Lit>,
    cause: Vec<Option<usize>>,
    level: Vec<usize>,
    order: Vec<usize>,
    activity: Vec<f64>,
    log: Vec<usize>,
    consumed: usize,
    depth: usize,
    seen: Vec<bool>,
}

impl Search {
    fn insert(&mut self, row: &[Lit]) -> usize {
        let id = u32::try_from(self.db.len()).expect("clause index overflow");
        for &l in row {
            self.activity[l.unsigned_abs() as usize] += 1.0;
        }
        if let [a, b, ..] = row[..] {
            let lists = if row.len() == 2 {
                &mut self.binary
            } else {
                &mut self.watches
            };
            lists.push(bucket(-a), Watch { id, other: b });
            lists.push(bucket(-b), Watch { id, other: a });
        }
        self.db.push(row);
        id as usize
    }

    #[inline]
    fn record(&mut self, l: Lit, because: Option<usize>) {
        let x = l.unsigned_abs() as usize;
        debug_assert_eq!(self.values[x], 0);
        self.cause[x] = because;
        self.level[x] = self.depth;
        self.values[x] = l;
        self.log.push(x);
    }

    fn propagate(&mut self) -> Option<usize> {
        let _span = crate::profile::start(crate::profile::Stage::Propagate);
        while self.consumed < self.log.len() {
            let lit = self.values[self.log[self.consumed]];
            let event = bucket(lit);
            self.consumed += 1;
            for i in self.binary.span(event) {
                let Watch { id, other } = self.binary.data[i];
                let v = self.values[other.unsigned_abs() as usize];
                if v == 0 {
                    self.record(other, Some(id as usize));
                } else if v != other {
                    return Some(id as usize);
                }
            }
            let mut active = self.watches.span(event);
            while active.start < active.end {
                let i = active.start;
                let Watch { id, other } = self.watches.data[i];
                if self.values[other.unsigned_abs() as usize] == other {
                    active.start += 1;
                    continue;
                }
                let row = &mut self.db[id as usize];
                if row[0] == -lit {
                    row.swap(0, 1);
                }
                debug_assert_eq!(row[1], -lit);
                let keep = row[0];
                let value = self.values[keep.unsigned_abs() as usize];
                self.watches.data[i].other = keep;
                if value != keep {
                    if let Some(k) = (2..row.len()).find(|&k| {
                        let x = row[k];
                        self.values[x.unsigned_abs() as usize] != -x
                    }) {
                        row.swap(1, k);
                        self.watches.relocate(event, i, bucket(-row[1]));
                        active.end -= 1;
                        continue;
                    }
                    if value != 0 {
                        // The rest of this bucket is still live on backjump.

                        return Some(id as usize);
                    }
                    self.record(keep, Some(id as usize));
                }
                active.start += 1;
            }
        }
        None
    }

    // First UIP. Every marked variable is either on the current-level
    // frontier or already retained in the learned clause. Root assignments
    // follow by unit propagation and need no entry in the learned clause.
    fn resolve(&mut self, mut id: usize, bump: f64) -> (Clause, usize) {
        let mut row = std::mem::take(&mut self.learned);
        row.clear();
        row.push(0);
        let mut count = 0;
        let mut cursor = self.log.len();
        let mut pivot = 0;
        loop {
            for &l in &self.db[id] {
                let x = l.unsigned_abs() as usize;
                let level = self.level[x];
                if x == pivot || level == 0 || self.seen[x] {
                    continue;
                }
                self.seen[x] = true;
                self.activity[x] += bump;
                if level == self.depth {
                    count += 1;
                } else {
                    row.push(l);
                }
            }
            debug_assert!(count > 0);
            loop {
                cursor -= 1;
                pivot = self.log[cursor];
                if self.seen[pivot] {
                    break;
                }
            }
            self.seen[pivot] = false;
            count -= 1;
            if count == 0 {
                row[0] = -self.values[pivot];
                break;
            }
            id = self.cause[pivot].expect("decision reached before UIP");
        }
        // If all antecedents already occur in the cut, resolution can
        // remove the implied literal. Antecedents precede it on the trail.
        let mut back = 0;
        let mut kept = 1;
        for i in 1..row.len() {
            let x = row[i].unsigned_abs() as usize;
            self.seen[x] = false;
            if self.cause[x].is_some_and(|reason| {
                self.db[reason].iter().all(|l| {
                    let v = l.unsigned_abs() as usize;
                    v == x || self.level[v] == 0 || self.seen[v]
                })
            }) {
                continue;
            }
            row[kept] = row[i];
            if self.level[x] > back {
                back = self.level[x];
                row.swap(1, kept);
            }
            kept += 1;
        }
        row.truncate(kept);
        (row, back)
    }

    fn rewind(&mut self, to: usize) {
        while let Some(&x) = self.log.last() {
            if self.level[x] <= to {
                break;
            }
            self.values[x] = 0;
            self.log.pop();
        }
        self.consumed = self.log.len();
        self.depth = to;
    }
}

pub fn solve(n: usize, base: &[Clause], deadline: Option<Instant>) -> Verdict {
    search(
        n,
        base.iter().map(Vec::as_slice),
        deadline,
        None,
        &mut Default::default(),
        true,
    )
}

// A batch only discovers additional concrete successors. After any block,
// a contradiction applies to the restricted search alone. Closure is accepted
// exclusively from an unblocked refutation checked against the original CNF.
struct Batch<'a> {
    project: &'a [Lit],
    found: Vec<Vec<bool>>,
}
pub fn successors(
    n: usize,
    base: &[Clause],
    project: &[Lit],
    deadline: Instant,
    mut accept: impl FnMut(&mut [bool]) -> Result<(), String>,
) -> Result<Option<(usize, usize)>, String> {
    // The circuit node space can be two orders of magnitude larger than
    // the active CNF. Register projected leaves even when they are free.
    let search_time = crate::profile::group("project_search");
    let p = Projection::new(n, base.to_vec(), project);
    let count = p.original.len() - 1;
    let pins: Vec<_> = project
        .iter()
        .map(|v| p.dense[v.unsigned_abs() as usize] * v.signum())
        .collect();
    let mut batch = Batch {
        project: &pins,
        found: vec![],
    };
    let result = search(
        count,
        p.base.iter(),
        Some(deadline),
        Some(&mut batch),
        &mut Default::default(),
        true,
    );
    if !batch.found.is_empty() {
        drop(search_time);
        let _replay = crate::profile::group("project_replay");
        let mut model = vec![false; n + 1];
        for local in &batch.found {
            for (i, &node) in p.original.iter().enumerate().skip(1) {
                model[node] = local[i];
            }
            accept(&mut model)?;
        }
        return Ok(Some((batch.found.len(), count)));
    }
    if let Verdict::Refuted(proof) = result {
        let _verify = crate::profile::group("project_check");
        // Verify the inverse mapping and the entire original clause stream
        // before using the compact numbering for independent RUP replay.
        let exact = p
            .original
            .iter()
            .enumerate()
            .skip(1)
            .all(|(i, &v)| p.dense[v] == i as Lit)
            && base.len() == p.base.len()
            && base.iter().zip(p.base.iter()).all(|(a, b)| {
                a.len() == b.len()
                    && a.iter().zip(b).all(|(&raw, &local)| {
                        raw.signum() == local.signum()
                            && p.original[local.unsigned_abs() as usize]
                                == raw.unsigned_abs() as usize
                    })
            });
        if !exact
            || !replay(
                &mut crate::rup::Checker::from_rows(count, p.base.iter()),
                &proof,
            )
        {
            return Err("projection proof did not replay".into());
        }
        return Ok(Some((0, count)));
    }
    Ok(None)
}

// Capacity only. Reset all per-formula state before reusing either arena.
#[derive(Default)]
pub(crate) struct CutBuffers {
    solver: Option<Search>,
    replay: Option<crate::rup::Checker>,
}

fn search<'a>(
    n: usize,
    base: impl ExactSizeIterator<Item = &'a [Lit]> + Clone,
    deadline: Option<Instant>,
    batch: Option<&mut Batch>,
    storage: &mut CutBuffers,
    order_by_activity: bool,
) -> Verdict {
    let _span = crate::profile::start(crate::profile::Stage::Search);
    let setup = batch
        .is_some()
        .then(|| crate::profile::group("project_prepare"));
    let Some(mut s) = prepare(n, base.clone(), storage) else {
        return Verdict::Refuted(vec![vec![]]);
    };
    drop(setup);
    let first = s.db.len();
    let result = match drive(&mut s, base, deadline, batch, &[], order_by_activity) {
        End::Conflict => {
            let mut proof: Formula = (first..s.db.len()).map(|i| s.db[i].to_vec()).collect();
            proof.push(vec![]);
            Verdict::Refuted(proof)
        }
        End::Model(m) => Verdict::Model(m),
        End::Open => Verdict::Open,
        End::Rejected => unreachable!("no assumptions"),
    };
    storage.solver = Some(s);
    result
}

fn prepare<'a>(
    n: usize,
    base: impl ExactSizeIterator<Item = &'a [Lit]>,
    storage: &mut CutBuffers,
) -> Option<Search> {
    let mut s = storage.solver.take().unwrap_or_else(|| Search {
        db: Rows::new(base.len()),
        binary: Default::default(),
        watches: Default::default(),
        seen: Vec::new(),
        values: Vec::new(),
        cause: Vec::new(),
        level: Vec::new(),
        log: Vec::new(),
        order: Vec::new(),
        activity: Vec::new(),
        phases: Vec::new(),
        depth: 0,
        consumed: 0,
        learned: Vec::new(),
    });
    s.db.reset(base.len());
    s.binary.reset(2 * n + 2);
    s.watches.reset(2 * n + 2);
    s.seen.clear();
    s.seen.resize(n + 1, false);
    s.values.clear();
    s.values.resize(n + 1, 0);
    s.cause.clear();
    s.cause.resize(n + 1, None);
    s.level.clear();
    s.level.resize(n + 1, 0);
    s.activity.clear();
    s.activity.resize(n + 1, 0.0);
    s.phases.clear();
    s.learned.clear();
    s.order.clear();
    s.log.clear();
    s.consumed = 0;
    s.depth = 0;
    let mut row = Vec::new();
    for c in base {
        // The Tseitin stream consists almost entirely of binary and
        // ternary clauses. Normalize distinct variables on the stack,
        // preserving the same watch order as the general code path.
        let id = match c[..] {
            [] => return None,
            [a] => s.insert(&[a]),
            [a, b] if a.abs() != b.abs() => s.insert(&[a.min(b), a.max(b)]),
            [a, b, c] if a.abs() != b.abs() && a.abs() != c.abs() && b.abs() != c.abs() => {
                let mut triple = [a, b, c];
                triple.sort_unstable();
                s.insert(&triple)
            }
            _ => {
                row.clear();
                row.extend_from_slice(c);
                row.sort_unstable();
                row.dedup();
                if row.iter().any(|l| row.binary_search(&-*l).is_ok()) {
                    continue;
                }
                s.insert(&row)
            }
        };
        if s.db[id].len() == 1 {
            let l = s.db[id][0];
            let v = s.values[l.unsigned_abs() as usize];
            if v == -l {
                return None;
            }
            if v == 0 {
                s.record(l, Some(id));
            }
        }
    }
    s.order.extend((1..=n).filter(|&v| s.activity[v] > 0.0));
    Some(s)
}

enum End {
    Conflict,
    Rejected,
    Model(Vec<bool>),
    Open,
}

fn drive<'a>(
    s: &mut Search,
    base: impl Iterator<Item = &'a [Lit]> + Clone,
    deadline: Option<Instant>,
    mut batch: Option<&mut Batch>,
    assumptions: &[Lit],
    mut reorder: bool,
) -> End {
    let n = s.values.len() - 1;
    let mut assumed = 0;
    let mut bump = 1.0;
    let mut cursor = 0;
    loop {
        if deadline.is_some_and(|d| Instant::now() >= d) {
            return End::Open;
        }
        if let Some(id) = s.propagate() {
            let _span = crate::profile::start(crate::profile::Stage::Analyze);
            if s.depth == 0 {
                if batch.as_ref().is_some_and(|b| !b.found.is_empty()) {
                    return End::Open;
                }
                return End::Conflict;
            }
            let (row, back) = s.resolve(id, bump);
            s.rewind(back);
            bump *= 1.035;
            if bump > 1e90 {
                for a in &mut s.activity {
                    *a *= 1e-90;
                }
                bump *= 1e-90;
            }
            let forced = row[0];
            let why = s.insert(&row);
            // The inserted literals now live in the clause database.
            s.learned = row;
            s.record(forced, Some(why));
            assumed = 0;
            cursor = 0;
            reorder = s.db.len() % 64 == 0;
            continue;
        }
        // Assumptions are decisions. A backjump may undo them. Reapply
        // the whole prefix before making a free choice.
        while assumed < assumptions.len() {
            let lit = assumptions[assumed];
            assumed += 1;
            let old = s.values[lit.unsigned_abs() as usize];
            if old == -lit {
                return End::Rejected;
            }
            if old == 0 {
                s.depth += 1;
                s.record(lit, None);
                break;
            }
        }
        if s.consumed < s.log.len() {
            continue;
        }
        if reorder {
            let _span = crate::profile::start(crate::profile::Stage::Order);
            s.order
                .sort_unstable_by(|&a, &b| s.activity[b].total_cmp(&s.activity[a]).then(a.cmp(&b)));
            reorder = false;
        }
        while cursor < s.order.len() && s.values[s.order[cursor]] != 0 {
            cursor += 1;
        }
        if cursor == s.order.len() {
            let model: Vec<_> = s.values.iter().map(|&v| v > 0).collect();
            assert!(base.clone().all(|c| c.iter().any(|&l| holds(&model, l))));
            let Some(b) = batch.as_deref_mut() else {
                return End::Model(model);
            };
            // Exclude this exact output word. At level zero we can discard
            // permanently false literals, but not provisional assignments.
            let mut block = Vec::with_capacity(b.project.len());
            for &v in b.project {
                let x = v.unsigned_abs() as usize;
                if s.values[x] == 0 {
                    b.found.push(model);
                    return End::Open;
                }
                if s.level[x] != 0 {
                    block.push(-s.values[x]);
                }
            }
            b.found.push(model);
            if block.is_empty()
                || b.found.len() >= 256
                || b.found.len().saturating_mul(n + 1) >= 16_000_000
            {
                return End::Open;
            }
            block.sort_unstable();
            block.dedup();
            // Watch the last two assigned outputs. An asserting block can
            // backjump directly to the runner-up. A tie unassigns both.
            block.sort_unstable_by_key(|v| std::cmp::Reverse(s.level[v.unsigned_abs() as usize]));
            let latest = s.level[block[0].unsigned_abs() as usize];
            let second = block
                .get(1)
                .map_or(0, |v| s.level[v.unsigned_abs() as usize]);
            s.rewind(second.min(latest - 1));
            let id = s.insert(&block);
            if latest > second {
                s.record(block[0], Some(id));
            }
            cursor = 0;
            continue;
        }
        s.depth += 1;
        let choice = s.order[cursor];
        let positive = s.phases.get(choice).copied().unwrap_or(false);
        s.record(
            if positive {
                choice as Lit
            } else {
                -(choice as Lit)
            },
            None,
        );
    }
}

pub enum Answer {
    Unsat,
    Sat(Vec<bool>),
    Open,
}

/// Fixed permanent clauses with per-call assumptions. A different permanent
/// formula always gets a separate search and verifier.
pub(crate) struct Projection {
    base: Rows<Lit>,
    dense: Vec<Lit>,
    original: Vec<usize>,
}

pub struct Session {
    solver: Option<Search>,
    verifier: crate::rup::Checker,
    projection: Arc<Projection>,
    queries: usize,
    pending: Vec<Lit>,
}

impl Projection {
    fn empty(n: usize, rows: usize) -> Self {
        Self {
            base: Rows::new(rows),
            dense: vec![0; n + 1],
            original: vec![0],
        }
    }
    fn local(&mut self, lit: Lit) -> Lit {
        let i = lit.unsigned_abs() as usize;
        if self.dense[i] == 0 {
            self.dense[i] = self.original.len() as Lit;
            self.original.push(i);
        }
        self.dense[i] * lit.signum()
    }
    fn push(&mut self, row: &[Lit]) {
        for &lit in row {
            let id = self.local(lit);
            self.base.data.push(id);
        }
        self.base.offsets.push(self.base.data.len());
    }
    fn finish(mut self, pins: &[Lit]) -> Arc<Self> {
        for &lit in pins {
            self.local(lit);
        }
        crate::profile::projection(self.base.len());
        Arc::new(self)
    }
    pub(crate) fn new(n: usize, base: Formula, pins: &[Lit]) -> Arc<Self> {
        let _span = crate::profile::start(crate::profile::Stage::Cnf);
        let mut out = Self::empty(n, base.len());
        for clause in &base {
            out.push(clause);
        }
        out.finish(pins)
    }
    // First occurrence determines dense numbering, including late fixed
    // rows and free pins. The immutable copy is also the replay contract.
    pub(crate) fn circuit(
        ops: &[crate::logic::Op],
        guards: &[Lit],
        pins: &[Lit],
        fixed: &[Clause],
        single: bool,
    ) -> Arc<Self> {
        Self::with_rows(ops, guards, pins, fixed.iter(), single)
    }
    pub(crate) fn with_rows(
        ops: &[crate::logic::Op],
        guards: &[Lit],
        pins: &[Lit],
        fixed: impl ExactSizeIterator<Item = impl AsRef<[Lit]>>,
        single: bool,
    ) -> Arc<Self> {
        let mut out = Self::empty(
            ops.len() - 1,
            guards.len() + fixed.len() + pins.len() + 1024,
        );
        crate::logic::Logic::emit_cnf(ops, guards, pins, &Default::default(), |row| out.push(row));
        for row in fixed {
            out.push(row.as_ref());
        }
        if single {
            for &lit in pins {
                out.push(&[lit]);
            }
        }
        out.finish(pins)
    }
    pub(crate) fn session(self: &Arc<Self>) -> Session {
        let _span = crate::profile::start(crate::profile::Stage::Cnf);
        let count = self.original.len() - 1;
        Session {
            solver: prepare(count, self.base.iter(), &mut Default::default()),
            verifier: crate::rup::Checker::from_rows(count, self.base.iter()),
            projection: Arc::clone(self),
            queries: 0,
            pending: vec![],
        }
    }
}
impl Session {
    #[cfg(test)]
    pub fn new(n: usize, base: Formula, pins: &[Lit]) -> Self {
        Projection::new(n, base, pins).session()
    }
    /// A single final goal has one private projection. Constructing the
    /// independent verifier may overlap the solver setup when cores remain.
    pub(crate) fn terminal(projection: Arc<Projection>, parallel: bool) -> Self {
        if !parallel || projection.base.len() < 8192 {
            return projection.session();
        }
        let count = projection.original.len() - 1;
        let (solver, verifier) = std::thread::scope(|scope| {
            let handle =
                scope.spawn(|| crate::rup::Checker::from_rows(count, projection.base.iter()));
            let solver = prepare(count, projection.base.iter(), &mut Default::default());
            (
                solver,
                handle.join().expect("terminal proof initialization"),
            )
        });
        Self {
            solver,
            verifier,
            projection,
            queries: 0,
            pending: vec![],
        }
    }
    /// The checker only sees the common base, globally learned clauses and
    /// the final implication. Temporary units never enter its database.
    pub fn ask(&mut self, assumptions: &[Lit], deadline: Instant) -> Result<Answer, String> {
        self.ask_before(assumptions, Some(deadline))
    }

    pub(crate) fn ask_before(
        &mut self,
        assumptions: &[Lit],
        deadline: Option<Instant>,
    ) -> Result<Answer, String> {
        let _span = crate::profile::start(crate::profile::Stage::Search);
        let units = &mut self.pending;
        units.clear();
        for &x in assumptions {
            let v = self
                .projection
                .dense
                .get(x.unsigned_abs() as usize)
                .copied()
                .unwrap_or(0);
            if v == 0 {
                return Err("assumption outside incremental projection".into());
            }
            units.push(v * x.signum());
        }
        let result = if let Some(s) = self.solver.as_mut() {
            // Reuse only consecutive levels whose decisions are requested
            // again. Implied literals at an earlier retained level are safe.
            let mut keep = 0;
            for &lit in units.iter() {
                let x = lit.unsigned_abs() as usize;
                if s.values[x] != lit {
                    break;
                }
                if s.level[x] <= keep {
                    continue;
                }
                if s.level[x] != keep + 1 || s.cause[x].is_some() {
                    break;
                }
                keep += 1;
            }
            if s.depth > keep {
                s.rewind(keep);
            }
            let mark = s.db.len();
            let end = drive(
                s,
                self.projection.base.iter(),
                deadline,
                None,
                units,
                self.queries == 0,
            );
            self.queries += 1;
            crate::profile::incremental(self.queries == 1, s.db.len() - mark, keep);
            let _proof = crate::profile::start(crate::profile::Stage::Proof);
            for id in mark..s.db.len() {
                if !self.verifier.step(&s.db[id]) {
                    return Err("invalid incremental learning".into());
                }
            }
            end
        } else {
            End::Conflict
        };
        match result {
            End::Open => Ok(Answer::Open),
            End::Conflict | End::Rejected => {
                let _proof = crate::profile::start(crate::profile::Stage::Proof);
                if matches!(result, End::Conflict) {
                    units.clear();
                    self.solver = None;
                }
                for u in units.iter_mut() {
                    *u = -*u;
                }
                if !self.verifier.implies(units) {
                    return Err("incremental refutation failed replay".into());
                }
                Ok(Answer::Unsat)
            }
            End::Model(model) => {
                if !units.iter().all(|&v| holds(&model, v)) {
                    return Err("unsatisfied temporary assumption".into());
                }
                Ok(Answer::Sat(model))
            }
        }
    }

    // A terminal difference is an asserted disjunction. Start free
    // decisions positive without adding units or affecting proof replay.
    pub(crate) fn prefer_positive(&mut self) {
        if let Some(search) = self.solver.as_mut() {
            search.phases = vec![true; search.values.len()];
        }
    }

    // A complete witness gives a branch preference only. It never
    // installs a unit or skips the next query's ordinary checks.
    pub fn prefer(&mut self, model: &[bool]) {
        if let Some(search) = self.solver.as_mut() {
            search.phases.clear();
            search.phases.extend_from_slice(model);
        }
    }

    /// A previously validated model for this immutable session is an
    /// immediate witness if every assumption (including the prefix) holds.
    pub fn covers(&self, model: &[bool], assumptions: &[Lit]) -> bool {
        assumptions.iter().all(|&x| {
            let id = self
                .projection
                .dense
                .get(x.unsigned_abs() as usize)
                .copied()
                .unwrap_or(0);
            id > 0 && model.get(id as usize).is_some_and(|&v| v == (x > 0))
        })
    }

    pub fn expand(&self, m: &[bool]) -> Vec<bool> {
        let mut full = Vec::new();
        self.expand_into(m, &mut full);
        full
    }

    // A worker may retain backing storage across witnesses, never a
    // previous valuation. Unprojected inputs must start false again.
    pub(crate) fn expand_into(&self, m: &[bool], full: &mut Vec<bool>) {
        full.clear();
        full.resize(self.projection.dense.len(), false);
        for (i, &j) in self.projection.original.iter().enumerate().skip(1) {
            full[j] = m[i];
        }
    }
}

// A worker sees a fixed formula and no mutable circuit state. Only an
// independently replayed refutation can close its original index.
pub fn refute_batch(
    batch: &[(usize, Formula)],
    jobs: usize,
    deadline: Instant,
    limit: std::time::Duration,
) -> Result<Vec<bool>, String> {
    let mut order: Vec<_> = (0..batch.len()).collect();
    order.sort_unstable_by_key(|&i| std::cmp::Reverse(batch[i].1.len()));
    let cursor = std::sync::atomic::AtomicUsize::new(0);
    let mut done = vec![false; batch.len()];
    std::thread::scope(|scope| -> Result<(), String> {
        let mut workers = vec![];
        for _ in 0..jobs.clamp(1, 8).min(batch.len()) {
            workers.push(scope.spawn(|| -> Result<Vec<usize>, String> {
                let mut proved = vec![];
                while let Some(&i) =
                    order.get(cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let (n, db) = &batch[i];
                    let stop = deadline.min(Instant::now() + limit);
                    if matches!(checked(*n, db, Some(stop))?, Verdict::Refuted(_)) {
                        proved.push(i);
                    }
                }
                Ok(proved)
            }));
        }
        for worker in workers {
            for i in worker.join().map_err(|_| "partition worker")?? {
                done[i] = true;
            }
        }
        Ok(())
    })?;
    Ok(done)
}

pub fn check(n: usize, base: &[Clause], trace: &[Clause]) -> bool {
    let _span = crate::profile::start(crate::profile::Stage::Proof);
    replay(&mut crate::rup::Checker::new(n, base), trace)
}
fn replay(db: &mut crate::rup::Checker, trace: &[Clause]) -> bool {
    for (i, row) in trace.iter().enumerate() {
        if !db.step(row) {
            return false;
        }
        if row.is_empty() {
            return i + 1 == trace.len();
        }
    }
    false
}

pub fn checked(n: usize, db: &[Clause], deadline: Option<Instant>) -> Result<Verdict, String> {
    // Elaboration may allocate millions of nodes while this local query
    // touches only a few. Use a bijection on the live variables only.
    if n > 4096 && db.len() < n / 4 {
        let span = crate::profile::start(crate::profile::Stage::Cnf);
        // Index by DIMACS number and clear only the touched entries. Workers
        // never share a remap, and the original signed literals are restored.
        thread_local! { static DENSE:std::cell::RefCell<Vec<Lit>> = const {std::cell::RefCell::new(Vec::new())}; }
        let mut original = vec![0];
        let compact: Formula = DENSE.with_borrow_mut(|ids| {
            if ids.len() <= n {
                ids.resize(n + 1, 0);
            }
            let rows = db
                .iter()
                .map(|row| {
                    row.iter()
                        .map(|&l| {
                            let index = &mut ids[l.unsigned_abs() as usize];
                            if *index == 0 {
                                *index = original.len() as Lit;
                                original.push(l.abs());
                            }
                            *index * l.signum()
                        })
                        .collect()
                })
                .collect();
            for &l in &original[1..] {
                ids[l as usize] = 0;
            }
            rows
        });
        drop(span);
        let count = original.len() - 1;
        // Never recurse on sparse-but-long clauses with no unused nodes.
        let result = solve_checked(count, &compact, deadline)?;
        return match result {
            Verdict::Refuted(mut proof) => {
                for l in proof.iter_mut().flatten() {
                    *l = original[l.unsigned_abs() as usize] * l.signum();
                }
                Ok(Verdict::Refuted(proof))
            }
            Verdict::Model(model) => {
                let mut map = vec![false; n + 1];
                for (i, &var) in original.iter().enumerate().skip(1) {
                    map[var as usize] = model[i];
                }
                if !db.iter().all(|row| row.iter().any(|&l| holds(&map, l))) {
                    return Err("compact model replay failed".into());
                }
                Ok(Verdict::Model(map))
            }
            Verdict::Open => Ok(Verdict::Open),
        };
    }
    solve_checked(n, db, deadline)
}

fn solve_checked(n: usize, db: &[Clause], deadline: Option<Instant>) -> Result<Verdict, String> {
    let result = solve(n, db, deadline);
    if let Verdict::Refuted(p) = &result {
        if !check(n, db, p) {
            return Err("internal proof did not replay".into());
        }
    }
    Ok(result)
}
impl CutBuffers {
    pub(crate) fn checked(
        &mut self,
        n: usize,
        db: &[Clause],
        deadline: Option<Instant>,
    ) -> Result<Verdict, String> {
        // The sweep numbers cut variables breadth-first from the mismatch.
        // Start at that boundary, then keep ordinary conflict reordering.
        let result = search(n, db.iter().map(Vec::as_slice), deadline, None, self, false);
        if let Verdict::Refuted(p) = &result {
            let _span = crate::profile::start(crate::profile::Stage::Proof);
            let verifier = if let Some(c) = &mut self.replay {
                c.restart(n, db);
                c
            } else {
                self.replay.insert(crate::rup::Checker::new(n, db))
            };
            if !replay(verifier, p) {
                return Err("internal proof did not replay".into());
            }
        }
        Ok(result)
    }
}
