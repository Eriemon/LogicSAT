"""Source-level CDCL probes and end-to-end RTL checks for isolated Linux builds."""
import argparse
import collections
from fractions import Fraction
import struct
import json
import os
from pathlib import Path
import shutil
import subprocess


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"unexpected source layout at {old[:72]!r}")
    return source.replace(old, new)


# Inject observations only in a separate copy. No answers or solver decisions are replaced.
BEFORE = r"""
        let mut shadow = Vec::new();
        assert_ne!(src, dst);
        for k in 0..self.spans.len() {
            let range = self.span(k);
            assert!(range.end <= self.data.len());
            shadow.push(self.data[range].to_vec());
        }
        let offset = pos - self.spans[src].start;
        let tail = offset + 1 == shadow[src].len();
        let growth = self.spans[dst].len == self.spans[dst].capacity;
        let moved = shadow[src].swap_remove(offset);
        shadow[dst].push(moved);
"""

AFTER = r"""
        for k in 0..self.spans.len() {
            let s = self.spans[k];
            assert!(s.len <= s.capacity);
            assert!(s.start + s.capacity as usize <= self.data.len());
            assert!(self.data[self.span(k)] == shadow[k][..]);
            for j in 0..k {
                let other = self.spans[j];
                if s.capacity > 0 && other.capacity > 0 {
                    assert!(s.start + s.capacity as usize <= other.start
                        || other.start + other.capacity as usize <= s.start);
                }
            }
        }
        println!("MOVE {} {}", tail as u8, growth as u8);
"""

# Rebuild the cut using explicit signed literals, not the production seen/count arrays.
UIP = r"""
impl Search {
    fn audit_cut(&self, id: usize, learned: &[Lit], back: usize, bump: f64, mut prior: Vec<f64>) -> Vec<f64> {
        let mut rank = vec![0usize; self.values.len()];
        for (k,&x) in self.log.iter().enumerate() { rank[x] = k+1; }
        let var = |l: Lit| l.unsigned_abs() as usize;
        let db = |id: usize| READ_ROW;
        // Keep root literals until their actual database reasons eliminate them.
        let emit = |tag: &str, xs: &[Lit]| {
            let mut line = String::from(tag);
            for &lit in xs { line.push_str(&format!(" {}", lit)); }
            println!("CERT {}", line);
        };
        let mut top = Vec::new();
        for &x in self.log.iter().rev() {
            if self.level[x] != self.depth { break; }
            top.push(-self.values[x]);
        }
        emit("TOP", &top);
        emit(&format!("START {}", id+1), db(id));
        let mut full = db(id).to_vec();
        let resolve = |row: &mut Vec<Lit>, x: usize, reason: &[Lit], tag: &str| {
            let pivot = -self.values[x];
            assert!(row.contains(&pivot) && reason.contains(&-pivot));
            let row_id = self.cause[x].expect("missing reason id");
            let mut data = vec![pivot, (row_id+1) as Lit];
            data.extend_from_slice(reason);
            emit(tag, &data);
            row.retain(|&l| l != pivot);
            for &l in reason {
                if l == -pivot { continue; }
                let y = var(l);
                assert!(rank[y] > 0 && rank[y] < rank[x]);
                assert_eq!(self.values[y], -l);
                if !row.contains(&l) { row.push(l); }
            }
        };
        let mut cut = Vec::new();
        for &l in db(id) {
            assert_eq!(self.values[var(l)], -l);
            if self.level[var(l)] != 0 && !cut.contains(&l) { cut.push(l); }
        }
        let mut before = self.log.len()+1;
        let mut steps = 0;
        loop {
            let mut latest = 0;
            let mut current = 0;
            for &l in &cut {
                let x = var(l);
                if self.level[x] == self.depth {
                    current += 1;
                    if rank[x] > rank[latest] { latest = x; }
                }
            }
            assert!(current > 0 && rank[latest] < before && rank[latest] > 0);
            if current == 1 {
                assert_eq!(learned[0], -self.values[latest]);
                break;
            }
            steps += 1;
            before = rank[latest];
            let reason = db(self.cause[latest].expect("non-UIP needs a reason"));
            assert!(reason.contains(&self.values[latest]));
            resolve(&mut full, latest, reason, "RESOLVE");
            println!("EXPECT {} {} {} {}", latest, prior[latest].to_bits(), bump.to_bits(), self.activity[latest].to_bits());
            prior[latest] += bump;
            cut.retain(|&l| var(l) != latest);
            for &l in reason {
                let x = var(l);
                if x == latest { continue; }
                assert!(rank[x] != 0 && rank[x] < before);
                assert_eq!(self.values[x], -l);
                if self.level[x] != 0 && !cut.contains(&l) { cut.push(l); }
            }
        }
        // All pivot variables and the surviving frontier were marked exactly once.
        for &l in &cut {
            let x = var(l);
            println!("EXPECT {} {} {} {}", x, prior[x].to_bits(), bump.to_bits(), self.activity[x].to_bits());
            prior[x] += bump;
        }
        assert_eq!(prior.len(), self.activity.len());
        for (predicted, observed) in prior.iter().zip(&self.activity) {
            assert!(predicted.to_bits() == observed.to_bits());
        }
        // A lower-level cause may use only still-marked variables. The
        // production pass clears every candidate, including retained ones.
        let low: Vec<_> = cut.iter().copied()
            .filter(|&l| self.level[var(l)] < self.depth).collect();
        let mut predicted = vec![learned[0]];
        let mut jump = 0;
        for (k, &l) in low.iter().enumerate() {
            let x = var(l);
            let drop = self.cause[x].is_some_and(|reason| {
                db(reason).iter().all(|&a| {
                    let y = var(a);
                    y == x || self.level[y] == 0 || low[k+1..].contains(&a)
                })
            });
            if !drop {
                let end = predicted.len();
                predicted.push(l);
                if self.level[x] > jump {
                    jump = self.level[x];
                    predicted.swap(1, end);
                }
            }
        }
        assert_eq!(predicted.as_slice(), learned);
        assert_eq!(jump, back);
        // Minimized literals must be justified by earlier members of the cut.
        for &l in &cut {
            if learned.contains(&l) { continue; }
            let x = var(l);
            let reason = db(self.cause[x].expect("removed decision"));
            assert!(reason.contains(&-l));
            for &a in reason {
                let y = var(a);
                if y != x {
                    assert!(rank[y] < rank[x] && rank[y] > 0);
                    assert_eq!(self.values[y], -a);
                    assert!(self.level[y] == 0 || cut.contains(&a));
                }
            }
        }
        for (k,&l) in learned.iter().enumerate() {
            assert!(cut.contains(&l) && !learned[..k].contains(&l));
            if k > 0 { assert!(self.level[var(l)] < self.depth); }
        }
        emit("ASSERT", &learned[..1]);
        println!("CERT BACK {}", back);
        loop {
            let mut x = 0;
            for &l in &full {
                let y = var(l);
                if !learned.contains(&l) && rank[y] > rank[x] { x = y; }
            }
            if x == 0 { break; }
            assert!(self.level[x] < self.depth);
            let reason = db(self.cause[x].expect("unjustified elimination"));
            resolve(&mut full, x, reason, "REDUCE");
        }
        assert!(full.iter().all(|l| learned.contains(l)));
        assert!(learned.iter().all(|l| full.contains(l)));
        emit(&format!("LEARN {}", self.db.len()+1), learned);
        let expected = learned[1..].iter().map(|&l| self.level[var(l)]).max().unwrap_or(0);
        assert_eq!(back, expected);
        if learned.len() > 1 { assert_eq!(self.level[var(learned[1])], back); }
        println!("UIP {} {} {} {}", steps, cut.len()-learned.len(), learned.len(), back);
        prior
    }
}

fn audit_input(capacity: usize, original: &[Clause]) {
    println!("CERT INIT {} {}", capacity, original.len());
    for source in original {
        let mut line = String::from("CERT INPUT");
        for &lit in source { line.push_str(&format!(" {}", lit)); }
        println!("{}", line);
    }
}

fn audit_line(tag: &str, xs: &[Lit]) {
    let mut line = String::from(tag);
    for &l in xs { line.push_str(&format!(" {}", l)); }
    println!("Q {}", line);
}

pub fn exercise_restart() {
    let mut buffers = CutBuffers::default();
    let mut reused = RUP_CHECKER::new(1, &[]);
    for n in [8usize, 2, 19, 3, 8] {
        let x = n as Lit;
        let impossible = vec![vec![1,x], vec![1,-x], vec![-1,x], vec![-1,-x]];
        let possible = vec![vec![-x], vec![1,x]];
        assert!(matches!(buffers.checked(n, &impossible, None).unwrap(), Verdict::Refuted(_)));
        assert!(matches!(buffers.checked(n, &possible, None).unwrap(), Verdict::Model(_)));
        let mut c = RUP_CHECKER::new(n, &impossible);
        assert!(c.implies(&[1]));
        c.restart(n, &possible);
        assert!(c.implies(&[-x]) && !c.implies(&[x]) && !c.implies(&[]));
        c.restart(n, &[vec![x]]);
        assert!(c.implies(&[x]) && !c.implies(&[-x]) && !c.implies(&[]));
        if n > 2 {
            let long = vec![1, -2, x];
            reused.restart(n, &[long.clone()]);
            assert!(reused.implies(&long));
            assert!(!reused.implies(&[1, -2, -x]));
            reused.restart(n, &[vec![-1, 2, -x]]);
            assert!(!reused.implies(&long));
            assert!(reused.implies(&[-1, 2, -x]));
        } else {
            reused.restart(n, &[]);
            assert!(!reused.implies(&[1, -2]));
        }
        println!("RESET {}", n);
    }
}

pub fn probe() {
    // Check both normalization failures before the successful search.
    for cnf in [vec![vec![1], vec![]], vec![vec![1, 1], vec![2, -2], vec![-1]]] {
        assert!(prepare(2, cnf.iter().map(Vec::as_slice), &mut CutBuffers::default()).is_none());
    }
    // Each pair forces x. Trying the default negative phase produces
    // one conflict per x, including a real threshold crossing in drive.
    let count = 6100usize;
    let mut clauses = Vec::new();
    for i in 1..=count {
        let x = i as Lit;
        let y = (count + i) as Lit;
        clauses.push(vec![x, y]);
        clauses.push(vec![x, -y]);
    }
    let base = clauses.iter().map(Vec::as_slice);
    let mut s = prepare(2*count, base.clone(), &mut CutBuffers::default()).unwrap();
    assert_eq!(s.activity[0], 0.0);
    assert!(s.activity[1..].iter().all(|&v| v == 2.0));
    match drive(&mut s, base, None, None, &[], false) {
        End::Model(m) => assert!((1..=count).all(|i| m[i])),
        _ => panic!("forced positive assignment must have a model"),
    }
    println!("STRESS_END");
    let truth = |m: &[bool], x: i32| m[x.unsigned_abs() as usize] == (x > 0);
    let mut seed = 918273645u32;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        let x = (seed % 8) as i32 + 1;
        if seed & 128 != 0 { -x } else { x }
    };
    for round in 0..96 {
        let mut base = Vec::new();
        for _ in 0..(14 + round % 31) {
            let mut row = Vec::new();
            while row.len() < 3 {
                let x = draw();
                if !row.contains(&x) && !row.contains(&-x) { row.push(x); }
            }
            base.push(row);
        }
        let pins = [1,2,3,4,5,6,7,8];
        println!("Q BEGIN {} {}", round, base.len());
        for c in &base { audit_line("CLAUSE", c); }
        let projection = Projection::new(8, base.clone(), &pins);
        audit_line("MAP", &projection.dense);
        let mut session = projection.session();
        let mut models = Vec::new();
        for mask in 0..256 {
            let model: Vec<bool> = (0..=8).map(|i| i != 0 && mask & (1 << (i-1)) != 0).collect();
            if base.iter().all(|r| r.iter().any(|&x| truth(&model,x))) { models.push(model); }
        }
        for q in 0..64 {
            let mut units = vec![if q < 32 {1} else {-1}];
            for _ in 0..q%6 { units.push(draw()); }
            match q % 11 {
                0 => units.clear(),
                1 => units = vec![1, -1],
                2 => units = vec![1, 1, 2],
                _ => {}
            }
            let expected = models.iter().any(|m| units.iter().all(|&x| truth(m,x)));
            if q == 0 {
                if !models.is_empty() {
                    println!("Q TIME {}", round);
                    assert!(matches!(session.ask_before(&units, Some(Instant::now())).unwrap(), Answer::Open));
                }
                assert!(session.ask_before(&[9], None).is_err());
                println!("Q INVALID 9");
            }
            if q == 32 && session.solver.is_some() {
                println!("Q TIME {}", round);
                assert!(matches!(session.ask_before(&[], Some(Instant::now())).unwrap(), Answer::Open));
            }
            audit_line(&format!("QUERY {} {}", round, q), &units);
            let observed = match session.ask_before(&units, None).unwrap() {
                Answer::Sat(m) => {
                    let model = session.expand(&m);
                    let signed = |bits: &[bool]| -> Vec<Lit> {
                        (1..bits.len()).map(|i| if bits[i] { i as Lit } else { -(i as Lit) }).collect()
                    };
                    audit_line("DENSEMODEL", &signed(&m));
                    audit_line("MODEL", &signed(&model));
                    assert!(models.contains(&model));
                    assert!(units.iter().all(|&x| truth(&model,x)));
                    true
                }
                Answer::Unsat => false,
                Answer::Open => panic!("unbounded tiny query returned open"),
            };
            println!("ANSWER {} {} {}", round, q, observed as u8);
            assert_eq!(expected, observed);
        }
    }
}
"""


def instrument(src, dst, is_rattle):
    shutil.copytree(src, dst)
    base = dst / "general" if is_rattle else dst
    ext = ".rt" if is_rattle else ".rs"
    for name in ("sat", "rup"):
        path = base / (name + ext)
        text = path.read_text()
        text = replace_once(text, "#[derive(Clone, Copy)]\nstruct Watch {",
                            "#[derive(Clone, Copy, PartialEq)]\nstruct Watch {")
        if name == "rup":
            # Compare live state to independent construction from the new
            # formula. Ignore allocator capacity and unused span storage.
            restart = text.index("    pub(crate) fn restart(")
            end = text.index("\n    }\n", restart)
            text = text[:end] + r"""
        let fresh = Checker::new(n, base);
        assert!(self.assigned == fresh.assigned && self.trail == fresh.trail);
        assert!(self.next == fresh.next && self.closed == fresh.closed);
        assert!(self.scratch == fresh.scratch && self.clauses.same_rows(&fresh.clauses));
        assert!(self.binary.same_buckets(&fresh.binary, len));
        assert!(self.watched.same_buckets(&fresh.watched, len));
        println!("REBUILT {} {}", n, base.len());""" + text[end:]
            if "fn compact_keys(" in text:
                text = replace_once(text, "        sort_keys(&mut self.scratch);", r"""
        let mut reference = self.scratch.clone();
        reference.sort_unstable();
        sort_keys(&mut self.scratch);
        assert!(self.scratch == reference);
        reference.dedup();
        let tautology = compact_keys(&mut self.scratch);
        assert!(self.scratch == reference);
        assert!(tautology == reference.windows(2).any(|w| w[0] ^ 1 == w[1]));""")
                text = replace_once(text, "if compact_keys(&mut self.scratch) {", "if tautology {")
        if name == "sat":
            text += r"""
impl<T: PartialEq> Rows<T> {
    pub(crate) fn same_rows(&self, other: &Self) -> bool {
        self.offsets == other.offsets && self.data == other.data
    }
}

impl<T: Copy + PartialEq> WatchLists<T> {
    pub(crate) fn same_buckets(&self, other: &Self, n: usize) -> bool {
        if self.spans.len() != n || other.spans.len() != n { return false; }
        for i in 0..n {
            if self.data[self.span(i)] != other.data[other.span(i)] { return false; }
        }
        true
    }
}
"""
            signature = "fn relocate(&mut self, src: usize, pos: usize, dst: usize) {"
            text = replace_once(text, signature, signature[:-1] + "where T: PartialEq {\n" + BEFORE)
            text = replace_once(text, "self.push(dst, watch);", "self.push(dst, watch);" + AFTER)
            # A cached true literal is useful only if it belongs to the
            # clause that installed it. Check both buckets before skipping.
            marker = "let Watch { id, other } = self.watches.data[i];"
            check = r"""
            {
                let clause = READ_WATCH;
                assert!(clause.len() >= 3 && clause.contains(&other));
                assert!(clause[0] == -lit || clause[1] == -lit);
                assert_ne!(clause[0].unsigned_abs(), clause[1].unsigned_abs());
                for &key in &clause[..2] {
                    let mut hits = 0;
                    for pos in self.watches.span(bucket(-key)) {
                        let cached = self.watches.data[pos];
                        if cached.id == id {
                            assert!(clause.contains(&cached.other));
                            hits += 1;
                        }
                    }
                    assert_eq!(hits, 1);
                }
                let hit = self.values[other.unsigned_abs() as usize] == other;
                println!("WATCH {} {} {} {}", id, lit, other, hit as u8);
            }"""
            read = "self.db.row(id as usize)" if is_rattle else "&self.db[id as usize][..]"
            text = replace_once(text, marker, marker + check.replace("READ_WATCH", read))
            # Observe the actual arithmetic separately from the reconstructed cut.
            if is_rattle:
                text = replace_once(text, "self.activity[x] += bump;", r"""
                println!("SLOT {}", x);
                let old = self.activity[x];
                self.activity[x] += bump;
                println!("ADD {} {} {}", old.to_bits(), bump.to_bits(), self.activity[x].to_bits());""")
                text = replace_once(text, "bump *= 1.035;", r"""
                bump *= 1.035;
                println!("GROW {} {}", actual_bump.to_bits(), bump.to_bits());""")
            else:
                add = "self.activity[x] = self.activity[x].add(bump);"
                text = replace_once(text, add, 'println!("SLOT {}", x);\n                ' + add)
                text = replace_once(text, "{ self + increment }", r"""{
                    let new = self + increment;
                    println!("ADD {} {} {}", self.to_bits(), increment.to_bits(), new.to_bits());
                    new
                }""")
                text = replace_once(text, "{ self * 1.035 }", r"""{
                    let new = self * 1.035;
                    println!("GROW {} {}", self.to_bits(), new.to_bits());
                    new
                }""")
            # Export source rows before normalization. During prepare, root
            # assignments are buffered until all database rows are available.
            text = replace_once(text, "    log: Vec<usize>,",
                                "    log: Vec<usize>,\n    tracking: bool,")
            text = replace_once(text, "        learned: Vec::new(),",
                                "        learned: Vec::new(),\n        tracking: false,")
            text = replace_once(text, "    s.log.clear();",
                                "    s.log.clear();\n    s.tracking = false;")
            text = replace_once(text, "    for c in base {", r"""
    let mut original = Vec::new();
    for c in base {
        original.push(c.to_vec());""")
            text = replace_once(text, "            [] => return None,", r"""
            [] => {
                audit_input(s.values.len(), &original);
                println!("CERT EMPTY 0");
                return None;
            },""")
            text = replace_once(text, "            if v == -l {\n                return None;", r"""
            if v == -l {
                audit_input(s.values.len(), &original);
                println!("CERT OPPOSE {}", l);
                return None;""")
            text = replace_once(text, "    Some(s)\n}", r"""
    audit_input(s.values.len(), &original);
    println!("CERT BASE {}", s.db.len());
    for row in s.db.iter() {
        let mut line = String::from("CERT ROW");
        for &lit in row { line.push_str(&format!(" {}", lit)); }
        println!("{}", line);
    }
    s.tracking = true;
    for &x in &s.log {
        println!("CERT PUSH {} {} {}", s.values[x], s.level[x], s.cause[x].map_or(0, |i| i+1));
    }
    Some(s)
}""")
            text = replace_once(text, "        self.log.push(x);", r"""
        self.log.push(x);
        if self.tracking {
            println!("CERT PUSH {} {} {}", self.values[x], self.level[x],
                     self.cause[x].map_or(0, |i| i+1));
        }""")
            rewind = "self.depth = to;" if is_rattle else "self.log.truncate(end);"
            if not is_rattle and "self.log.resize(end, 0);" in text:
                rewind = "self.log.resize(end, 0);"
            text = replace_once(text, rewind, rewind + r"""
        println!("CERT REWIND {} {}", self.depth, self.log.len());""")
            text = replace_once(text, "            if count == 0 {", r"""
            println!("CERT PICK {} {} {} {}", -self.values[pivot], cursor, count, id+1);
            if count == 0 {""")
            # Observe the production order before any compaction or watch swap.
            text = replace_once(text, "        let mut back = 0;", r"""
        let mut pre = String::from("CERT PRE");
        for &l in row.iter() { pre.push_str(&format!(" {}", l)); }
        println!("{}", pre);
        let mut back = 0;""")
            cut = "let (row, back) = s.resolve(id, bump);"
            snapshot = "let before = s.activity.clone();\n            "
            text = replace_once(text, cut, snapshot + cut +
                                "\n            let mut shadow = s.audit_cut(id, &row, back, bump, before);")
            text = replace_once(text, "s.rewind(back);", r"""
            let actual_bump = bump;
            let prior_scale = if bump * 1.035 > 1e90 { s.activity.clone() } else { Vec::new() };
            s.rewind(back);""")
            inserted = "let why = s.insert(&row);"
            text = replace_once(text, inserted, r"""
            if shadow_bump * 1.035 > 1e90 {
                for (index, (source, observed)) in prior_scale.iter().zip(&s.activity).enumerate() {
                    println!("INDEX {}", index);
                    println!("SCALE {} {}", source.to_bits(), observed.to_bits());
                }
            }
            let prior_insert: Vec<_> = row.iter().map(|lit| s.activity[lit.unsigned_abs() as usize]).collect();
            """ + inserted + r"""
            let stored = s.db.iter().nth(why).expect("inserted clause missing");
            assert!(stored == row.as_slice());
            let mut line = format!("CERT PUBLISHED {}", why+1);
            for &lit in stored { line.push_str(&format!(" {}", lit)); }
            println!("{}", line);
            assert_eq!(actual_bump.to_bits(), shadow_bump.to_bits());
            shadow_bump *= 1.035;
            if shadow_bump > 1e90 {
                for score in &mut shadow { *score *= 1e-90; }
                shadow_bump *= 1e-90;
            }
            for (&lit, source) in row.iter().zip(prior_insert) {
                let x = lit.unsigned_abs() as usize;
                println!("INDEX {}", x);
                println!("INSERT {} {}", source.to_bits(), s.activity[x].to_bits());
                shadow[x] += 1.0;
            }
            assert_eq!(bump.to_bits(), shadow_bump.to_bits());
            assert_eq!(shadow.len(), s.activity.len());
            for (a,b) in shadow.iter().zip(&s.activity) { assert_eq!(a.to_bits(),b.to_bits()); }
            println!("BUMP {} {}", actual_bump.to_bits(), bump.to_bits());
            """)
            text = replace_once(text, "let mut bump = 1.0;",
                                "let mut bump = 1.0; let mut shadow_bump = 1.0f64; let mut due = reorder;")
            text = replace_once(text, "if reorder {", "assert_eq!(reorder,due); if reorder {")
            text = replace_once(text, "reorder = s.db.len() % 64 == 0;",
                                "due = (why+1) % 64 == 0; reorder = s.db.len() % 64 == 0;")
            text = replace_once(text, "reorder = false;", r"""
            for pair in s.order.windows(2) {
                let (a,b) = (pair[0],pair[1]);
                assert!(s.activity[a] > s.activity[b] ||
                    (s.activity[a] == s.activity[b] && a < b));
            }
            println!("SORT {}", s.db.len());
            due = false;
            reorder = false;""")
            select = "let result = if let Some(s) = self.solver.as_mut() {"
            text = replace_once(text, select, 'audit_line("DENSE", units);\n        ' + select)
            branch = "match result {\n            End::Open => Ok(Answer::Open),"
            text = replace_once(text, branch, """println!("Q END {}", match &result {
            End::Model(_) => 1, End::Conflict => 2, End::Rejected => 3, End::Open => 4,
        });
        """ + branch)
            prefix = "if s.depth > keep {"
            check = """for k in 1..=keep {
                assert!(s.log.iter().any(|&v| {
                    s.level[v] == k && s.cause[v].is_none() && units.contains(&s.values[v])
                }));
            }
            println!("KEEP {}", keep);
            """
            text = replace_once(text, prefix, check + prefix)
            probe = UIP.replace("RUP_CHECKER", "crate::general::rup::Checker" if is_rattle else "crate::rup::Checker")
            text += probe.replace("READ_ROW", "self.db.row(id)" if is_rattle else "&self.db[id][..]")
        path.write_text(text)
    if is_rattle:
        with (dst / "general.rt").open("a") as stream:
            stream.write("\npub fn run_probe() { sat::probe(); }\npub fn run_restart() { sat::exercise_restart(); }\n")
    main = dst / ("main" + ext)
    signature = "fn main() {" if is_rattle else "fn main() -> ExitCode {"
    call = "general::run_probe(); return;" if is_rattle else "sat::probe(); return ExitCode::SUCCESS;"
    restart = "general::run_restart(); return;" if is_rattle else "sat::exercise_restart(); return ExitCode::SUCCESS;"
    main.write_text(replace_once(main.read_text(), signature, signature +
        '\n    if std::env::args().nth(1).as_deref() == Some("--probe-restart") { ' + restart + ' }' +
        '\n    if std::env::args().nth(1).as_deref() == Some("--probe") { ' + call + ' }'))


def prepare(root, out):
    out.mkdir()
    for lang in ["rust", "rattle"]:
        (out / lang).mkdir()
        instrument(root / lang / "src", out / lang / "src", lang == "rattle")
    for f in ["Cargo.toml", "Cargo.lock"]:
        shutil.copyfile(root / "rust" / f, out / "rust" / f)


def units(bits):
    """Decode finite nonnegative binary64 as an integer times 2**-1074."""
    exponent, fraction = divmod(bits, 1 << 52)
    if not 0 <= exponent < 2047:
        raise ValueError(("invalid score", bits))
    return fraction if exponent == 0 else ((1 << 52) | fraction) << (exponent - 1)


def rounded(n, k):
    """Round n/2**k to the binary64 grid using integer ties-to-even."""
    shift = max(0, n.bit_length() - 53 - k)
    d = 1 << (k + shift)
    q, r = divmod(n, d)
    if 2 * r > d or (2 * r == d and q % 2):
        q += 1
    return q << shift


def compact_trace(lines):
    """Run-length encode consecutive decisions with a unit literal stride."""
    start = None
    count = 0
    stride = 0
    for line in lines:
        candidate = None
        if line.startswith("PUSH ") and line.endswith(" 0"):
            _, lit, level, _ = line.split()
            candidate = int(lit), int(level)
        if start is not None:
            if candidate is not None:
                step = candidate[0] - start[0] if count == 1 else stride
                if (abs(step) == 1 and candidate[0] == start[0] + count * step
                        and candidate[1] == start[1] + count):
                    stride = step
                    count += 1
                    continue
            if count == 1:
                yield f"PUSH {start[0]} {start[1]} 0"
            else:
                yield f"RUN {start[0]} {start[1]} {stride} {count}"
            start = None
        if candidate is None:
            yield line
        else:
            start, count = candidate, 1
    if start is not None:
        if count == 1:
            yield f"PUSH {start[0]} {start[1]} 0"
        else:
            yield f"RUN {start[0]} {start[1]} {stride} {count}"


def expanded_trace(lines):
    for line in lines:
        if line.startswith("RUN "):
            start, depth, step, count = map(int, line.split()[1:])
            for k in range(count):
                yield f"PUSH {start+k*step} {depth+k} 0"
        else:
            yield line


def certificate_events(stream):
    # Preserve the physical order of watch edits relative to assignments,
    # conflict analysis and backtracking. WATCH is also kept separately.
    for line in stream:
        if line.startswith("CERT "):
            yield line[5:].rstrip("\n")
        elif line.startswith("WATCH "):
            yield line.rstrip("\n")


def split_trace(output):
    with output.open() as f:
        cert = list(compact_trace(certificate_events(f)))
    with output.open() as f:
        raw = certificate_events(f)
        for actual, decoded in zip(raw, expanded_trace(cert), strict=True):
            if actual != decoded:
                raise ValueError("lossy trail encoding")
    with output.open() as f:
        events = [line.rstrip("\n") for line in f if not line.startswith(("CERT ", "Q "))]
    return cert, events


def audit_sessions(output, certificates, events):
    # Read only the incremental suffix. Long stress runs are certified by
    # the common conflict checker and must end before the first session.
    queries = []
    with output.open() as stream:
        for line in stream:
            if line == "STRESS_END\n":
                break
        else:
            raise ValueError("missing stress boundary")
        for line in stream:
            if line.startswith(("Q ", "CERT ", "ANSWER ", "KEEP ", "WATCH ")):
                queries.append(line.rstrip("\n"))

    raw = list(certificate_events(queries))
    first_learning = next(i for i, x in enumerate(certificates) if x.startswith("LEARN "))
    first = next(i for i in range(first_learning, len(certificates)) if certificates[i].startswith("INIT "))
    if list(expanded_trace(certificates[first:])) != raw:
        raise ValueError("unbound session trace")
    if [line for line in queries if line.startswith(("KEEP ", "ANSWER "))] != [
            line for line in events if line.startswith(("KEEP ", "ANSWER "))]:
        raise ValueError("score and session streams disagree")

    def signed(x):
        return (1 if x > 0 else -1) * dense[abs(x)]

    def require(ok, message):
        if not ok:
            raise ValueError(message)

    round_id = -1
    query_id = 64
    phase = "idle"
    inputs = []
    trail = []
    retained = None
    timed = False
    query_events = {"BEGIN", "CLAUSE", "MAP", "INVALID", "TIME", "QUERY", "DENSE",
                    "END", "DENSEMODEL", "MODEL"}
    state_events = {"INIT", "INPUT", "BASE", "ROW", "PUSH", "REWIND", "PICK", "PRE",
                    "TOP", "START", "RESOLVE", "ASSERT", "BACK", "REDUCE", "LEARN", "PUBLISHED"}
    for line in queries:
        kind, *fields = line.split()
        tag = kind
        if tag in ("Q", "CERT"):
            require(bool(fields), "missing subevent")
            kind = fields.pop(0)
            require(kind in (query_events if tag == "Q" else state_events), "wrong event origin")
        else:
            require(tag in ("ANSWER", "KEEP", "WATCH"), "wrong event origin")
        if timed and phase == "run" and tag in ("CERT", "WATCH"):
            require(kind == "REWIND" and retained is not None, "search after deadline")
        nums = list(map(int, fields))
        if kind == "BEGIN":
            require(phase == "idle" and query_id == 64 and nums[0] == round_id + 1,
                    "unfinished session")
            round_id, size = nums
            query_id = 0
            base = []
            inputs = []
            trail = []
            active = True
            saw_invalid = False
            saw_timeout = False
            phase = "base"
        elif kind == "CLAUSE":
            require(phase == "base" and nums and all(1 <= abs(x) <= 8 for x in nums), "bad clause")
            base.append(nums)
        elif kind == "MAP":
            dense = nums
            order = list(dict.fromkeys([abs(l) for row in base for l in row] + list(range(1, 9))))
            require(phase == "base" and len(base) == size and
                    dense == [0] + [order.index(x)+1 for x in range(1,9)], "bad projection")
            models = [{x if bits & (1 << (x-1)) else -x for x in range(1,9)} for bits in range(256)]
            models = [m for m in models if all(m.intersection(row) for row in base)]
            phase = "init"
        elif kind == "INIT":
            require(phase == "init" and nums == [9,size], "unexpected session database")
            phase = "inputs"
        elif kind == "INPUT":
            require(phase == "inputs", "unexpected session input")
            inputs.append(nums)
        elif kind == "BASE":
            require(phase == "inputs" and inputs == [[signed(x) for x in r] for r in base],
                    "wrong local database")
            phase = "idle"
        elif kind == "INVALID":
            require(phase == "idle" and query_id == 0 and not saw_invalid and nums == [9],
                    "bad invalid pin event")
            saw_invalid = True
        elif kind in ("QUERY", "TIME"):
            timed = kind == "TIME"
            require(phase == "idle" and nums[0] == round_id, "unexpected query")
            if timed:
                require(active and not saw_timeout and len(nums) == 1 and
                        (query_id == 32 or (query_id == 0 and models and not saw_invalid)),
                        "unrequested timeout")
                saw_timeout = True
                units = []
            else:
                require(nums[1] == query_id and query_id < 64, "wrong query order")
                due = (query_id == 0 and bool(models)) or (query_id == 32 and active)
                require(saw_timeout == due and saw_invalid, "missing timeout or invalid pin check")
                saw_timeout = False
                units = nums[2:]
            phase = "map"
        elif kind == "DENSE":
            require(phase == "map" and all(1 <= abs(x) <= 8 for x in units) and
                    nums == [signed(x) for x in units], "wrong dense assumptions")
            local = nums
            phase = "keep" if active else "run"
        elif kind == "KEEP":
            require(phase == "keep", "unexpected retained prefix")
            assigned = {abs(l): (l,d,r) for l,d,r in trail}
            keep = 0
            for l in local:
                old, depth, reason = assigned.get(abs(l), (0,0,0))
                if old != l:
                    break
                if depth <= keep:
                    continue
                if depth != keep + 1 or reason:
                    break
                keep += 1
            require(nums == [keep], "incorrect retained prefix")
            retained = keep if trail and trail[-1][1] > keep else None
            phase = "run"
        elif kind == "REWIND":
            depth, n = nums
            require(phase == "run" and active and (retained is None or depth == retained) and
                    0 <= n <= len(trail), "wrong rewind")
            del trail[n:]
            retained = None
        elif kind == "PUSH":
            require(phase == "run" and active and retained is None, "assignment outside live query")
            trail.append(tuple(nums))
        elif kind == "END":
            end, = nums
            require(phase == "run" and retained is None and (active or end == 2), "unexpected return")
            if timed:
                require(end == 4, "timeout returned decision")
                phase = "idle"
            else:
                feasible = any(set(units) <= m for m in models)
                require((end == 1 and feasible) or (end == 2 and not models) or
                        (end == 3 and not feasible and active), "unsound incremental verdict")
                if end == 3:
                    current = {abs(l): l for l, _, _ in trail}
                    mismatch = next((l for l in local if current.get(abs(l)) != l), None)
                    require(mismatch is not None and current.get(abs(mismatch)) == -mismatch,
                            "missing conflicting assumption")
                if end == 2:
                    active = False
                phase = "densemodel" if end == 1 else "answer"
        elif kind == "DENSEMODEL":
            require(phase == "densemodel" and [abs(x) for x in nums] == list(range(1,9)) and
                    set(local) <= set(nums) and {e[0] for e in trail} <= set(nums), "bad local model")
            full = {x if dense[x] in nums else -x for x in range(1,9)}
            phase = "model"
        elif kind == "MODEL":
            require(phase == "model" and len(nums) == 8 and set(nums) == full and
                    full in models and set(units) <= full, "wrong expanded witness")
            phase = "answer"
        elif kind == "ANSWER":
            require(phase == "answer" and nums == [round_id,query_id,int(end == 1)], "bad answer")
            query_id += 1
            phase = "idle"
        elif kind == "ROW":
            require(phase == "idle" and query_id == 0, "unexpected base row")
        else:
            require(phase == "run" and active and retained is None, "event outside active search")
    require((round_id,query_id,phase) == (95,64,"idle"), "truncated incremental trace")
    output.with_suffix(".queries").write_text("\n".join(queries) + "\n")


def verify_probe(exe, output):
    stats = collections.Counter()
    restart = subprocess.run([exe, "--probe-restart"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             check=True, timeout=30, text=True)
    resets = [l for l in restart.stdout.splitlines() if l.startswith("RESET ")]
    if resets != [f"RESET {n}" for n in (8, 2, 19, 3, 8)]:
        raise ValueError("incomplete checker restart sequence")
    rebuilt = [l for l in restart.stdout.splitlines() if l.startswith("REBUILT ")]
    if len(rebuilt) != 23:
        raise ValueError(f"expected 23 state comparisons, observed {len(rebuilt)}")
    output.with_suffix(".restart").write_text(restart.stdout)
    answers = {}
    with output.open("x") as stream:
        subprocess.run([exe, "--probe"], stdout=stream, stderr=subprocess.STDOUT,
                       check=True, timeout=120)
    stress = True
    previous = 1.0
    slots = set()
    additions = {}
    inserted = set()
    scale_index = 0
    index = None
    awaiting = False
    growth = None
    learned_length = None
    certificates, events = split_trace(output)
    audit_sessions(output, certificates, events)
    learned_rows = [list(map(int, l.split()[2:])) for l in certificates if l.startswith("LEARN ")]
    published = [list(map(int, l.split()[2:])) for l in certificates if l.startswith("PUBLISHED ")]
    if learned_rows != published:
        raise ValueError("learned rows do not match inserted rows")
    widths = []
    positions = []
    jumps = []
    marked = set()
    capacity = 0
    for line in certificates:
        if line.startswith("INIT "):
            capacity = int(line.split()[1])
        elif line.startswith("PRE "):
            if marked:
                raise ValueError("duplicate unminimized row")
            marked.update(abs(int(l)) for l in line.split()[1:])
        elif line.startswith("RESOLVE "):
            marked.add(abs(int(line.split()[1])))
        elif line.startswith("BACK "):
            jumps.append(int(line.split()[1]))
        elif line.startswith("LEARN "):
            positions.append(marked)
            marked = set()
            if capacity < 1:
                raise ValueError("missing assignment table")
            widths.append(capacity)
    expected_scales = 0
    for line in events:
        event, *fields = line.split()
        nums = list(map(int, fields))
        if awaiting and event != "ADD":
            raise ValueError("missing activity addition")
        if index is not None and event not in ("SCALE", "INSERT"):
            raise ValueError("missing score at index")
        if event == "INDEX":
            index, = nums
        elif event == "EXPECT":
            var, *values = nums
            if additions.pop(var, None) != values:
                raise ValueError(("score does not match independent cut", var))
        elif event == "SLOT":
            slot, = nums
            conflict = stats["bumps"]
            if conflict >= len(widths) or slot >= widths[conflict]:
                raise ValueError("activity variable outside assignment table")
            if learned_length is not None or slot < 1 or slot in slots:
                raise ValueError(("invalid or duplicate slot", slot))
            slots.add(slot)
            awaiting = True
        elif event == "GROW":
            if additions:
                raise ValueError("unexpected score slots")
            old, new = nums
            if learned_length is None or growth is not None or rounded(units(old)*4661225614328463, 52) != units(new):
                raise ValueError(("invalid growth", nums))
            expected_scales = widths[stats["bumps"]] if units(new) > 8843436600416711 << 1320 else 0
            growth = old
            stats["grow_bump"] += 1
        elif event in ("ADD", "INSERT", "SCALE"):
            if event != "ADD" and growth is None:
                raise ValueError(("score update before growth", event))
            if event == "ADD":
                if not awaiting:
                    raise ValueError("addition without slot")
                additions[slot] = nums
                awaiting = False
            elif event == "SCALE":
                if index != scale_index or inserted or scale_index >= expected_scales:
                    raise ValueError(("scale order", index, scale_index))
                scale_index += 1
            elif index not in slots or index in inserted:
                raise ValueError(("unexpected learned variable", index))
            else:
                if index != abs(learned_rows[stats["bumps"]][len(inserted)]):
                    raise ValueError("score index outside learned order")
                inserted.add(index)
            index = None
            before, *args, actual = map(units, nums)
            if event == "SCALE":
                expected = rounded(before * 4586997231980143, 351)
            else:
                expected = rounded(before + (args[0] if event == "ADD" else 1 << 1074), 0)
            if expected != actual:
                raise ValueError((event, nums, expected, actual))
            stats[event.lower()] += 1
        elif event == "BUMP":
            if scale_index != expected_scales:
                raise ValueError(("missing scale operation", scale_index, expected_scales))
            if len(inserted) != learned_length:
                raise ValueError(("incomplete learned clause", len(inserted), learned_length))
            learned_length = None
            if growth != nums[0] or not slots or not inserted or additions:
                raise ValueError(("bad conflict sequence", nums))
            growth = None
            slots.clear()
            inserted.clear()
            scale_index = 0
            exact = rounded(units(nums[0]) * 4661225614328463, 52)
            if exact > 8843436600416711 << (246 + 1074):
                exact = rounded(exact * 4586997231980143, 351)
            if exact != units(nums[1]):
                raise ValueError(("increment bit mismatch", nums))
            old, new = (struct.unpack(">d", x.to_bytes(8, "big"))[0] for x in nums)
            if stress and previous != old:
                raise ValueError("discontinuous bump")
            # Each operation rounds once after an exact rational product.
            expected = float(Fraction(old) * Fraction(1.035))
            if expected > 1e90:
                expected = float(Fraction(expected) * Fraction(1e-90))
                stats["rescaled"] += 1
            if expected != new:
                raise ValueError((old, new, expected))
            previous = new
            stats["bumps"] += 1
        elif event == "SORT":
            if stress and nums[0] % 64 != 0:
                raise ValueError(("unexpected reorder", nums))
            stats["sorted"] += 1
        elif event == "STRESS_END":
            if stats["sorted"] != 18300 // 64 - 12200 // 64:
                raise ValueError(("incomplete sorting schedule", stats))
            if stats["scale"] != 12201 or stats["add"] != 12200 or stats["insert"] != 6100:
                raise ValueError(("incomplete score log", stats))
            if not stress or stats["bumps"] != 6100 or not stats["rescaled"]:
                raise ValueError("incomplete rescale stress run")
            stress = False
        elif event == "WATCH":
            _, _, _, hit = nums
            stats["long_visits"] += 1
            stats["blocker_hits"] += hit
        elif event == "MOVE":
            stats["move"] += 1
            stats["tail" if nums[0] else "hole"] += 1
            stats["grow" if nums[1] else "spare"] += 1
        elif event == "UIP":
            steps, reduced, length, back = nums
            conflict = stats["bumps"]
            if slots != positions[conflict] or jumps[conflict] != back:
                raise ValueError("score variables or backjump disagree with derivation")
            if learned_length is not None or growth is not None or additions:
                raise ValueError("duplicate UIP or missing cut records")
            if min(nums) < 0 or length == 0 or len(slots) != steps + reduced + length:
                raise ValueError(("invalid conflict accounting", len(slots), nums))
            learned_length = length
            stats["learn"] += 1
            stats["pivots"] += steps
            stats["minimized"] += reduced
            stats["backjump"] += int(back > 0)
            stats["unit"] += int(length == 1)
        elif event == "KEEP":
            stats["retained"] += int(nums[0] > 0)
        elif event == "ANSWER":
            case, query, yes = nums
            if yes not in (0, 1):
                raise ValueError("non-boolean session result")
            if (case, query) in answers:
                raise ValueError("duplicate session result")
            answers[case, query] = yes
            stats["sat" if yes else "unsat"] += 1
        else:
            raise ValueError(line)
    if stats["bumps"] != len(widths) or learned_length is not None or awaiting or index is not None or slots or growth is not None or stress or stats["bumps"] != stats["learn"]:
        raise ValueError("missing activity updates")
    if set(answers) != {(r, q) for r in range(96) for q in range(64)}:
        raise ValueError("incomplete session results")
    for key in ("long_visits", "blocker_hits", "tail", "hole", "grow", "spare", "pivots", "minimized", "backjump", "retained", "sat", "unsat"):
        if stats[key] == 0:
            raise ValueError(f"unexercised {key}")
    if sum(l.startswith("LEARN ") for l in certificates) != stats["learn"]:
        raise ValueError("incomplete resolution certificates")
    output.with_suffix(".cert").write_text("\n".join(certificates) + "\n")
    scores = [s for s in events if not s.startswith("WATCH ")]
    output.with_suffix(".scores").write_text("\n".join(scores) + "\n")
    output.with_suffix(".watch").write_text("".join(s + "\n" for s in events if s.startswith("WATCH ")))
    return answers, stats


def rtl_inputs():
    expr = "s ? (a ^ b) : (a & b)"
    plain = f"assign y = {expr};"
    rows = {"direct": plain, "line": "// real comment /* \n" + plain,
            "block": "/* real comment // */ " + plain,
            "attribute": '(* tag = "a*)b" *) wire [3:0] t; assign t=a; ' + plain,
            "quoted_field": '(* tag = "a, anyseq, b" *) wire [3:0] t; assign t=a; assign y=s ? t^b : t&b;',
            "string_line": 'localparam P="//"; ' + plain,
            "string_block": 'localparam P="/*"; ' + plain,
            "string_escape": r'localparam P="a\"//b"; ' + plain,
            "macro": '\n`define CHOOSE(x,z) ((x) ^ (z))\nassign y=s ? `CHOOSE(a,b) : a&b;',
            "include": '\n`include "logic.vh"\nassign y=s ? `XVAL : a & b;',
            "conditional": '\n`define ENABLED\n`ifdef ENABLED\n' + plain +
                           '\n`else\nassign y=0;\n`endif\n',
            "join": "assign y=s ? {a[3:2]^b[3:2],a[1:0]^b[1:0]} : a & b;",
            "precedence": "assign y=s ? a ^ b & 4'hf : a & b | 4'b0;",
            "generate": "genvar i; generate for(i=0;i<4;i=i+1) begin : bitwise "
                        "assign y[i]=s ? a[i]^b[i] : a[i]&b[i]; end endgenerate",
            "instance": "helper #(.W(4)) u(.a(a), .b(b), .s(s), .y(y));",
            "function": "function [3:0] parity; input [3:0] x,z; begin parity=x^z; end endfunction "
                        "assign y=s ? parity(a,b) : a & b;",
            "case": "reg [3:0] t; always @* begin case(s) 1'b1: t=a^b; default: t=a&b; endcase end assign y=t;",
            "loop": "integer i; reg [3:0] t; always @* begin for(i=0;i<4;i=i+1) "
                    "t[i]=s ? a[i]^b[i] : a[i]&b[i]; end assign y=t;",
            "array": "wire [3:0] t[0:1]; assign t[0]=a&b; assign t[1]=a^b; assign y=t[s];",
            "shift": "assign y=s ? ((a^b)<<0) : (a&b)>>0;",
            "signed": "wire signed [3:0] t; assign t=a; assign y=s ? (t^b) : (t&b);"}
    rows["escaped_sign"] = (r"wire \a's ; assign \a's =s; wire [1:0] t; assign t=\a's ; " +
                            f"assign y=({expr}) ^ (t=={{1'b0,s}} ? 4'h0 : 4'hf);")
    rows["continued"] = ('wire [23:0] t; assign t="A' + chr(92) + '\nB"; ' +
                         f"assign y=({expr}) ^ (t==24'h4142 ? 4'h0 : 4'hf);")
    rows["header_space"] = '\n`include "a b.vh"\n'
    rows["flat_arms"] = ("reg [3:0] t; always @* case({a[0],s}) "
                         "2'd0: t=a&b; 2'd1: t=a^b; 2'd2: t=a&b; 2'd3: t=a^b; endcase assign y=t;")
    rows["mixed_arms"] = ("reg [3:0] t,u; always @* begin t=0;u=0;case(s) "
                          "1'b0: t=a&b; default: u=a^b; endcase end assign y=t|u;")
    rows["prior_arms"] = ("reg [3:0] t; always @* begin t=a&b;case(s) "
                          "1'b1: t=a^b; endcase end assign y=t;")
    # A high bit must survive until the context actually truncates it.
    for key, condition in {
        "based_hex": "| 'h100000000", "based_oct": "| 'o40000000000",
        "based_dec": "| 'd4294967296", "based_signed": "'shF == -1",
        "wide_bits": "$bits('h0000000001) == 40",
        "decimal_bits": "$bits('sd4294967296) == 34",
        "signed_limit": "$bits(2147483648) == 33",
        "fixed_width": "(32'h100000000 == 0)",
    }.items():
        rows["width_" + key] = f"assign y = ({expr}) ^ (({condition}) ? 4'h0 : 4'hf);"
    for kind, limit in [("hex", "'h100000000"), ("dec", "'d4294967296"),
                        ("sized", "33'h100000000"), ("unsigned", "32'hffffffff")]:
        rows["width_loop_" + kind] = (
            "reg [3:0] t; integer i; always @* begin t=(" + expr + "); "
            "for(i=1;i>" + limit + ";i=i-1) t=~t; end assign y=t;")
    rows["width_case"] = ("reg [3:0] t; always @* case ({28'hfffffff,a}+1'b1) "
                          "0: t=~("+expr+"); 2147483648: t=0; default: t=("+expr+"); "
                          "endcase assign y=t;")
    rows["width_shadow"] = ("reg [1:0] i; reg [3:0] t; always @* begin i=2; t=~(" + expr +
                            "); for(integer i=-1; i<0; i=i+1) t=~t; end "
                            "assign y = t ^ (i==2 ? 4'h0 : 4'hf);")
    rows["descending"] = ("genvar i; generate for(i=3; i>=0; i=i-1) begin: k "
                          "assign y[i]=s ? a[i]^b[i] : a[i]&b[i]; end endgenerate")
    rows["unordered"] = ("reg [3:0] t; always @* case ({s,a[0]}) "
                         "2'd2: t=a^b; 2'd0: t=a&b; 2'd2: t=0; 2'd3: t=a^b; "
                         "default: t=a&b; endcase assign y=t;")
    rows["mixed_width"] = ("reg [3:0] t; always @* case(s) "
                           "2'd2: t=0; 1'b1: t=a^b; 3'd1: t=0; default: t=a&b; "
                           "endcase assign y=t;")
    rows["macro_space"] = ('\n`define MSG "A  B"\nwire [31:0] t; assign t=`MSG; '
                          f"assign y=({expr}) ^ (t==32'h41202042 ? 4'h0 : 4'hf);")
    rows["inline_elsif"] = ('\n`define ON 1\nreg [3:0] t; always @* begin t=~('+expr+');\n'
                             '`ifdef OFF\n t=4\'h0;\n`elsif ON t='+expr+';\n`endif end assign y=t;')
    rows["inline_chain"] = ('\n`define ON 1\nassign y=`ifdef OFF 0 `elsif ON ('+expr+
                            ') `else 1 `endif ;')
    rows["elsif"] = ('\n`define ON 1\n`ifdef OFF\nassign y=0;\n`elsif ON\n' + plain +
                     '\n`elsif ON\nassign y=1;\n`else\nassign y=2;\n`endif\n')
    rows["nested_disabled"] = ('\n`define ON 1\n`ifndef ON\n`ifdef OFF\nassign y=1;\n'
                               '`elsif ON\nassign y=2;\n`endif\n`else\n' + plain + '\n`endif\n')
    for key, string, code in (("newline", r'\n', "0a"), ("tab", r'\t', "09"),
                              ("slash", r'\\', "5c"), ("quote", r'\"', "22"),
                              ("octal", r'\101', "41")):
        rows["literal_" + key] = ('wire [7:0] t; assign t="' + string + '"; ' +
                                  f"assign y=({expr}) ^ (t==8'h{code} ? 4'h0 : 4'hf);")
    for tag in ("//", "/*", "(*", "*)"):
        ident = "\\x" + tag + "z "
        rows["escape_" + tag.encode().hex()] = (
            f"wire [3:0] {ident}; assign {ident}=a; assign y=s ? {ident}^b : {ident}&b;")
    header = "module m(input [3:0] a, input [3:0] b, input s, output [3:0] y);\n"
    helper = "module helper #(parameter W=1)(input [W-1:0] a,b,input s,output [W-1:0] y); "
    for name, body in rows.items():
        rtl = header + body + "\nendmodule\n"
        if name == "instance":
            rtl += helper + plain + " endmodule\n"
        yield name, rtl
    # A delimiter inside an attribute comment cannot inject an assignment.
    yield "comment_end", (header + "(* tag=1 /* *) assign y=" + expr +
                          "; // */ *) wire t; assign y=~(" + expr + ");\nendmodule\n")
    for k in (1, 17, 83, 128, 257, 383, 510, 511):
        yield f"sparse_{k}", (header + f"assign y = ({expr}) ^ "
                              f"(({{a,b,s}} == 9'd{k}) ? 4'h8 : 4'h0); endmodule\n")
    yield "inverted", header + "assign y = ~(" + expr + "); endmodule\n"


def check_rtl(out, rust, rattle):
    # The simulator runs the exact RTL also sent to the two checkers.
    (out / "logic.vh").write_text("`define XVAL (a ^ b)\n")
    (out / "tb.sv").write_text("""module tb;
reg [3:0] a,b; reg s; wire [3:0] y; integer k;
m dut(a,b,s,y);
initial begin
    for(k=0;k<512;k=k+1) begin
        {a,b,s}=k; #1; $display("%b",y);
    end
end
endmodule
""")
    (out / "a").write_text("assign y=0;\n")
    (out / "a b.vh").write_text("assign y=s ? a^b : a&b;\n")
    matrix = dict(rtl_inputs())
    tables = {}
    for name, text in matrix.items():
        path = name + ".sv"
        (out / path).write_text(text)
        subprocess.run(["iverilog", "-g2012", "-s", "tb", "-o", "sim", path, "tb.sv"],
                       cwd=out, check=True, timeout=20)
        sim = subprocess.run(["vvp", "sim"], cwd=out, check=True, text=True,
                             capture_output=True, timeout=20)
        tables[name] = sim.stdout.splitlines()
        if len(tables[name]) != 512 or any(set(x) - set("01") for x in tables[name]):
            raise ValueError(name)
    for name, table in tables.items():
        if name.startswith("literal_") or name in ("macro_space", "elsif", "nested_disabled", "inline_elsif", "inline_chain"):
            if table != tables["direct"]:
                raise ValueError(("unexpected simulator semantics", name))
        if name in ("escaped_sign", "continued", "header_space", "flat_arms", "mixed_arms", "prior_arms"):
            if table != tables["direct"]:
                raise ValueError(("unexpected simulator output", name))
        if name.startswith("width_") or name in ("unordered", "mixed_width", "descending"):
            if table != tables["direct"]:
                raise ValueError(("unexpected simulation result", name))
        if name.startswith("sparse_"):
            changed = [i for i, (a, b) in enumerate(zip(table, tables["direct"])) if a != b]
            if changed != [int(name.split("_")[1])]:
                raise ValueError((name, changed))
    (out / "tables.json").write_text(json.dumps(tables))
    cases = []
    for name in matrix:
        if name == "inverted":
            continue
        for other in ("direct", "inverted"):
            for mode, exe in [("rust", rust), ("rattle", rattle), ("general", rattle)]:
                env = os.environ.copy()
                env.pop("LOGICSAT_PROFILE", None)
                if mode == "general":
                    env["LOGICSAT_PROFILE"] = "1"
                args = [exe, "equiv", "m", other + ".sv", "--", name + ".sv"]
                if name == "header_space":
                    args.extend(["-I=a=a", "-I=a b.vh=a b.vh"])
                if name == "include":
                    args.append("-I=logic.vh=logic.vh")
                p = subprocess.run([*args, "-verify"], cwd=out, env=env, capture_output=True,
                                   text=True, timeout=20)
                lines = p.stdout.splitlines()
                if tables[name] == tables[other]:
                    ok = p.returncode == 0 and "s EQUIVALENT" in lines
                else:
                    ok = False
                    if p.returncode == 1 and "s COUNTEREXAMPLE" in lines:
                        bits = {l.split()[2]: l.split()[3] for l in lines
                                if l.startswith(("v 1 a ", "v 1 b ", "v 1 s "))}
                        k = int(bits["a"] + bits["b"] + bits["s"], 2)
                        gold, gate = tables[other][k], tables[name][k]
                        ok = gold != gate and f"v 1 y gold={gold} gate={gate}" in lines
                cases.append((mode, name, other, ok, p.returncode, p.stdout, p.stderr))
    # Compare actual initial values with a clean reference. An attribute
    # comment must not create a driver; concatenation commas stay in init.
    initial = {
        "zero": "", "block_init": "(* tag=1 /* , init=2'b11, */ *) ",
        "line_init": "(* tag=1 // , init=2'b11,\n *) ",
        "ab": "(* init=24'h4142 *) ", "space": "(* init=24'h412042 *) ",
        "joined": '(* init="A' + chr(92) + '\nB" *) ',
        "two": "(* init=2'b10 *) ", "concat": "(* init={1'b1,1'b0} *) ",
        "nested": "(* init={1'b1, /* ignored , *) */ 1'b0} *) ",
    }
    for name, attr in initial.items():
        high = 23 if name in ("ab", "space", "joined") else 1
        (out / (name + ".v")).write_text(
            f"module m(input clk, output [{high}:0] y); " + attr +
            f"reg [{high}:0] q; always @(posedge clk) q<=~q; assign y=q; endmodule\n")
        subprocess.run(["iverilog", "-g2012", "-tnull", name + ".v"], cwd=out, check=True)
    initial_runs = []
    for name in ("line_init", "block_init", "concat", "nested", "joined"):
        for gold in (("ab", "space") if name == "joined" else ("zero", "two")):
            for mode, exe in [("rust", rust), ("rattle", rattle), ("general", rattle)]:
                env = os.environ.copy()
                env.pop("LOGICSAT_PROFILE", None)
                if mode == "general":
                    env["LOGICSAT_PROFILE"] = "1"
                p = subprocess.run([exe, "equiv", "m", gold + ".v", "--", name + ".v",
                                    "-seq", "2", "-set-init-zero", "-verify"], cwd=out,
                                   capture_output=True, text=True, env=env, timeout=20)
                same = (gold == "zero") == name.endswith("_init")
                lines = p.stdout.splitlines()
                left, right = ("00", "10") if gold == "zero" else ("10", "00")
                if name == "joined":
                    same = gold == "ab"
                    left, right = f"{0x412042:024b}", f"{0x4142:024b}"
                ok = (p.returncode == 0 and "s BOUNDED 2" in lines) if same else (
                    p.returncode == 1 and "s COUNTEREXAMPLE" in lines and
                    f"v 1 y gold={left} gate={right}" in lines)
                initial_runs.append((mode, name, gold, ok, p.returncode, p.stdout, p.stderr))
    # A CLI selection must preserve an escaped declaration before parsing its range.
    name = r"\a's"
    (out / "slice.sv").write_text(
        f"module m(input [1:0] {name} , output [1:0] y); assign y={name} ; endmodule\n")
    for mode, exe in [("rust", rust), ("rattle", rattle)]:
        for bit in (0, 1):
            p = subprocess.run([exe, "sat", "m", "slice.sv", "-set", name+"[1]", str(bit),
                                "-set", name+"[0]", str(1-bit), "-show", "y"],
                               cwd=out, capture_output=True, text=True, timeout=20)
            ok = p.returncode == 0 and f"v 1 y {bit}{1-bit}" in p.stdout.splitlines()
            cases.append((mode, "bit", name, ok, p.returncode, p.stdout, p.stderr))
        p = subprocess.run([exe, "sat", "m", "slice.sv", "-set", name+"[1:0]",
                            "2", "-show", "y"], cwd=out, capture_output=True, text=True, timeout=20)
        ok = p.returncode == 0 and "v 1 y 10" in p.stdout.splitlines()
        cases.append((mode, "range", name, ok, p.returncode, p.stdout, p.stderr))
    (out / "comma.sv").write_text(
        r"module m(input a,input b,input [1:0] \a,b ,output y); assign y=a|b; endmodule" + "\n")
    for mode, exe in [("rust", rust), ("rattle", rattle)]:
        for arg, expected in [
                (["-set", r"\a,b", "0", "-prove", "y", "0", "-verify"], "s COUNTEREXAMPLE"),
                (["-set", r"\a,b[1]", "1", "-set", r"\a,b[0]", "0", "-show", r"\a,b"], r"v 1 \a,b 10"),
                (["-set", "a,b", "2", "-show", "a,b"], "v 1 a 1"),
                (["-set", r"\a,b", "2", "-set", "a,b", r"\a,b", "-show", "a,b"], "v 1 a 1")]:
            p = subprocess.run([exe, "sat", "m", "comma.sv", *arg], cwd=out, capture_output=True,
                               text=True, timeout=20)
            lines = p.stdout.splitlines()
            ok = expected in lines and p.returncode == int(expected.startswith("s "))
            if expected == "v 1 a 1":
                ok = ok and "v 1 b 0" in lines
            if expected == "s COUNTEREXAMPLE":
                ok = ok and "v 1 y 1" in lines and r"v 1 \a,b 00" in lines
            cases.append((mode, "comma", repr(arg), ok, p.returncode, p.stdout, p.stderr))
    (out / "initial.json").write_text(json.dumps(initial_runs, indent=2))
    cases.extend(initial_runs)
    # Invalid syntax must still be rejected, including in a pair of identical files.
    errors = {"string": 'localparam P="abc; ', "attribute": '(* tag="*)" ',
              "nested": "(* note={1'b0, 1'b1] *) ", "comment": "/* never closed ", "statement": "assign y=; "}
    errors.update({"bad_macro_name": "\n`ifdef 123\n`endif\n",
                   "duplicate_else": "\n`ifdef OFF\n`else\n`else\n`endif\n",
                   "late_elsif": "\n`ifdef OFF\n`else\n`elsif OFF\n`endif\n",
                   "unmatched": "\n`endif\n"})
    errors["unfinished"] = "assign y=a; endmodule module "
    rejected = []
    for key, body in errors.items():
        path = "invalid_" + key + ".sv"
        tail = "" if key == "unfinished" else "assign y=a; endmodule"
        (out / path).write_text("module m(input a,output y); " + body + tail + "\n")
        for mode, exe in [("rust", rust), ("rattle", rattle), ("general", rattle)]:
            env = os.environ.copy()
            env.pop("LOGICSAT_PROFILE", None)
            if mode == "general":
                env["LOGICSAT_PROFILE"] = "1"
            p = subprocess.run([exe, "equiv", "m", path, "--", path, "-verify"],
                               cwd=out, capture_output=True, text=True, env=env, timeout=20)
            rejected.append((key, mode, p.returncode, p.stdout, p.stderr))
            if p.returncode != 2 or p.stdout.strip() or not p.stderr.strip():
                raise ValueError(rejected[-1])
    (out / "rejected.json").write_text(json.dumps(rejected, indent=2))
    (out / "records.jsonl").write_text("".join(json.dumps(c) + "\n" for c in cases))
    failed = [c for c in cases if not c[3]]
    print(json.dumps({"designs": len(matrix), "checks": len(cases), "invalid": len(rejected), "failed": len(failed)}))
    for mode, name, other, _, code, stdout, stderr in failed[:16]:
        print(f"> ERR: [{mode}] {name} vs {other}: {code} {(stdout + stderr)[:120]}")
    if failed:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["prepare", "verify", "rtl"])
    parser.add_argument("out", type=Path)
    parser.add_argument("--rust", type=Path)
    parser.add_argument("--rattle", type=Path)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(Path.cwd(), args.out)
        return
    if not args.rust or not args.rattle:
        parser.error("both binaries are required")
    args.out.mkdir()
    if args.mode == "rtl":
        check_rtl(args.out, args.rust.resolve(), args.rattle.resolve())
        return
    a, left = verify_probe(args.rust.resolve(), args.out / "rust.log")
    b, right = verify_probe(args.rattle.resolve(), args.out / "rattle.log")
    if a != b:
        raise ValueError("different answers for the same session")
    with (args.out / "rust.log").open("rb") as lhs, (args.out / "rattle.log").open("rb") as rhs:
        while True:
            chunk = lhs.read(1 << 20)
            if chunk != rhs.read(1 << 20):
                raise ValueError("different CDCL event streams in the matched diagnostic builds")
            if not chunk:
                break
    report = {"rust": left, "rattle": right}
    (args.out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
