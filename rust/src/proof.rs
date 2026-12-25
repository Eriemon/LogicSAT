//! Certify text proofs against a DIMACS formula, preserving clause identity
//! across deletion. LRAT checks use only the listed hints in their given order.
use crate::rtl::Res;
use crate::sat::{Clause, Formula, Lit};
use std::collections::BTreeMap;
use std::fmt::Write;

type Database = BTreeMap<usize, Clause>;

enum State {
    Open,
    True,
    Unit(Lit),
    Conflict,
}

fn inspect(clause: &[Lit], assignment: &[Lit]) -> State {
    let mut free = None;
    for &v in clause {
        let got = assignment[v.unsigned_abs() as usize];
        if got == v {
            return State::True;
        }
        if got == 0 {
            if free.is_some_and(|l| l != v) {
                return State::Open;
            }
            free = Some(v);
        }
    }
    free.map_or(State::Conflict, State::Unit)
}

fn negate(row: &[Lit], values: &mut [Lit]) -> bool {
    for &literal in row {
        let place = &mut values[literal.unsigned_abs() as usize];
        if *place == literal {
            return true;
        }
        *place = -literal;
    }
    false
}

fn hints(n: usize, db: &Database, c: &[Lit]) -> Option<Vec<usize>> {
    let mut values = vec![0; n + 1];
    let mut used = vec![];
    if negate(c, &mut values) {
        return Some(used);
    }
    loop {
        let before = used.len();
        for (&id, row) in db {
            match inspect(row, &values) {
                State::Unit(v) => {
                    values[v.unsigned_abs() as usize] = v;
                    used.push(id);
                }
                State::Conflict => {
                    used.push(id);
                    return Some(used);
                }
                _ => {}
            }
        }
        if used.len() == before {
            return None;
        }
    }
}

fn follow(db: &Database, values: &mut [Lit], path: &[i32]) -> Res<bool> {
    for (k, &id) in path.iter().enumerate() {
        let row = db.get(&(id as usize)).ok_or("missing LRAT reference")?;
        match inspect(row, values) {
            State::Unit(v) => values[v.unsigned_abs() as usize] = v,
            State::Conflict if k + 1 == path.len() => return Ok(true),
            _ => return Err("invalid ordered unit propagation".into()),
        }
    }
    Ok(false)
}

fn check_hints(n: usize, db: &Database, c: &[Lit], path: &[i32]) -> Res<()> {
    let mut a = vec![0; n + 1];
    if negate(c, &mut a) {
        return if path.is_empty() {
            Ok(())
        } else {
            Err("redundant tautology hints".into())
        };
    }
    let split = path.iter().position(|&i| i < 0).unwrap_or(path.len());
    if follow(db, &mut a, &path[..split])? {
        return if split == path.len() {
            Ok(())
        } else {
            Err("unused RAT references".into())
        };
    }
    let pivot = *c.first().ok_or("empty clause without a conflict")?;
    let mut rest = &path[split..];
    for (&id, row) in db.iter().filter(|(_, row)| row.contains(&-pivot)) {
        if rest.first().copied() != Some(-(id as i32)) {
            return Err("incomplete RAT partner list".into());
        }
        rest = &rest[1..];
        let end = rest.iter().position(|&i| i < 0).unwrap_or(rest.len());
        let extra: Clause = row.iter().copied().filter(|&l| l != -pivot).collect();
        let mut context = a.clone();
        let valid = if negate(&extra, &mut context) {
            end == 0
        } else {
            follow(db, &mut context, &rest[..end])?
        };
        if !valid {
            return Err("unproved LRAT resolvent".into());
        }
        rest = &rest[end..];
    }
    if !rest.is_empty() {
        return Err("unexpected LRAT references".into());
    }
    Ok(())
}

fn rat(n: usize, db: &Database, c: &[Lit]) -> bool {
    let Some(&p) = c.first() else {
        return false;
    };
    db.values().filter(|r| r.contains(&-p)).all(|r| {
        let resolvent: Clause = c
            .iter()
            .filter(|&&x| x != p)
            .chain(r.iter().filter(|&&x| x != -p))
            .copied()
            .collect();
        hints(n, db, &resolvent).is_some()
    })
}

fn canonical(c: &[Lit]) -> Clause {
    let mut row = c.to_vec();
    row.sort_unstable();
    row.dedup();
    row
}

pub fn verify(mode: &str, n: usize, base: &Formula, steps: &str) -> Res<String> {
    let _span = crate::profile::start(crate::profile::Stage::Proof);
    if mode == "drup" && !steps.lines().any(|line| line.trim_start().starts_with('d')) {
        crate::rup::text(n, base, steps)?;
        return Ok(String::new());
    }
    let mut db: Database = (1..).zip(base.iter().cloned()).collect();
    let mut last = base.len();
    let mut closed = false;
    let mut output = String::new();
    for s in steps
        .lines()
        .map(str::trim)
        .filter(|s| !s.is_empty() && !s.starts_with('c'))
    {
        if closed {
            return Err("trailing proof step".into());
        }
        let mut words = s.split_ascii_whitespace().peekable();
        let indexed = mode == "lrat";
        let id = if indexed {
            words
                .next()
                .ok_or("missing step")?
                .parse::<usize>()
                .map_err(|_| "invalid step id")?
        } else {
            last + 1
        };
        if id == 0 || id > i32::MAX as usize {
            return Err("step id out of bounds".into());
        }
        let deletion = words.peek() == Some(&"d");
        if deletion {
            words.next();
        }
        let mut seq = words
            .map(|s| s.parse::<i32>())
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| "invalid proof integer")?;
        if seq.pop() != Some(0) {
            return Err("unterminated proof record".into());
        }
        if indexed && deletion {
            if id < last || seq.is_empty() {
                return Err("invalid deletion record".into());
            }
            for k in seq {
                if k <= 0 || db.remove(&(k as usize)).is_none() {
                    return Err("invalid deletion reference".into());
                }
            }
            last = id;
            continue;
        }
        let bound = if indexed {
            seq.iter()
                .position(|&i| i == 0)
                .ok_or("missing clause separator")?
        } else {
            seq.len()
        };
        let c = &seq[..bound];
        if c.iter().any(|x| *x == 0 || x.unsigned_abs() as usize > n) {
            return Err("proof literal outside variable set".into());
        }
        if deletion {
            let want = canonical(c);
            let key = db
                .iter()
                .find_map(|(i, row)| (canonical(row) == want).then_some(*i))
                .ok_or("deleted clause absent")?;
            db.remove(&key);
            if mode == "derive" {
                writeln!(output, "{last} d {key} 0").unwrap();
            }
            continue;
        }
        if id <= last {
            return Err("non-increasing proof id".into());
        }
        if indexed {
            check_hints(n, &db, c, &seq[bound + 1..])?;
        } else if let Some(used) = hints(n, &db, c) {
            if mode == "derive" {
                write!(output, "{id} ").unwrap();
                for lit in c {
                    write!(output, "{lit} ").unwrap();
                }
                output.push('0');
                for h in used {
                    write!(output, " {h}").unwrap();
                }
                output.push_str(" 0\n");
            }
        } else if mode != "drat" || !rat(n, &db, c) {
            return Err("invalid proof inference".into());
        }
        last = id;
        closed = c.is_empty();
        db.insert(id, c.to_vec());
    }
    if !closed {
        return Err("proof did not end in contradiction".into());
    }
    if mode == "derive" {
        verify("lrat", n, base, &output)?;
    }
    Ok(output)
}
