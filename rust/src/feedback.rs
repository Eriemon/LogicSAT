//! Process holds and combinational equations have different semantics.
//! Only a process write can infer a latch. A combinational component
//! must have exactly one solution for every assignment of its inputs.
use crate::logic::{Logic, Op, F, T};
use crate::rtl::{Action, Expr, Module, Res};
use crate::sat::{self, Lit, Verdict};
use std::collections::{BTreeMap, HashMap};
use std::time::{Duration, Instant};

pub struct Muxes(BTreeMap<String, Expr>);

fn bit(data: &Expr, idx: usize) -> Expr {
    Expr::Slice(
        Box::new(data.clone()),
        Box::new(Expr::Id(idx.to_string())),
        None,
    )
}
fn choose(s: Expr, t: Expr, f: Expr) -> Expr {
    Expr::Choice(Box::new(s), Box::new(t), Box::new(f))
}

impl Muxes {
    pub fn new(m: &Module) -> Self {
        let mut drivers = BTreeMap::new();
        for action in &m.body {
            match action {
                Action::Assign(Expr::Id(target), source, false)
                    if matches!(source, Expr::Id(_) | Expr::Choice(..)) =>
                {
                    drivers.insert(target.clone(), source.clone());
                }
                Action::Instance(kind, _, params, pins)
                    if matches!(
                        kind.trim_start_matches('\\'),
                        "$mux" | "$_MUX_" | "$bwmux" | "$pmux"
                    ) =>
                {
                    let pin = |id: &str| pins.iter().find(|(p, _)| p == id).map(|v| &v.1);
                    let (Some(Expr::Id(y)), Some(s), Some(a), Some(b)) =
                        (pin("Y"), pin("S"), pin("A"), pin("B"))
                    else {
                        continue;
                    };
                    let size = |id: &str| {
                        params.iter().find(|(p, _)| p == id).and_then(|(_, e)| {
                            if let Expr::Id(n) = e {
                                n.parse::<usize>().ok()
                            } else {
                                None
                            }
                        })
                    };
                    let rhs = match kind.trim_start_matches('\\') {
                        "$bwmux" => {
                            let Some(w) = size("WIDTH").filter(|n| (1..=8192).contains(n)) else {
                                continue;
                            };
                            Expr::Join(
                                (0..w)
                                    .rev()
                                    .map(|i| choose(bit(s, i), bit(b, i), bit(a, i)))
                                    .collect(),
                            )
                        }
                        "$pmux" => {
                            let Some(n) = size("S_WIDTH").filter(|n| (1..=512).contains(n)) else {
                                continue;
                            };
                            let Expr::Join(arms) = b else { continue };
                            if arms.len() != n {
                                continue;
                            }
                            let mut expr = a.clone();
                            for (i, arm) in arms.iter().rev().enumerate() {
                                expr = choose(bit(s, i), arm.clone(), expr);
                            }
                            let minus = Expr::Binary(
                                "-".into(),
                                Box::new(s.clone()),
                                Box::new(Expr::Id("1'b1".into())),
                            );
                            let many =
                                Expr::Binary("&".into(), Box::new(s.clone()), Box::new(minus));
                            choose(many, Expr::Id("'x".into()), expr)
                        }
                        _ => choose(s.clone(), b.clone(), a.clone()),
                    };
                    drivers.insert(y.clone(), rhs);
                }
                _ => {}
            }
        }
        Self(drivers)
    }
    // Only data arcs can be replaced by a held value. Selects and
    // arithmetic expressions continue to depend on the visible signal.
    pub fn replace(&self, source: &Expr, key: &str, old: &Expr) -> Option<(Expr, bool)> {
        fn walk(
            g: &Muxes,
            e: &Expr,
            key: &str,
            old: &Expr,
            depth: usize,
            budget: &mut usize,
        ) -> Option<(Expr, bool)> {
            if depth > 256 || *budget == 0 {
                return None;
            }
            *budget -= 1;
            let unchanged = || Some((e.clone(), false));
            match e {
                Expr::Id(name) if name == key => Some((old.clone(), true)),
                Expr::Id(name) => {
                    let Some(next) = g.0.get(name) else {
                        return unchanged();
                    };
                    let result = walk(g, next, key, old, depth + 1, budget)?;
                    if result.1 {
                        Some(result)
                    } else {
                        unchanged()
                    }
                }
                Expr::Choice(c, a, b) => {
                    let (yes, x) = walk(g, a, key, old, depth + 1, budget)?;
                    let (no, y) = walk(g, b, key, old, depth + 1, budget)?;
                    if x || y {
                        Some((choose(*c.clone(), yes, no), true))
                    } else {
                        unchanged()
                    }
                }
                Expr::Slice(x, index, range) => {
                    let (base, hit) = walk(g, x, key, old, depth + 1, budget)?;
                    if hit {
                        Some((
                            Expr::Slice(Box::new(base), index.clone(), range.clone()),
                            true,
                        ))
                    } else {
                        unchanged()
                    }
                }
                Expr::Join(items) => {
                    let mut hit = false;
                    let mut parts = vec![];
                    for item in items {
                        let (part, found) = walk(g, item, key, old, depth + 1, budget)?;
                        hit |= found;
                        parts.push(part);
                    }
                    Some((Expr::Join(parts), hit))
                }
                _ => unchanged(),
            }
        }
        walk(self, source, key, old, 0, &mut 65536)
    }
}

pub fn close(f: &Logic, links: &HashMap<Lit, Lit>, rails: &[(Lit, Lit)]) -> Res<HashMap<Lit, Lit>> {
    let mut vars: Vec<_> = links.keys().copied().collect();
    vars.sort_unstable();
    let cone = f.replay_cone(links.values().copied());
    let n = vars.len();
    if n > 8192 || cone.len() > 200_000 {
        return Err("feedback component exceeds budget".into());
    }
    let mut image: Vec<_> = (0..f.snapshot().0.len() as Lit).collect();
    let mut apply = |values: &[Lit]| {
        for (&key, &value) in vars.iter().zip(values) {
            image[key as usize] = value;
        }
        let at = |row: &[Lit], v: Lit| row[v.unsigned_abs() as usize] * v.signum();
        for &(i, op) in &cone {
            image[i] = match op {
                Op::Input => continue,
                Op::And(a, b) => f.and(at(&image, a), at(&image, b)),
                Op::Parity(a, b) => f.xor(at(&image, a), at(&image, b)),
            };
        }
        vars.iter()
            .map(|v| at(&image, links[v]))
            .collect::<Vec<_>>()
    };
    let deadline = Instant::now() + Duration::from_secs(2);
    let mut candidate = vec![F; n];
    let mut steps = 1_000_000 / (cone.len() + n + 1);
    for _ in 0..steps.min(n + 1).min(64) {
        let next = apply(&candidate);
        steps -= 1;
        if next == candidate {
            break;
        }
        candidate = next;
    }
    // If iteration oscillates, form the characteristic functions of
    // all stable cut valuations. External inputs stay symbolic.
    if n <= 10 && (1usize << n) <= steps && apply(&candidate) != candidate {
        candidate.fill(F);
        for pattern in 0..1usize << n {
            let bits: Vec<_> = (0..n)
                .map(|i| if pattern & (1 << i) == 0 { F } else { T })
                .collect();
            let out = apply(&bits);
            let stable = f.all(bits.iter().zip(out).map(|(&b, v)| b * v));
            for (i, x) in candidate.iter_mut().enumerate() {
                if bits[i] == T {
                    *x = f.or(*x, stable);
                }
            }
        }
    }
    // Existence is checked on the constructed function. Uniqueness
    // quantifies the original cut symbols independently of that function.
    let next = apply(&candidate);
    let missing = f.any(candidate.iter().zip(next).map(|(&a, b)| f.xor(a, b)));
    let stable = f.all(vars.iter().map(|&x| -f.xor(x, links[&x])));
    let differs = f.any(vars.iter().zip(&candidate).map(|(&a, &b)| f.xor(a, b)));
    let solution: HashMap<_, _> = vars.iter().copied().zip(candidate).collect();
    let invalid = f.any(rails.iter().map(|(a, b)| f.and(solution[a], solution[b])));
    let bad = f.or(invalid, f.or(missing, f.and(stable, differs)));
    let (size, db) = f.formula(&[bad]);
    match sat::checked(size, &db, Some(deadline))? {
        Verdict::Refuted(_) => Ok(solution),
        Verdict::Model(_) => {
            // A failed candidate alone says nothing about multiplicity.
            // Keep all primary/state inputs shared, duplicate only the
            // cut variables and look for two different stable valuations.
            if rails.is_empty() && Instant::now() < deadline {
                let other: Vec<_> = f.inputs(n).iter().map(|x| x.one).collect();
                let rhs = apply(&other);
                let second = f.all(other.iter().zip(rhs).map(|(&x, y)| -f.xor(x, y)));
                let unequal = f.any(vars.iter().zip(&other).map(|(&a, &b)| f.xor(a, b)));
                let (count, formula) = f.formula(&[stable, second, unequal]);
                if let Verdict::Model(model) = sat::checked(count, &formula, Some(deadline))? {
                    if let Some(i) = (0..n)
                        .find(|&i| sat::holds(&model, vars[i]) != sat::holds(&model, other[i]))
                    {
                        return Err(format!("ambiguous feedback: two fixed points at the same inputs and state, cut {} differs",vars[i]));
                    }
                }
            }
            Err("feedback has no certified unique binary solution".into())
        }
        Verdict::Open => Err("feedback uniqueness proof inconclusive".into()),
    }
}
