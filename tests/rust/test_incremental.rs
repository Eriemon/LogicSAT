//! Test the real in-process solver across sequences of changing assumptions.
use crate::sat::{holds, Answer, Session};
use std::time::{Duration, Instant};

#[test]
fn learned_clauses_survive_only_under_the_common_base() {
    let base = vec![
        vec![-1, 2, 3],
        vec![-1, -2, 3],
        vec![-1, 2, -3],
        vec![-1, -2, -3],
        vec![4],
    ];
    let mut ctx = Session::new(6, base, &[5, 6]);
    let end = Instant::now() + Duration::from_secs(10);
    for (units, sat) in [
        (vec![1], false),
        (vec![-1, 5, 6], true),
        (vec![-1, 5, -6], true),
        (vec![-1, -5], true),
        (vec![-4], false),
        (vec![5, -5], false),
        (vec![], true),
        (vec![1, 4], false),
        (vec![-1, 4], true),
    ] {
        match ctx.ask(&units, end).unwrap() {
            Answer::Sat(m) => {
                let m = ctx.expand(&m);
                assert!(sat && m[4] && !m[1] && units.iter().all(|&l| holds(&m, l)));
            }
            Answer::Unsat => assert!(!sat),
            Answer::Open => panic!("small query unexpectedly open"),
        }
    }
    assert!(ctx.ask(&[7], end).is_err());
    assert!(matches!(
        ctx.ask(&[5], Instant::now()).unwrap(),
        Answer::Open
    ));
    assert!(matches!(ctx.ask(&[-5], end).unwrap(), Answer::Sat(_)));
    let mut weaker = Session::new(4, vec![vec![-1, 2, 3], vec![4]], &[]);
    assert!(matches!(weaker.ask(&[1], end).unwrap(), Answer::Sat(_)));
}

#[test]
fn incremental_answers_and_models_match_truth_tables() {
    let mut seed = 17679u32;
    let mut draw = || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        let n = 1 + (seed % 7) as i32;
        if seed & 16 == 0 {
            n
        } else {
            -n
        }
    };
    let end = Instant::now() + Duration::from_secs(20);
    for k in 0..48 {
        let base: Vec<Vec<i32>> = (0..16 + k % 16)
            .map(|_| vec![draw(), draw(), draw()])
            .collect();
        let mut ctx = Session::new(7, base.clone(), &[1, 2, 3, 4, 5, 6, 7]);
        for i in 0..64 {
            let mut units = vec![if i < 32 { 1 } else { -1 }];
            for _ in 0..i % 6 {
                units.push(draw());
            }
            if i % 9 == 0 {
                units.clear();
            }
            let expected = (0..128usize).any(|mask| {
                let val = |x: i32| (mask & (1 << (x.unsigned_abs() - 1)) != 0) == (x > 0);
                units.iter().copied().all(val) && base.iter().all(|r| r.iter().copied().any(val))
            });
            match ctx.ask(&units, end).unwrap() {
                Answer::Sat(m) => {
                    let m = ctx.expand(&m);
                    assert!(expected && units.iter().all(|&l| holds(&m, l)));
                    assert!(base.iter().all(|r| r.iter().any(|&l| holds(&m, l))));
                }
                Answer::Unsat => assert!(!expected, "formula {k} query {i}"),
                Answer::Open => panic!("unexpected cutoff"),
            }
        }
    }
}

#[test]
fn witness_reuse_checks_all_assumptions_including_prefix() {
    let end = Instant::now() + Duration::from_secs(5);
    let mut ctx = Session::new(12, vec![vec![1, 12], vec![-1, 3]], &[8]);
    let Answer::Sat(model) = ctx.ask(&[1, -8], end).unwrap() else {
        panic!("missing model")
    };
    assert!(ctx.covers(&model, &[3, 1, -8]));
    assert!(!ctx.covers(&model, &[-1, 3, -8]));
    assert!(!ctx.covers(&model, &[1, 8]));
    assert!(!ctx.covers(&model, &[2]));
    assert!(matches!(ctx.ask(&[1, -3], end).unwrap(), Answer::Unsat));
}

#[test]
fn shared_projection_isolates_assumptions_and_private_learning() {
    // Several implication chains share their first factor. Check every
    // local answer against enumeration, including a contradictory prefix.
    let base = vec![
        vec![-1, 2, 3],
        vec![-2, 4],
        vec![-3, 4],
        vec![-4, -5],
        vec![-4, 6],
        vec![-6, 7],
        vec![3, -7, 5],
    ];
    let shared = crate::sat::Projection::new(9, base.clone(), &[9]);
    std::thread::scope(|scope| {
        for i in 0..4 {
            let base = &base;
            let shared = &shared;
            scope.spawn(move || {
                let mut session = shared.session();
                let until = Instant::now() + Duration::from_secs(10);
                for a in [1, -1, 2, -2, 3, -3, 5, -5] {
                    for b in 1..=7 {
                        let units = [
                            a,
                            if i & 1 == 0 { b } else { -b },
                            if i < 2 { 9 } else { -9 },
                        ];
                        let expected = (0..512).any(|n: usize| {
                            let lit = |l: i32| (n & (1 << (l.unsigned_abs() - 1)) != 0) == (l > 0);
                            units.iter().copied().all(lit)
                                && base.iter().all(|c| c.iter().copied().any(lit))
                        });
                        match session.ask(&units, until).unwrap() {
                            Answer::Sat(m) => {
                                assert!(expected && session.covers(&m, &units));
                                let model = session.expand(&m);
                                assert!(base.iter().all(|c| c.iter().any(|&x| holds(&model, x))));
                            }
                            Answer::Unsat => assert!(!expected),
                            Answer::Open => panic!("unexpected timeout"),
                        }
                    }
                }
                assert!(session.ask(&[8], until).is_err());
                assert!(matches!(
                    session.ask(&[1, 5], until).unwrap(),
                    Answer::Unsat
                ));
            });
        }
    });
}

#[test]
fn cut_cache_preserves_polarity_and_shared_leaves() {
    use crate::logic::Logic;
    use crate::sat::{checked, Verdict};
    let f = Logic::new(false);
    let mut targets = vec![];
    for _ in 0..16 {
        let v = f.inputs(3);
        let (a, b, c) = (v[0].one, v[1].one, v[2].one);
        let expanded = f.or(f.and(a, b), f.and(a, c));
        let factored = f.and(a, f.or(b, c));
        let changed = f.or(f.and(a, b), f.and(b, c));
        targets.extend([
            f.xor(expanded, factored),
            f.xor(expanded, changed),
            -expanded,
            changed,
        ]);
    }
    let deadline = Instant::now() + Duration::from_secs(8);
    let reduced = crate::sweep::reduce(&f, &targets, deadline).unwrap();
    let at = |l: i32| reduced[l.unsigned_abs() as usize] * l.signum();
    for pair in targets.chunks(4) {
        let (n, db) = f.formula(&[at(pair[1])]);
        assert!(matches!(
            checked(n, &db, Some(deadline)).unwrap(),
            Verdict::Model(_)
        ));
    }
    let mismatch = f.any(targets.iter().map(|&l| f.xor(l, at(l))));
    let (n, db) = f.formula(&[mismatch]);
    assert!(matches!(
        checked(n, &db, Some(deadline)).unwrap(),
        Verdict::Refuted(_)
    ));
}

#[test]
fn projected_successors_keep_signs_and_never_prove_from_blocks() {
    use crate::sat::successors;
    use std::collections::BTreeSet;
    let end = Instant::now() + Duration::from_secs(8);
    let vars = [37, 1025, 8000, 12731, 39219, 50000];
    let mut db = vec![vec![1], vec![50001, -50000], vec![-50001, 50000]];
    for &v in &vars {
        db.push(vec![v, -1, 2]);
        db.push(vec![-v, 1]);
    }
    let mut all = BTreeSet::new();
    let mut pins = vars.to_vec();
    pins.extend([-50001, 50000]);
    let (count, dense) = successors(60000, &db, &pins, end, |m| {
        assert!(db.iter().all(|row| row.iter().any(|&l| holds(m, l))));
        assert_eq!(m[50000], m[50001]);
        let key = vars
            .iter()
            .fold(0, |n, &v| 2 * n + usize::from(holds(m, v)));
        assert!(all.insert(key));
        Ok(())
    })
    .unwrap()
    .unwrap();
    assert_eq!(count, 64);
    assert!(dense < 20);
    assert_eq!(all.len(), 64);
    db.push(vec![50000]);
    db.push(vec![-50001]);
    let (zero, _) = successors(60000, &db, &pins, end, |_| {
        panic!("inconsistent formula returned a model")
    })
    .unwrap()
    .unwrap();
    assert_eq!(zero, 0);
}

#[test]
fn phase_hint_is_never_a_constraint() {
    let until = Instant::now() + Duration::from_secs(5);
    let mut s = Session::new(6, vec![vec![-1, 4], vec![1, 2], vec![-2, -4]], &[6]);
    let Answer::Sat(first) = s.ask(&[1, 6], until).unwrap() else {
        panic!("expected a model");
    };
    s.prefer(&first);
    let Answer::Sat(second) = s.ask(&[-1, -6], until).unwrap() else {
        panic!("stale phase");
    };
    assert!(s.covers(&second, &[-1, 2, -4, -6]));
    assert!(matches!(s.ask(&[1, -4], until).unwrap(), Answer::Unsat));
}

#[test]
fn short_clauses_preserve_signs_repetitions_and_order() {
    use crate::sat::{checked, Verdict};
    // Include tautologies, duplicate units and all ternary gate orders.
    let end = Instant::now() + Duration::from_secs(5);
    for a in [-3, -2, -1, 1, 2, 3] {
        for b in [-3, -2, -1, 1, 2, 3] {
            for c in [-3, -2, -1, 1, 2, 3] {
                let mut rows = vec![vec![a, b, c], vec![-c, b], vec![-b], vec![-a]];
                let expected = (0..8).any(|k| {
                    let bits = vec![false, k & 1 != 0, k & 2 != 0, k & 4 != 0];
                    rows.iter().all(|r| r.iter().any(|&v| holds(&bits, v)))
                });
                for _ in 0..3 {
                    let result = checked(3, &rows, Some(end)).unwrap();
                    assert!(matches!(result, Verdict::Model(_)) == expected);
                    assert!(!matches!(result, Verdict::Open));
                    rows[0].rotate_left(1);
                }
            }
        }
    }
}

#[test]
fn concurrent_projections_keep_independent_hypotheses() {
    use crate::logic::Logic;
    let f = Logic::new(false);
    let pins = f.inputs(8);
    let goals: Vec<_> = pins.windows(2).map(|p| f.xor(p[0].one, p[1].one)).collect();
    let graph = f.operations();
    let ops = &*graph;
    std::thread::scope(|tasks| {
        for (i, &goal) in goals.iter().enumerate() {
            let row = [pins[i].one, pins[i + 1].one];
            tasks.spawn(move || {
                for phase in [-1, 1] {
                    let (n, mut db) = Logic::encode(ops, &[goal], &row, &Default::default());
                    db.push(vec![row[0]]);
                    db.push(vec![phase * row[1]]);
                    let mut ctx = Session::new(n, db, &[]);
                    let ans = ctx
                        .ask(&[], Instant::now() + Duration::from_secs(2))
                        .unwrap();
                    match ans {
                        Answer::Unsat => assert_eq!(phase, 1),
                        Answer::Sat(m) => {
                            assert_eq!(phase, -1);
                            assert!(ctx.covers(&m, &[goal, row[0], -row[1]]));
                        }
                        Answer::Open => panic!("unexpected open proof"),
                    }
                }
            });
        }
    });
}

#[test]
fn expired_assumptions_do_not_change_the_next_result() {
    let mut s = Session::new(3, vec![vec![1, 2], vec![2, 3]], &[1, 3]);
    assert!(matches!(s.ask(&[1], Instant::now()).unwrap(), Answer::Open));
    let deadline = Instant::now() + Duration::from_secs(2);
    assert!(matches!(s.ask(&[-1, -2], deadline).unwrap(), Answer::Unsat));
    assert!(matches!(s.ask(&[1], deadline).unwrap(), Answer::Sat(_)));
}

#[test]
fn consecutive_cuts_reuse_allocations_but_no_assumptions_or_proofs() {
    use crate::sat::{check, CutBuffers, Verdict};
    let deadline = Instant::now() + Duration::from_secs(5);
    let mut buffers = CutBuffers::default();
    for count in [189, 3, 68, 5, 212, 3, 127] {
        let n = count as i32;
        let mut db = vec![vec![1], vec![-1, 2, n], vec![-2, n], vec![2, n]];
        db.push(vec![-n]);
        let Verdict::Refuted(proof) = buffers.checked(count, &db, Some(deadline)).unwrap() else {
            panic!("missing cut proof");
        };
        assert!(check(count, &db, &proof));
        db.pop();
        assert!(!check(count, &db, &proof));
        let Verdict::Model(m) = buffers.checked(count, &db, Some(deadline)).unwrap() else {
            panic!("stale cut clauses");
        };
        assert!(m[count] && db.iter().all(|r| r.iter().any(|&v| holds(&m, v))));
        let conflict = vec![vec![n], vec![-n]];
        assert!(matches!(
            buffers.checked(count, &conflict, Some(deadline)).unwrap(),
            Verdict::Refuted(_)
        ));
        assert!(matches!(
            buffers.checked(count, &db, Some(Instant::now())).unwrap(),
            Verdict::Open
        ));
    }
}

#[test]
fn word_certificates_preserve_width_sign_and_partial_products() {
    use crate::logic::{Bit, Logic};
    let f = Logic::new(false);
    for width in [4, 8, 16] {
        let x = f.inputs(width);
        let y = f.inputs(width);
        for op in ["+", "-", "*"] {
            let mut z = f.binary(op, x.clone(), y.clone());
            assert!(
                crate::decompose::identity(&f, op, &x, &y, &z),
                "{width}{op}"
            );
            z[width - 1] = z[width - 1].flip();
            assert!(!crate::decompose::identity(&f, op, &x, &y, &z));
        }
        let mut neg: Vec<Bit> = x.iter().map(|v| v.flip()).collect();
        neg.resize(width + 2, neg[width - 1]);
        let mut b = y.clone();
        b.resize(width + 2, y[width - 1]);
        let product = f.binary("*", neg.clone(), b.clone());
        assert!(crate::decompose::identity(&f, "*", &neg, &b, &product));
    }
}

#[test]
fn sat_groups_must_replay_a_late_difference_and_expiry_is_open() {
    use crate::logic::{Logic, F};
    let f = Logic::new(false);
    let input = f.inputs(12);
    let mut g = crate::decompose::Groups::default();
    let mut bits = vec![F; 177];
    for n in (0..176).step_by(8) {
        let a = input[n % 12].one;
        let b = input[(n + 5) % 12].one;
        let c = input[(n + 7) % 12].one;
        let lhs = f.and(a, f.or(b, c));
        let rhs = f.or(f.and(a, b), f.and(a, c));
        bits[n] = f.xor(lhs, rhs);
    }
    g.add("test", 0, &bits);
    assert!(matches!(
        g.solve(&f, Instant::now() + Duration::from_secs(3))
            .unwrap(),
        Answer::Unsat
    ));
    assert!(g.sat >= 16);
    bits[176] = input[0].one;
    g.add("test", 0, &bits);
    let Answer::Sat(m) = g
        .solve(&f, Instant::now() + Duration::from_secs(3))
        .unwrap()
    else {
        panic!("missed high bit")
    };
    assert!(holds(&m, input[0].one));
    g.add("expired", 0, &bits[176..]);
    assert!(matches!(g.solve(&f, Instant::now()).unwrap(), Answer::Open));
}

#[test]
fn dense_projection_preserves_every_original_clause_and_pin() {
    use crate::logic::Logic;
    use crate::sat::Projection;
    use std::collections::BTreeSet;
    let f = Logic::new(false);
    let inputs = f.inputs(5);
    let [a, b, c, d, e] = std::array::from_fn(|i| inputs[i].one);
    let pair = f.xor(a, b);
    let output = f.and(pair, c);
    let pins = [output, d, e];
    let fixed = vec![vec![-a, -c], vec![a, b, -d]];
    for single in [false, true] {
        let mut clauses = vec![];
        let (n, mut base) = Logic::encode(&f.operations(), &[c], &pins, &BTreeSet::new());
        base.extend_from_slice(&fixed);
        if single {
            base.extend(pins.map(|l| vec![l]));
        }
        let old = Projection::new(n, base, &pins);
        let new = Projection::circuit(&f.operations(), &[c], &pins, &fixed, single);
        let mut x = old.session();
        let mut y = Session::terminal(new, true);
        for mask in 0..32 {
            clauses.clear();
            for (j, lit) in [a, b, c, d, e].iter().enumerate() {
                clauses.push(*lit * if mask >> j & 1 == 1 { 1 } else { -1 });
            }
            let stop = Instant::now() + Duration::from_secs(1);
            let left = x.ask(&clauses, stop).unwrap();
            let right = y.ask(&clauses, stop).unwrap();
            let valid = mask & 4 != 0
                && mask & 1 == 0
                && (mask & 3 != 0 || mask & 8 == 0)
                && (!single || mask & 26 == 26);
            assert_eq!(matches!(left, Answer::Sat(_)), valid);
            match right {
                Answer::Sat(local) => {
                    assert!(valid);
                    let m = y.expand(&local);
                    assert!(clauses.iter().all(|&l| holds(&m, l)));
                }
                Answer::Unsat => assert!(!valid),
                Answer::Open => panic!("tiny projection exhausted its budget"),
            }
        }
    }
}

#[test]
fn selected_validity_equals_the_full_two_rail_definition() {
    use crate::logic::{Bit, Logic, ONE, X, ZERO};
    let f = Logic::new(true);
    let a = f.inputs(2);
    let cases = [X, ZERO, ONE, a[0], a[1], f.mux(a[0], &[a[1]], &[X])[0]];
    for &first in &cases {
        for &second in &cases {
            for &cond in &[a[0], a[1].flip(), X, Bit::bool(f.or(a[0].one, a[1].one))] {
                let out = f.mux(cond, &[first], &[second])[0];
                let exact = f.or(out.one, out.zero);
                let wrong = f.xor(f.defined(out), exact);
                let mut m = vec![false; f.operations().len()];
                for assignment in 0..4 {
                    m[a[0].one as usize] = assignment & 1 != 0;
                    m[a[1].one as usize] = assignment & 2 != 0;
                    f.replay(&mut m, &[-wrong]).unwrap();
                }
            }
        }
    }
}

#[test]
fn histogram_bound_needs_initialization_and_the_actual_recurrence() {
    use crate::logic::{number, Bit, Logic, Word, T};
    use std::collections::BTreeMap;
    let f = Logic::new(false);
    let mut pins = BTreeMap::new();
    let mut input = |key: &str, n| {
        let v = f.inputs(n);
        for (j, x) in v.iter().enumerate() {
            pins.insert(format!("{key}_{j}"), x.one);
        }
        v
    };
    let clk = input("i_clk", 1)[0];
    let rst = input("i_rst", 1)[0];
    let state = input("q_current_state", 4);
    let ct = input("q_count_cnt", 2);
    let bt = input("q_build_cnt", 2);
    let pt = input("q_prefix_cnt", 2);
    let mx = input("q_max_val", 2);
    let data: Vec<_> = (0..2)
        .map(|j| input(&format!("q_data_array[{j}]"), 2))
        .collect();
    let hist: Vec<_> = (0..4)
        .map(|j| input(&format!("q_count_array[{j}]"), 2))
        .collect();
    let a = |v: &Word, n| Bit::bool(f.same(v, &number(n, v.len()), false));
    let active = |n| a(&state, n);
    let plus = |v: &Word| f.binary("+", v.clone(), number(1, v.len()));
    let choose = |b, x, y| f.mux(b, &number(x, 4), &number(y, 4));
    let mut ns = number(0, 4);
    for i in 0..7 {
        let dest = match i {
            3 => choose(a(&ct, 1), 4, 3),
            4 => choose(Bit::bool(f.same(&pt, &mx, false)), 5, 4),
            5 => choose(a(&bt, 1), 6, 5),
            _ => number(i + 1, 4),
        };
        ns = f.mux(active(i), &dest, &ns);
    }
    // 4 writes the next bucket. 5 corrupts a higher bin, 6 also
    // writes on the terminal cycle, 7 changes bin zero at wrap.
    for defect in 0..8 {
        let mut out = BTreeMap::from([
            ("e0_event:0:true_0".into(), clk.one),
            ("e0_event:1:true_0".into(), rst.one),
        ]);
        let mut drive = |k: &str, v: Word| {
            for (j, x) in f.mux(rst, &number(0, v.len()), &v).into_iter().enumerate() {
                out.insert(format!("d_{k}_{j}"), x.one);
                out.insert(format!("e0_next:{k}_{j}"), x.one);
            }
        };
        drive("current_state", ns.clone());
        for (name, phase, v) in [
            ("count_cnt", 3, &ct),
            ("prefix_cnt", 4, &pt),
            ("build_cnt", 5, &bt),
        ] {
            drive(
                name,
                f.mux(
                    a(&ns, phase),
                    &f.mux(active(phase), &plus(v), &number(0, 2)),
                    &number(0, 2),
                ),
            );
        }
        drive("max_val", mx.clone());
        for (j, v) in data.iter().enumerate() {
            drive(&format!("data_array[{j}]"), v.clone());
        }
        let key = f.mux(ct[0], &data[1], &data[0]);
        let rev = f.mux(bt[0], &data[0], &data[1]);
        for (j, h) in hist.iter().enumerate() {
            let mut next = h.clone();
            if defect != 1 {
                next = f.mux(active(2), &number(0, 2), &next);
            }
            let inc = if defect == 2 && j == 2 {
                number(3, 2)
            } else {
                plus(h)
            };
            next = f.mux(f.bit("&", active(3), a(&key, j as u128)), &inc, &next);
            if j > 0 {
                let updated = f.binary("+", h.clone(), hist[j - 1].clone());
                let word = if matches!(defect, 3 | 5) && j == 3 {
                    number(0, 2)
                } else {
                    updated
                };
                let selected = if defect >= 4 {
                    let hit = a(&pt, (j - 1) as u128);
                    if defect == 6 {
                        hit
                    } else {
                        f.bit("&", hit, f.binary("<", pt.clone(), mx.clone())[0])
                    }
                } else {
                    a(&pt, j as u128)
                };
                next = f.mux(f.bit("&", active(4), selected), &word, &next);
            } else if defect == 7 {
                next = f.mux(f.bit("&", active(4), a(&pt, 3)), &number(1, 2), &next);
            }
            let dec = f.binary("-", h.clone(), number(1, 2));
            next = f.mux(f.bit("&", active(5), a(&rev, j as u128)), &dec, &next);
            drive(&format!("count_array[{j}]"), next);
        }
        let result =
            crate::histogram::bound(&f, &pins, &out, T, Instant::now() + Duration::from_secs(4))
                .unwrap();
        assert_eq!(result.is_some(), matches!(defect, 0 | 4), "defect {defect}");
    }
}

// A frozen transition cannot distinguish the functions of interchangeable
// registers. Pass the fixture's known roles directly to the proof kernel.
fn tree_fixture(
    f: &crate::logic::Logic,
    pins: &std::collections::BTreeMap<String, crate::sat::Lit>,
    out: &std::collections::BTreeMap<String, crate::sat::Lit>,
    base: crate::sat::Lit,
    end: Instant,
) -> crate::rtl::Res<Option<crate::sat::Lit>> {
    let Some(view) = crate::transition::Transition::read(f, pins, out) else {
        return Ok(None);
    };
    let fields = [
        "top_state", "build_state", "sort_state", "next_free_node", "input_index",
        "root", "current_node", "sp", "left_child", "right_child", "stack", "done",
    ];
    crate::transition::check_tree(f, fields.map(|key| &view.words[key]), base, end)
}

#[test]
fn ordered_stack_requires_actual_transition_closure_and_one_writer() {
    use crate::logic::{Logic, T};
    use std::collections::BTreeMap;
    let f = Logic::new(false);
    let mut p = BTreeMap::new();
    let mut out = BTreeMap::new();
    for name in ["clk", "reset"] {
        let pin = f.inputs(1)[0].one;
        p.insert(format!("i_{name}_0"), pin);
        let index = usize::from(name == "reset");
        out.insert(format!("e0_event:{index}:true_0"), pin);
    }
    // A hold transition preserves every ordered stack. Forcing the stack
    // pointer above capacity during traversal violates the proposed bound.
    for (name, len) in [
        ("top_state", 2),
        ("build_state", 2),
        ("sort_state", 3),
        ("next_free_node", 3),
        ("input_index", 3),
        ("root", 3),
        ("current_node", 3),
        ("sp", 3),
        ("left_child", 12),
        ("right_child", 12),
        ("stack", 12),
        ("done", 1),
    ] {
        for (i, x) in f.inputs(len).iter().enumerate() {
            p.insert(format!("q_{name}_{i}"), x.one);
            out.insert(format!("e0_next:{name}_{i}"), x.one);
            out.insert(format!("d_{name}_{i}"), x.one);
        }
    }
    let try_rule = |o: &BTreeMap<String, crate::sat::Lit>| {
        tree_fixture(&f, &p, o, T, Instant::now() + Duration::from_secs(8))
            .unwrap()
    };
    let end = Instant::now() + Duration::from_secs(8);
    assert!(crate::transition::ordered_tree(&f, &p, &out, T, end).unwrap().is_none());
    assert!(try_rule(&out).is_some());
    let mut mixed = out.clone();
    mixed.insert("e1_next:sp_0".into(), T);
    assert!(try_rule(&mixed).is_none());
    for j in 0..3 {
        out.insert(format!("d_sp_{j}"), T);
        out.insert(format!("e0_next:sp_{j}"), T);
    }
    assert!(try_rule(&out).is_none());
}

#[test]
fn folded_observations_retain_every_polarity_and_tail() {
    let mut a = vec![0u64; 259];
    let mut b = vec![0u64; 259];
    for (n, x, y) in [(0, 0, 0), (127, 0, 4), (128, 4, 0), (258, 1, 1)] {
        a[n] = x;
        b[n] = y;
        for width in [0, 1, 127, 128, 129, 256, 259] {
            let mut bits = 0;
            for (&x, &y) in a[..width].iter().zip(&b) {
                for i in 0..64 {
                    let index = 2 * ((x >> i & 1) == 0) as usize + ((y >> i & 1) == 0) as usize;
                    bits |= 1 << index;
                }
            }
            assert_eq!(crate::netlist::observations(&a[..width], &b[..width]), bits);
        }
    }
}

#[test]
fn frozen_replay_survives_graph_extension() {
    use crate::logic::Logic;
    let f = Logic::new(false);
    let x = f.inputs(4);
    let a = f.and(-x[0].one, x[1].one);
    let b = f.xor(x[2].one, a);
    let frozen = f.operations().to_vec();
    let later = f.and(b, x[3].one);
    assert!(later.unsigned_abs() as usize >= frozen.len());
    let cone = Logic::replay_plan(&frozen, [b]);
    for value in 0..16 {
        let mut m = vec![false; frozen.len()];
        m[1] = true;
        for j in 0..4 {
            m[x[j].one as usize] = value >> j & 1 == 1;
        }
        let answer = ((value & 3) == 2) ^ (value & 4 != 0);
        Logic::replay_ops(cone.iter().copied(), &mut m, &[if answer { b } else { -b }]).unwrap();
    }
}

#[test]
fn output_induction_cannot_assume_equality_of_dropped_flops() {
    use crate::logic::{Bit, Logic, F, ONE, T, X, ZERO};
    let f = Logic::new(true);
    let x = f.inputs(4);
    let (reset, hidden, enable, out) = (x[0].one, x[1].one, x[2].one, x[3].one);
    let gate = Bit::bool(f.and(-reset, enable));
    let q = Bit::bool(f.and(-reset, f.or(enable, out)));
    let mut updates = vec![(hidden, ZERO, ONE), (enable, gate, gate), (out, q, q)];
    let run = |u: &[(i32, Bit, Bit)], p: &[(Bit, Bit)], v: &[i32]| {
        crate::transition::constant_outputs(
            &f,
            reset,
            u,
            p,
            v,
            Instant::now() + Duration::from_secs(2),
        )
        .unwrap()
    };
    assert_eq!(run(&updates, &[(x[3], x[3])], &[T]), Some((2, 0)));
    assert!(run(&updates, &[(x[1], x[1])], &[]).is_none());
    assert!(run(&updates, &[(x[3], ONE)], &[]).is_none());
    assert!(run(&updates, &[(x[3], X)], &[]).is_none());
    assert!(run(&updates, &[(x[3], x[3])], &[F]).is_none());
    updates[1].2 = Bit::bool(f.and(-reset, hidden));
    assert!(run(&updates, &[(x[3], x[3])], &[]).is_none());
}

#[test]
fn internal_cofactors_respect_drivers_and_replay_original_inputs() {
    use crate::decompose::Groups;
    use crate::logic::{Logic, T};
    let f = Logic::new(false);
    let p = f.inputs(4);
    let (a, b, c) = (p[0].one, p[1].one, p[2].one);
    let first = f.and(a, b);
    let second = f.xor(first, c);
    let end = Instant::now() + Duration::from_secs(5);
    // Both cuts have drivers, and one of them depends on the other.
    // A free replacement would allow a spurious counterexample.
    let mut safe = Groups::default();
    safe.add(
        "impossible",
        0,
        &[f.and(first, -a), f.and(f.and(first, second), c)],
    );
    assert!(matches!(
        safe.split_on(&f, &[second, first], end).unwrap(),
        Answer::Unsat
    ));
    for pattern in 0..4 {
        let on = |i: usize, lit: i32| if (pattern >> i) & 1 == 1 { lit } else { -lit };
        let bad = f.and(on(0, first), on(1, second));
        let mut check = Groups {
            guard: Some(T),
            ..Default::default()
        };
        check.add("selected", 0, &[bad]);
        let Answer::Sat(m) = check.split_on(&f, &[first, second], end).unwrap() else {
            panic!("missed branch {pattern}")
        };
        assert_eq!(holds(&m, a) && holds(&m, b), pattern & 1 != 0);
        assert_eq!(
            (holds(&m, a) && holds(&m, b)) ^ holds(&m, c),
            pattern & 2 != 0
        );
        assert!(holds(&m, bad));
    }
    let mut broken = Groups::default();
    broken.add("unclosed", 0, &[first]);
    assert!(broken.split_on(&f, &[first, first], end).is_err());
    assert!(broken.split_on(&f, &[-first], end).is_err());
    assert!(matches!(
        broken.split_on(&f, &[first], Instant::now()).unwrap(),
        Answer::Open
    ));
}

#[test]
fn separate_right_child_check_preserves_the_active_stack() {
    use crate::logic::{number, Bit, Logic, F, T};
    use std::collections::BTreeMap;
    let f = Logic::new(false);
    let mut p = BTreeMap::new();
    let mut out = BTreeMap::new();
    for (j, name) in ["clk", "reset"].iter().enumerate() {
        let x = f.inputs(1)[0].one;
        p.insert(format!("i_{name}_0"), x);
        out.insert(format!("e0_event:{j}:true_0"), x);
    }
    for (name, n) in [
        ("top_state", 2),
        ("build_state", 2),
        ("sort_state", 3),
        ("next_free_node", 3),
        ("input_index", 3),
        ("root", 3),
        ("current_node", 3),
        ("sp", 3),
        ("left_child", 12),
        ("right_child", 12),
        ("stack", 12),
        ("done", 1),
    ] {
        for (j, b) in f.inputs(n).iter().enumerate() {
            p.insert(format!("q_{name}_{j}"), b.one);
            out.insert(format!("d_{name}_{j}"), b.one);
            out.insert(format!("e0_next:{name}_{j}"), b.one);
        }
    }
    let state: Vec<_> = (0..3)
        .map(|j| Bit::bool(p[&format!("q_sort_state_{j}")]))
        .collect();
    let visit = Bit::bool(f.same(&state, &number(3, 3), false));
    let check = Bit::bool(f.same(&state, &number(4, 3), false));
    let next = f.mux(visit, &number(4, 3), &f.mux(check, &number(2, 3), &state));
    for (j, b) in next.iter().enumerate() {
        out.insert(format!("d_sort_state_{j}"), b.one);
        out.insert(format!("e0_next:sort_state_{j}"), b.one);
    }
    let end = Instant::now() + Duration::from_secs(5);
    let guard = tree_fixture(&f, &p, &out, T, end)
        .unwrap()
        .unwrap();
    let top = f.and(-p["q_top_state_0"], p["q_top_state_1"]);
    let done = f.same(&state, &number(5, 3), false);
    assert!(matches!(
        crate::decompose::query(&f, &[top, done, guard], end).unwrap(),
        Answer::Sat(_)
    ));
    // Visit cannot change the pointer to an out-of-range value just
    // before the deferred right-child read.
    let changed = f.mux(visit, &[Bit::bool(T)], &[Bit::bool(p["q_current_node_2"])])[0].one;
    assert_ne!(changed, F);
    out.insert("d_current_node_2".into(), changed);
    out.insert("e0_next:current_node_2".into(), changed);
    assert!(tree_fixture(&f, &p, &out, T, end)
        .unwrap()
        .is_none());
}

#[test]
fn signed_parity_cancellation_preserves_guarded_differences() {
    use crate::logic::{Bit, Logic};
    let f = Logic::new(false);
    let p = f.inputs(6);
    let [a, b, c, d, e, g] = std::array::from_fn(|i| p[i].one);
    for (x, y) in [
        (f.xor(c, a), f.xor(c, b)),
        (f.xor(c, a), f.xor(b, c)),
        (f.xor(a, b), f.xor(b, d)),
        (f.xor(c, b), f.xor(c, d)),
        (f.xor(a, b), f.xor(c, d)),
        (
            f.and(g, -f.xor(e, f.xor(c, a))),
            f.and(g, f.xor(e, f.xor(c, b))),
        ),
    ] {
        for left in [x, -x] {
            for right in [y, -y] {
                let bad = -f.same(&[Bit::bool(left)], &[Bit::bool(right)], false);
                let mut m = vec![false; f.operations().len()];
                for i in 0..64 {
                    for (k, v) in p.iter().enumerate() {
                        m[v.one as usize] = (i >> k) & 1 != 0;
                    }
                    f.replay(&mut m, &[]).unwrap();
                    assert_eq!(holds(&m, bad), holds(&m, left) ^ holds(&m, right));
                }
            }
        }
    }
}

#[test]
fn reference_reduction_replays_rare_models_under_the_guard() {
    use crate::decompose::Groups;
    use crate::logic::Logic;
    let f = Logic::new(false);
    let pins = f.inputs(1040);
    let event = f.all(pins.iter().map(|v| v.one));
    let gate = pins[0].one;
    for guard in [-gate, gate] {
        let mut check = Groups {
            guard: Some(guard),
            ..Default::default()
        };
        for i in 0..8 {
            check.add("rare", i, &[event]);
        }
        let answer = check
            .reference(
                &f,
                &Default::default(),
                &Default::default(),
                &[],
                Instant::now() + Duration::from_secs(5),
            )
            .unwrap();
        match answer {
            Answer::Sat(m) => {
                assert!(guard == gate && holds(&m, event) && pins.iter().all(|v| holds(&m, v.one)))
            }
            Answer::Unsat => assert_eq!(guard, -gate),
            Answer::Open => panic!("rare model did not close"),
        }
    }
}

#[test]
fn watch_list_moves_keep_every_live_entry_across_growth_and_reset() {
    use crate::sat::WatchLists;
    let mut lists = WatchLists::default();
    for width in [3, 257, 4, 1024, 2, 41] {
        lists.reset(width);
        let mut expected = vec![Vec::new(); width];
        for i in 0..4096 {
            let src = (i * 53 + 1) % width;
            let dst = (src + 1) % width;
            lists.push(src, i);
            expected[src].push(i);
            if i % 3 != 0 {
                let pos = (i * 17) % expected[src].len();
                let old = expected[src].swap_remove(pos);
                expected[dst].push(old);
                let offset = lists.span(src).start + pos;
                lists.relocate(src, offset, dst);
            }
        }
        for (i, actual) in expected.iter().enumerate() {
            assert_eq!(&lists.data[lists.span(i)], actual.as_slice());
        }
    }
}

#[test]
fn independent_unit_scan_matches_watch_replay_after_rollbacks() {
    // Deliberately avoid watch tables, solver propagation and replay helpers.
    fn scan(n: usize, db: &[Vec<i32>], candidate: &[i32]) -> bool {
        let mut assigned = vec![0; n + 1];
        for &v in candidate {
            let k = v.unsigned_abs() as usize;
            if assigned[k] == v {
                return true;
            }
            assigned[k] = -v;
        }
        loop {
            let mut changed = false;
            for clause in db {
                let mut unit = 0;
                let mut unresolved = 0;
                for &v in clause {
                    let val = assigned[v.unsigned_abs() as usize];
                    if val == v {
                        unresolved = 2;
                        break;
                    }
                    if val == 0 {
                        unit = v;
                        unresolved += 1;
                    }
                }
                if unresolved == 0 {
                    return true;
                }
                if unresolved == 1 {
                    assigned[unit.unsigned_abs() as usize] = unit;
                    changed = true;
                }
            }
            if !changed {
                return false;
            }
        }
    }
    let mut verify = crate::rup::Checker::new(1, &[]);
    let mut seed = 17817u32;
    let mut draw = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        seed
    };
    let mut answers = [0, 0];
    for n in [6, 13, 7, 48, 5, 18] {
        let mut db = vec![];
        // No repeated variable in a row, so the scan needs no normalization.
        for _ in 0..n * 4 {
            let size = 2 + draw() as usize % 4;
            let mut row: Vec<i32> = vec![];
            while row.len() < size {
                let x = (1 + draw() as usize % n) as i32;
                if row.iter().all(|v| v.abs() != x) {
                    row.push(if draw() & 0x80000000 == 0 { x } else { -x });
                }
            }
            db.push(row);
        }
        verify.restart(n, &db);
        for x in 1..=n as i32 {
            for y in 1..=n as i32 {
                for q in [[x, -y], [-x, y], [x, y]] {
                    let truth = scan(n, &db, &q);
                    answers[truth as usize] += 1;
                    assert_eq!(verify.implies(&q), truth, "n={n} {q:?}");
                }
            }
        }
    }
    assert!(answers.iter().all(|v| *v > 0));
}
