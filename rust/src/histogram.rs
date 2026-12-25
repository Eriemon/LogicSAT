//! A sufficient induction rule for a bounded histogram followed by an
//! prefix or suffix pass and reverse extraction. Signal names identify a
//! proposed recurrence only. Every transition premise is checked on the
//! current graph before the derived bound can enter another proof.
use crate::decompose::Groups;
use crate::logic::{number, Bit, Logic, Word, F, T, ZERO};
use crate::rtl::Res;
use crate::sat::{Answer, Lit};
use std::collections::{BTreeMap, HashSet};
use std::time::Instant;

type Pins = BTreeMap<String, Lit>;
fn word(p: &Pins, name: &str) -> Word {
    (0..)
        .map_while(|j| p.get(&format!("{name}_{j}")).copied().map(Bit::bool))
        .collect()
}

fn read(f: &Logic, table: &[Word], address: &[Bit]) -> Word {
    let mut level = table.to_vec();
    for &b in address {
        if level.len() == 1 {
            break;
        }
        level = level
            .chunks_exact(2)
            .map(|pair| f.mux(b, &pair[1], &pair[0]))
            .collect();
    }
    level.pop().unwrap()
}

// A histogram can start empty at admission, on leaving maximum search,
// or by replacing the first count. A sample chooses which *proof* to try.
#[derive(PartialEq)]
enum Clear {
    Admit,
    Enter,
    First,
}

pub(crate) fn bound(
    f: &Logic,
    p: &Pins,
    out: &Pins,
    base: Lit,
    deadline: Instant,
) -> Res<Option<Lit>> {
    let state = word(p, "q_current_state");
    let count = word(p, "q_count_cnt");
    let build = word(p, "q_build_cnt");
    let prefix = word(p, "q_prefix_cnt");
    let max = word(p, "q_max_val");
    let c = count.len();
    let w = prefix.len();
    if state.len() != 4
        || !(2..=5).contains(&c)
        || !(2..=8).contains(&w)
        || build.len() != c
        || max.len() != w
    {
        return Ok(None);
    }
    let n = 1usize << (c - 1);
    let bins = 1usize << w;
    let Some(&rst) = p.get("i_rst_0") else {
        return Ok(None);
    };
    let Some(&clk) = p.get("i_clk_0") else {
        return Ok(None);
    };
    // The induction steps below use one clock and a common async reset.
    // Other writers or another event domain require a different lemma.
    if out.get("e0_event:0:true_0") != Some(&clk)
        || out.get("e0_event:1:true_0") != Some(&rst)
        || out.keys().any(|k| {
            k.starts_with('e')
                && !(k.starts_with("e0_next:")
                    || k == "e0_event:0:true_0"
                    || k == "e0_event:1:true_0")
        })
    {
        return Ok(None);
    }
    let mut legal = HashSet::new();
    let mut add = |key: String, len: usize| -> Option<(Word, Word)> {
        let q = word(p, &format!("q_{key}"));
        let d = word(out, &format!("d_{key}"));
        if q.len() != len || d.len() != len {
            return None;
        }
        for (j, (&old, &next)) in q.iter().zip(&d).enumerate() {
            if old.one <= 1
                || !legal.insert(old.one)
                || *out.get(&format!("e0_next:{key}_{j}")).unwrap_or(&old.one) != next.one
            {
                return None;
            }
        }
        Some((q, d))
    };
    let Some((_, ns)) = add("current_state".into(), 4) else {
        return Ok(None);
    };
    let Some((_, nc)) = add("count_cnt".into(), c) else {
        return Ok(None);
    };
    let Some((_, nb)) = add("build_cnt".into(), c) else {
        return Ok(None);
    };
    let Some((_, np)) = add("prefix_cnt".into(), w) else {
        return Ok(None);
    };
    let Some((_, nm)) = add("max_val".into(), w) else {
        return Ok(None);
    };
    let Some(data) = (0..n)
        .map(|i| add(format!("data_array[{i}]"), w))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let Some(hist) = (0..bins)
        .map(|i| add(format!("count_array[{i}]"), c))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(None);
    };
    let keys: Vec<_> = data.iter().map(|s| s.0.clone()).collect();
    let counters: Vec<_> = hist.iter().map(|s| s.0.clone()).collect();
    let eq = |a: &Word, x: usize| f.same(a, &number(x as u128, a.len()), false);
    let s = |i| eq(&state, i);
    let next = |i| eq(&ns, i);
    let count_key = read(f, &keys, &count);
    let reverse: Word = build.iter().map(|x| x.flip()).collect();
    let key = read(f, &keys, &reverse);
    let value = read(f, &counters, &key);
    let in_range = f.and(
        -eq(&value, 0),
        f.binary("<=", value, number(n as u128, c))[0].one,
    );
    // A counter may either leave its phase at the last item or use
    // a separate terminal cycle. This observation proposes the variant;
    // the transition obligations below establish it for all inputs.
    let mut sample = vec![false; f.operations().len()];
    for (i, x) in state.iter().enumerate() {
        sample[x.one as usize] = 3usize >> i & 1 == 1;
    }
    for (i, x) in count.iter().enumerate() {
        sample[x.one as usize] = (n - 1) >> i & 1 == 1;
    }
    f.replay(&mut sample, &[])?;
    let suffix = ns
        .iter()
        .enumerate()
        .all(|(i, b)| crate::sat::holds(&sample, b.one) == (3usize >> i & 1 == 1));
    // Probe the first prefix cycle with tally[0]=1, tally[1]=0.
    // A look-ahead writer already updates bucket 1 here. The transition
    // proof still checks all buckets for every phase and input.
    sample.fill(false);
    sample[state[2].one as usize] = true;
    sample[max[0].one as usize] = true;
    sample[counters[0][0].one as usize] = true;
    f.replay(&mut sample, &[])?;
    let lookahead = !suffix && crate::sat::holds(&sample, hist[1].1[0].one);
    let active_count = if suffix { -eq(&count, n) } else { T };
    let active_build = if suffix { -eq(&build, n) } else { T };
    let selected = f.or(-f.and(s(5), active_build), in_range);
    let shape = |st: &Word, ct: &Word, bt: &Word, pt: &Word, mx: &Word| {
        if suffix {
            // The extra cycle is not an extraction. The input array
            // and buckets need no initialization outside their phase.
            f.all([
                -st[3].one,
                f.or(
                    -eq(st, 3),
                    f.binary("<=", ct.clone(), number(n as u128, c))[0].one,
                ),
                f.or(
                    -eq(st, 5),
                    f.binary("<=", bt.clone(), number(n as u128, c))[0].one,
                ),
            ])
        } else {
            f.all([
                -st[3].one,
                -ct[c - 1].one,
                -bt[c - 1].one,
                f.or(eq(st, 3), eq(ct, 0)),
                f.or(eq(st, 5), eq(bt, 0)),
                f.or(eq(st, 4), eq(pt, 0)),
                f.or(-eq(st, 4), f.binary("<=", pt.clone(), mx.clone())[0].one),
            ])
        }
    };
    let now = shape(&state, &count, &build, &prefix, &max);
    let after = shape(&ns, &nc, &nb, &np, &nm);
    let step = |old: &Word, new: &Word| {
        f.same(
            new,
            &f.binary("+", old.clone(), number(1, old.len())),
            false,
        )
    };
    let advance = |phase: usize, stay: Lit, last: Lit| {
        let same = f.all([s(phase), next(phase), stay, -last]);
        f.or(same, f.all([s(phase), next(phase + 1), last]))
    };
    let mut ok = vec![f.and(s(7), next(0))];
    for phase in [0, 1, 2, 6] {
        ok.push(f.and(s(phase), f.or(next(phase), next(phase + 1))));
    }
    let terminal = if suffix { n } else { n - 1 };
    let last_prefix = if suffix {
        f.binary(">", prefix.clone(), max.clone())[0].one
    } else {
        f.same(&prefix, &max, false)
    };
    ok.push(advance(3, step(&count, &nc), eq(&count, terminal)));
    ok.push(advance(
        4,
        f.and(step(&prefix, &np), f.same(&max, &nm, false)),
        last_prefix,
    ));
    ok.push(advance(5, step(&build, &nb), eq(&build, terminal)));
    let mut rules = Groups {
        guard: Some(f.and(base, now)),
        ..Default::default()
    };
    rules.add(
        "control",
        0,
        &[-after, -f.or(f.and(rst, next(0)), f.and(-rst, f.any(ok)))],
    );
    if suffix {
        // Check each phase entry independently: the terminal cycle must
        // hold all counts and start the following phase at zero.
        for (phase, dest) in [(2, &nc), (3, &np), (4, &nb)] {
            rules.add(
                "entry",
                phase,
                &[f.all([s(phase), next(phase + 1), -eq(dest, 0)])],
            );
        }
    }
    let stable = f.and(-rst, f.any([s(3), s(4), s(5)]));
    for (i, (q, d)) in data.iter().enumerate() {
        rules.add("stable", i, &[f.and(stable, -f.same(q, d, false))]);
    }
    let probe = |phase: u128| -> Res<usize> {
        let mut model = vec![false; f.operations().len()];
        for (i, x) in state.iter().enumerate() {
            model[x.one as usize] = phase >> i & 1 == 1;
        }
        if let Some(&start) = p.get("i_start_0") {
            model[start as usize] = true;
        }
        model[hist[0].0[0].one as usize] = true;
        f.replay(&mut model, &[])?;
        Ok(hist[0].1.iter().enumerate().fold(0, |v, (j, b)| {
            v | ((crate::sat::holds(&model, b.one) as usize) << j)
        }))
    };
    let clear = if probe(3)? == 1 {
        Clear::First
    } else if probe(0)? == 0 {
        Clear::Admit
    } else {
        Clear::Enter
    };
    // The expected word for each phase uses a shared symbolic read.
    // Wrapping addition is safe only because the proof below counts at
    // most n keys in c bits. Never assume this for an unchecked recurrence.
    let start_count = eq(&count, 0);
    let index = if suffix {
        f.binary("-", max.clone(), prefix.clone())
    } else if lookahead {
        f.binary("+", prefix.clone(), number(1, w))
    } else {
        prefix.clone()
    };
    let adjacent = f.binary(if suffix { "+" } else { "-" }, index.clone(), number(1, w));
    let plus = f.binary(
        "+",
        read(f, &counters, &index),
        read(f, &counters, &adjacent),
    );
    // When max is the largest representable key a suffix counter can
    // wrap. The checked transition predicate keeps this phase forever
    // until reset (there is no exit value greater than max). No bound is
    // needed on those buckets; no extraction can follow without reset.
    let finite = if suffix { -eq(&max, bins - 1) } else { T };
    // For the forward writer, an idle final cycle must not wrap max+1
    // to bucket zero. While selected, prefix < max guarantees no wrap.
    let summing = if suffix || lookahead {
        f.binary("<", prefix.clone(), max.clone())[0].one
    } else {
        T
    };
    let decrement = f.binary("-", read(f, &counters, &key), number(1, c));
    let first = if clear == Clear::First {
        start_count
    } else {
        F
    };
    let zero = vec![ZERO; c];
    let inc = f.binary(
        "+",
        f.mux(Bit::bool(first), &zero, &read(f, &counters, &count_key)),
        number(1, c),
    );
    let before_prefix = f.all([-rst, s(4), finite]);
    let entering = f.and(s(2), next(3));
    let start = f.and(s(0), next(1));
    for (i, (old, new)) in hist.iter().enumerate() {
        if clear == Clear::Admit {
            rules.add(
                "clear_admit",
                i,
                &[
                    f.and(start, -eq(new, 0)),
                    f.all([f.or(s(1), s(2)), eq(old, 0), -eq(new, 0), -rst]),
                ],
            );
        } else if clear == Clear::Enter {
            rules.add("clear_entry", i, &[f.and(entering, -eq(new, 0))]);
        }
        let preserve = f.mux(Bit::bool(first), &zero, old);
        for (active, chosen, updated, prior) in [
            (
                f.and(-rst, s(3)),
                f.and(active_count, eq(&count_key, i)),
                &inc,
                &preserve,
            ),
            (
                before_prefix,
                if i == 0 {
                    F
                } else {
                    f.and(summing, eq(&index, i))
                },
                &plus,
                old,
            ),
            (
                f.and(-rst, s(5)),
                f.and(active_build, eq(&key, i)),
                &decrement,
                old,
            ),
        ] {
            let expected = f.mux(Bit::bool(chosen), updated, prior);
            rules.add(
                "bucket",
                i,
                &[f.and(active, -f.same(new, &expected, false))],
            );
        }
    }
    // No step relies on the rank bound being proved. Counts after the
    // scan are the occurrence counts of all records. Prefix replacement
    // sums disjoint bins. Thus each bin is at most n and covers its own
    // multiplicity. Extraction decrements only the bin of the next record,
    // retaining that lower bound for the remaining prefix of records.
    if matches!(rules.split(f, p, deadline)?, Answer::Unsat) {
        println!(
            "c histogram recurrence proved records={n} bins={bins} suffix={suffix} lookahead={lookahead} groups={}",
            rules.groups
        );
        return Ok(Some(f.and(now, selected)));
    }
    Ok(None)
}
