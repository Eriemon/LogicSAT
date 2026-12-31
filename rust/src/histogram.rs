//! A sufficient induction rule for a bounded histogram followed by an
//! prefix or suffix pass and reverse extraction. Only the transition
//! relation and storage geometry propose roles for the induction kernel.
use crate::transition::{unique, Register, Transition};
use crate::decompose::Groups;
use crate::logic::{number, Bit, Logic, Word, F, T, ZERO};
use crate::rtl::Res;
use crate::sat::{Answer, Lit};
use std::collections::BTreeMap;
use std::time::Instant;

type Pins = BTreeMap<String, Lit>;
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

struct Binding<'a> {
    control: [&'a Register; 5],
    data: &'a [&'a Register],
    counts: &'a [&'a Register],
}

// Group only contiguous indexed words, in numeric subscript order.
// A sample chooses roles. Every row and every transition is proved below.
fn tables(view: &Transition) -> Vec<Vec<&Register>> {
    let mut groups: BTreeMap<&str, BTreeMap<usize, &Register>> = BTreeMap::new();
    for (key, reg) in &view.words {
        if let Some((name, index)) = key.strip_suffix(']').and_then(|x| x.rsplit_once('[')) {
            if let Ok(i) = index.parse::<usize>() {
                if groups.entry(name).or_default().insert(i, reg).is_some() {
                    return Vec::new();
                }
            }
        }
    }
    groups.into_values().filter(|rows| rows.keys().copied().eq(0..rows.len()))
        .map(|rows| rows.into_values().collect()).collect()
}

fn bind<'a>(f: &Logic, view: &'a Transition, arrays: &'a [Vec<&'a Register>],
    deadline: Instant) -> Res<Option<Binding<'a>>> {
    let words: Vec<_> = view.words.iter().filter(|(key,_)| !key.contains('['))
        .map(|(_,r)| r).collect();
    let mut result = None;
    for hist in arrays {
        let bins = hist.len();
        if !bins.is_power_of_two() || !(4..=256).contains(&bins) { continue; }
        let w = bins.trailing_zeros() as usize;
        let c = hist[0].q.len();
        if !(2..=5).contains(&c) || hist.iter().any(|r| r.q.len() != c) { continue; }
        let n = 1usize << (c-1);
        if !arrays.iter().any(|a| a.len() == n && a.iter().all(|r| r.q.len() == w)) {
            continue;
        }
        for &state in words.iter().filter(|r| r.q.len() == 4) {
            if Instant::now() >= deadline { return Ok(None); }
            let count_step = view.sample(f, &[(state,3)], false)?;
            if !state.reads(&count_step,3) || !hist[0].reads(&count_step,1) { continue; }
            let build_step = view.sample(f, &[(state,5)], false)?;
            if !state.reads(&build_step,5) { continue; }
            let progress = |r: &&Register| r.q.len() == c && r.q != state.q;
            let Some(count) = unique(words.iter().copied().filter(progress)
                .filter(|r| r.reads(&count_step,1) && r.reads(&build_step,0))) else { continue };
            let Some(build) = unique(words.iter().copied().filter(progress)
                .filter(|r| r.reads(&build_step,1) && r.reads(&count_step,0))) else { continue };
            let controls = || words.iter().copied().filter(|r| r.q.len() == w &&
                r.q != state.q && r.q != count.q && r.q != build.q);
            for maximum in controls() {
                if Instant::now() >= deadline { return Ok(None); }
                let step = view.sample(f, &[(state,4),(maximum,2)], false)?;
                if !state.reads(&step,4) || !maximum.reads(&step,2) { continue; }
                let Some(prefix) = unique(controls().filter(|r| r.reads(&step,1)))
                    else { continue };
                for data in arrays {
                    if data.len() != n || data.iter().any(|r| r.q.len() != w)
                        || data[0].q == hist[0].q { continue; }
                    if Instant::now() >= deadline { return Ok(None); }
                    let changed = view.sample(f, &[(state,3),(data[0],1)], false)?;
                    if hist[0].reads(&changed,0) && hist[1].reads(&changed,1) {
                        if result.is_some() { return Ok(None); }
                        result = Some(Binding { control: [state,count,build,prefix,maximum],
                                                data, counts: hist });
                    }
                }
            }
        }
    }
    Ok(result)
}

pub(crate) fn bound(
    f: &Logic,
    p: &Pins,
    out: &Pins,
    base: Lit,
    deadline: Instant,
) -> Res<Option<Lit>> {
    let Some(view) = Transition::read(f,p,out) else { return Ok(None) };
    let arrays = tables(&view);
    let Some(binding) = bind(f,&view,&arrays,deadline)? else { return Ok(None) };
    let [st,ct,bt,pt,mx] = binding.control;
    let rst = view.reset;
    let both = |r: &Register| (r.q.clone(),r.d.clone());
    let (state,ns) = both(st);
    let (count,nc) = both(ct);
    let (build,nb) = both(bt);
    let (prefix,np) = both(pt);
    let (max,nm) = both(mx);
    let c = count.len();
    let w = prefix.len();
    let n = binding.data.len();
    let bins = binding.counts.len();
    let data: Vec<_> = binding.data.iter().map(|r| both(r)).collect();
    let hist: Vec<_> = binding.counts.iter().map(|r| both(r)).collect();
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
        for &pin in &view.enables {
            model[pin as usize] = true;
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
    if matches!(rules.split_on(f, &state.iter().map(|b| b.one).collect::<Vec<_>>(), deadline)?, Answer::Unsat) {
        println!(
            "c histogram recurrence proved records={n} bins={bins} suffix={suffix} lookahead={lookahead} groups={}",
            rules.groups
        );
        return Ok(Some(f.and(now, selected)));
    }
    Ok(None)
}
