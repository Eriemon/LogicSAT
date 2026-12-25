use super::*;

// Q0 is a direct input delay, Q1 observes its complement and Q2/Q3 swap.
// The two requests share one gate memory and split exactly at a block edge.
#[test]
fn pin_and_state_history_survive_a_block_boundary() {
    let mut wave = Wave {
        values: vec![0; 8],
        gates: vec![(7, Op::Parity(2, 3))],
        outputs: vec![3, 4, 5, 6, 7],
    };
    let state = vec![
        (3, 2, false, String::new()),
        (4, -2, true, String::new()),
        (5, 6, true, String::new()),
        (6, 5, false, String::new()),
    ];
    let samples: Vec<u64> = (0..64)
        .map(|i| 0x8765432101abcdefu64.rotate_left(i))
        .collect();
    let mut rows = vec![0; 9 * 64];
    let (a, b) = rows.split_at_mut(9 * 32);
    wave.block(&state, &[2], &samples, 0, a);
    wave.block(&state, &[2], &samples, 32, b);
    for (t, row) in rows.chunks_exact(9).enumerate() {
        let previous = if t == 0 { 0 } else { samples[t - 1] };
        let odd = if t % 2 == 0 { !0 } else { 0 };
        assert_eq!(&row[..4], &[previous, !previous, odd, !odd], "cycle {t}");
        assert_eq!(&row[4..8], &row[..4]);
        assert_eq!(row[8], samples[t] ^ previous);
    }
}

#[test]
fn cone_partitions_preserve_independent_queries_with_one_or_many_workers() {
    use std::time::{Duration, Instant};
    let f = Logic::new(false);
    let pins = f.inputs(80);
    let mut paths = vec![];
    let mut fixed = vec![];
    let mut expected = std::collections::BTreeSet::new();
    for (j, b) in pins.iter().enumerate() {
        if j % 3 == 0 {
            fixed.push(vec![-b.one]);
            expected.insert(b.one);
        }
        paths.push((b.one, vec![b.one]));
    }
    for (partitions, workers) in [(1, 1), (20, 1), (20, 3), (20, 8), (4, 8)] {
        let result = check_paths(
            &f,
            &[],
            &fixed,
            &paths,
            (partitions, workers),
            Instant::now() + Duration::from_secs(4),
            Duration::from_millis(100),
            false,
        )
        .unwrap();
        assert_eq!(result, expected);
    }
}
