//! Opt-in exclusive stage timing. Never used for search or proof selection.
use std::cell::Cell;
use std::sync::{
    atomic::{AtomicU64, Ordering},
    OnceLock,
};
use std::time::Instant;

#[derive(Clone, Copy)]
pub enum Stage {
    Dispatch,
    Parse,
    Link,
    Model,
    Frame,
    Arithmetic,
    Cofactor,
    Diagram,
    Cnf,
    Search,
    Propagate,
    Analyze,
    Order,
    Proof,
    ModelReplay,
    BlifWrite,
    BlifCheck,
    Startup,
    Read,
}
const LABELS: [&str; 19] = [
    "dispatch",
    "parse",
    "link",
    "model",
    "frame",
    "arithmetic",
    "cofactor",
    "diagram",
    "cnf",
    "search",
    "propagate",
    "analyze",
    "order",
    "proof",
    "model_replay",
    "blif_write",
    "blif_check",
    "startup",
    "read",
];
static ENABLED: OnceLock<bool> = OnceLock::new();
static CALLS: AtomicU64 = AtomicU64::new(0);
static CONFLICTS: AtomicU64 = AtomicU64::new(0);

/// Inclusive wall time around a top-level group of queries. Counts include
/// child workers. Unlike the per-thread timings this includes parallel waits.
pub struct Group(&'static str, Option<(Instant, u64, u64)>);

pub fn group(label: &'static str) -> Group {
    Group(
        label,
        (ENABLED.get() == Some(&true)).then(|| {
            (
                Instant::now(),
                CALLS.load(Ordering::Relaxed),
                CONFLICTS.load(Ordering::Relaxed),
            )
        }),
    )
}

impl Drop for Group {
    fn drop(&mut self) {
        if let Some((t, c, k)) = self.1 {
            eprintln!(
                "> INFO: [group] {} wall_ns={} calls={} conflicts={}",
                self.0,
                t.elapsed().as_nanos(),
                CALLS.load(Ordering::Relaxed) - c,
                CONFLICTS.load(Ordering::Relaxed) - k
            );
        }
    }
}
static NS: [AtomicU64; LABELS.len()] = [const { AtomicU64::new(0) }; LABELS.len()];
thread_local! {static NESTED:Cell<u64>=const {Cell::new(0)};}
pub struct Span(Option<(Stage, Instant, u64)>);
#[inline]
pub fn start(stage: Stage) -> Span {
    let enabled = *ENABLED.get_or_init(|| matches!(std::env::var("LOGICSAT_PROFILE").as_deref(), Ok("1" | "stages")));
    if enabled {
        match stage {
            Stage::Search => {
                CALLS.fetch_add(1, Ordering::Relaxed);
            }
            Stage::Analyze => {
                CONFLICTS.fetch_add(1, Ordering::Relaxed);
            }
            _ => {}
        }
    }
    Span(enabled.then(|| (stage, Instant::now(), NESTED.with(|v| v.replace(0)))))
}

impl Drop for Span {
    #[inline]
    fn drop(&mut self) {
        if let Some((stage, begin, parent)) = self.0 {
            let elapsed = begin.elapsed().as_nanos() as u64;
            let nested = NESTED.with(|v| v.replace(parent + elapsed));
            NS[stage as usize].fetch_add(elapsed.saturating_sub(nested), Ordering::Relaxed);
        }
    }
}

static PROJECTIONS: AtomicU64 = AtomicU64::new(0);
static BASE_ROWS: AtomicU64 = AtomicU64::new(0);
pub fn projection(rows: usize) {
    if ENABLED.get() == Some(&true) {
        PROJECTIONS.fetch_add(1, Ordering::Relaxed);
        BASE_ROWS.fetch_add(rows as u64, Ordering::Relaxed);
    }
}
static REUSED_MODELS: AtomicU64 = AtomicU64::new(0);
pub fn reused_model() {
    if ENABLED.get() == Some(&true) {
        REUSED_MODELS.fetch_add(1, Ordering::Relaxed);
    }
}
static DATABASES: AtomicU64 = AtomicU64::new(0);
static QUESTIONS: AtomicU64 = AtomicU64::new(0);
static LEARNED: AtomicU64 = AtomicU64::new(0);
static PREFIX: AtomicU64 = AtomicU64::new(0);

pub fn incremental(first: bool, rows: usize, levels: usize) {
    if ENABLED.get() == Some(&true) {
        DATABASES.fetch_add(u64::from(first), Ordering::Relaxed);
        QUESTIONS.fetch_add(1, Ordering::Relaxed);
        LEARNED.fetch_add(rows as u64, Ordering::Relaxed);
        PREFIX.fetch_add(levels as u64, Ordering::Relaxed);
    }
}

pub fn cuts(hits: usize, stored: usize) {
    if ENABLED.get() == Some(&true) {
        eprintln!("> INFO: [sweep_cache] hits={hits} stored={stored}");
    }
}
pub fn report(begin: Instant) {
    if ENABLED.get() != Some(&true) {
        return;
    }
    let wall = begin.elapsed().as_nanos();
    let values = LABELS
        .iter()
        .zip(&NS)
        .map(|(label, n)| format!("{label}={}", n.load(Ordering::Relaxed)))
        .collect::<Vec<_>>();
    eprintln!("> INFO: [profile] ns {}", values.join(" "));
    eprintln!("> INFO: [process] main_ns={wall}");
    if QUESTIONS.load(Ordering::Relaxed) > 0 {
        eprintln!(
            "> INFO: [prepared] projections={} rows={}",
            PROJECTIONS.load(Ordering::Relaxed),
            BASE_ROWS.load(Ordering::Relaxed)
        );
        eprintln!(
            "> INFO: [incremental] contexts={} queries={} learned={} kept_levels={} reused_models={}",
            DATABASES.load(Ordering::Relaxed),
            QUESTIONS.load(Ordering::Relaxed),
            LEARNED.load(Ordering::Relaxed),
            PREFIX.load(Ordering::Relaxed),REUSED_MODELS.load(Ordering::Relaxed)
        );
    }
}

pub fn successor_batch(
    round: usize,
    variables: usize,
    clauses: usize,
    models: usize,
    active: usize,
    nodes: usize,
) {
    if ENABLED.get() == Some(&true) {
        eprintln!("> INFO: [project_detail] round={round} variables={variables} clauses={clauses} models={models} active={active} replay_nodes={nodes}");
    }
}
