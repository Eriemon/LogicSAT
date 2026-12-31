//! Native CLI. Only text inputs, proof records and RTL cross the process boundary.
mod blif;
mod cells;
mod clocking;
mod counterexample;
mod decompose;
mod diagram;
mod division;
mod elab;
mod equiv;
mod feedback;
mod flipflop;
mod formal;
mod hierarchy;
mod histogram;
mod induction;
mod logic;
mod netlist;
mod profile;
mod proof;
mod refinement;
mod rtl;
mod rtlil;
mod rules;
mod rup;
mod sat;

mod script;
mod sim;
mod skywater;
mod storage;
mod sweep;
#[cfg(test)]
#[path = "../../tests/rust/test_incremental.rs"]
mod test_incremental;
mod transition;
mod wave;
mod word_cells;

use rtl::Res;
use sat::{Formula, Verdict};
use std::{
    env, fs,
    io::{self, Read},
    process::ExitCode,
};

fn check_proof(n: usize, db: Formula) -> Res<bool> {
    verify("drup", n, db)
}
fn verify(mode: &str, n: usize, db: Formula) -> Res<bool> {
    let mut proof = String::new();
    io::stdin()
        .take(64 * 1024 * 1024 + 1)
        .read_to_string(&mut proof)
        .map_err(|e| e.to_string())?;
    if proof.len() > 64 * 1024 * 1024 {
        return Err("proof too large".into());
    }
    let derived = proof::verify(mode, n, &db, &proof)?;
    match mode {
        "derive" => print!("{derived}"),
        "drup" => println!("VERIFIED RUP"),
        _ => println!("VERIFIED {}", mode.to_ascii_uppercase()),
    }
    Ok(true)
}

fn execute(args: Vec<String>) -> Res<bool> {
    if args == ["eqy", "--version"] || args == ["--version"] {
        println!("LogicSAT {} native Rust", env!("CARGO_PKG_VERSION"));
        return Ok(true);
    }
    if args.is_empty() || args[0] == "--help" || args == ["eqy", "--help"] || args == ["eqy", "-h"]
    {
        println!("LogicSAT
  logicsat eqy [-d DIR] [-j JOBS] [-m] [-g] [-k] [-c|-b|-f|-t] [-P PATTERN] [-p stat PARTITION] JOB.eqy
  logicsat eqy --init-config-file CONFIG TOP GOLD GATE
  logicsat read TOP FILE... [-ip-boundary mig_axis]
  logicsat blif TOP|-auto-top|-hierarchy-top FILE... [-expose-wire NAME] > mapped.blif
  logicsat equiv-json TOP [-set-init-zero | -reset PIN LEVEL] FILE... -- REFERENCE.json
  logicsat equiv-blif TOP|-auto-top|-hierarchy-top FILE... [-expose-wire NAME] < mapped.blif
  logicsat -p \"read_verilog FILE; prep -top TOP; sat OPTIONS\" | -s JOB.ys
  logicsat sat FILE.cnf
  logicsat drup|drat|lrat|derive FILE.cnf < proof
  logicsat read|sat TOP FILE... [options]
  logicsat equiv|induct|prove|cnf|check TOP GOLD... -- GATE... [options]
  -set-init-def  -set-init-undef  -set-def-inputs  -set-def NET  -set-any-undef NET  -set-all-undef NET\n  -set PORT VALUE  -set-at STEP PORT VALUE  -unset-at STEP PORT
  -show NET  -show-ports  -max N  -all  -prove NET VALUE  -prove-x NET VALUE
  -prove-asserts  -set-assumes  -seq N  -set-init-zero  -set-init REG VALUE
  -enable_undef  -gold-x  -reset PORT ACTIVE  -tempinduct  -timeout SEC
  -partition  -top-gate NAME  -verify  -dump_cnf PATH  -dump_vcd PATH  -dump_json PATH\n  -verify-no-timeout  -falsify  -falsify-no-timeout  -ignore-div-by-zero  -ignore-unknown-cells\n  -tempinduct-baseonly  -tempinduct-inductonly  -tempinduct-skip N  -tempinduct-def\n  -initsteps N  -stepsize N  -maxsteps N  -prove-skip N  -set-def-formal  -max_undef\n  -set-def-at STEP NET  -set-any-undef-at STEP NET  -set-all-undef-at STEP NET\n  -show-inputs  -show-outputs  -show-regs  -show-public  -show-all  -select-solver logicsat");
        return Ok(true);
    }
    if args[0] == "eqy" && args.get(1).map(String::as_str) == Some("--init-config-file") {
        return script::template(&args[2..]);
    }
    if matches!(args[0].as_str(), "blif" | "equiv-blif" | "equiv-json") {
        return blif::run(&args);
    }
    if args.len() == 2
        && matches!(
            args[0].as_str(),
            "sat" | "drup" | "drat" | "lrat" | "derive"
        )
    {
        let text = {
            let _read = profile::start(profile::Stage::Read);
            fs::read_to_string(&args[1]).map_err(|e| e.to_string())?
        };
        let (n, db) = {
            let _parse = profile::start(profile::Stage::Parse);
            sat::parse(&text)?
        };
        if args[0] != "sat" {
            return verify(&args[0], n, db);
        }
        match sat::checked(n, &db, None)? {
            Verdict::Refuted(proof) => print!("c UNSATISFIABLE\n{}", sat::lines(&proof)),
            Verdict::Model(model) => {
                print!("s SATISFIABLE\nv ");
                for (i, v) in model.iter().enumerate().skip(1) {
                    print!("{}{i} ", if *v { "" } else { "-" });
                }
                println!("0");
            }
            Verdict::Open => {
                println!("UNKNOWN");
                return Ok(false);
            }
        }
        return Ok(true);
    }
    let plans = match (args[0].as_str(), args.len()) {
        ("eqy", _) => vec![script::job(&args[1..])?],
        ("-p", 2) => script::yosys(&args[1])?,
        ("-s", 2) => script::yosys(&fs::read_to_string(&args[1]).map_err(|e| e.to_string())?)?,
        _ => return evaluate(equiv::Plan::parse(&args)?),
    };
    for plan in plans {
        if !evaluate(plan)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn evaluate(mut p: equiv::Plan) -> Res<bool> {
    if !p.rules.delay.is_zero() {
        eprintln!(
            "> INFO: [eqy] native preparation delay {} s",
            p.rules.delay.as_secs()
        );
        std::thread::sleep(p.rules.delay);
    }
    let mut f = logic::Logic::new(p.undef);
    f.gold_x = p.gold_x;
    f.synth = p.synth;
    f.inspect = p.mode == "read" && p.ip_boundary.is_none();
    f.ignore_zero = p.ignore_zero;
    f.sat_arithmetic = p.mode == "sat";
    f.formal_defined = p.formal_defined;
    f.abstract_cells = p.abstract_cells;
    let phase = profile::group("load_sources");
    let mut left = rtl::load(&p.left, p.inline.as_deref())?;
    let mut right = rtl::load(&p.right, None)?;
    drop(phase);
    let phase = profile::group("source_rewrites");
    let sample_edges = p
        .clock_conversion
        .as_ref()
        .is_some_and(|ops| ops.is_empty());
    if let Some(ops) = p.clock_conversion.as_ref().filter(|_| !sample_edges) {
        clocking::apply(&mut left, ops, &f)?;
    }
    let mut resources = std::collections::BTreeMap::new();
    for op in &p.transforms {
        use script::Transform;
        match op {
            Transform::Share(name) => {
                let counts = elab::sharing::reduce(&mut left, name, &f)?;
                resources.insert(name.clone(), counts);
            }
            Transform::Count(name, kind, want) => {
                let actual = resources
                    .get(name)
                    .and_then(|v| v.get(kind))
                    .ok_or("select requires a prior share pass")?;
                if actual != want {
                    return Err(format!("{name} {kind}: expected {want}, found {actual}"));
                }
            }
            Transform::Copy(from, to) | Transform::Rename(from, to) => {
                if left.contains_key(to) {
                    return Err(format!("duplicate module {to}"));
                }
                let module = if matches!(op, Transform::Copy(..)) {
                    left.get(from).cloned()
                } else {
                    left.remove(from)
                }
                .ok_or_else(|| format!("unknown source module {from}"))?;
                left.insert(to.clone(), module);
            }
            Transform::Splice(id) => {
                let count = elab::splice(&mut left, id, &f)?;
                println!("c spliced {count} connections in {id}");
            }
        }
    }
    storage::mixed_writes(&mut left, &f, p.formal_memory[0])?;
    storage::mixed_writes(&mut right, &f, p.formal_memory[1])?;
    // Paired sequential proofs must see the same latch history as
    // direct stepped SAT, including an ordinary EQY prep without async2sync.
    let relation = p.eqy_depth.is_some() || p.induct;
    if sample_edges || p.sample_edges[0] || p.sample_properties || p.sync[0] {
        storage::lower(&mut left, &f, sample_edges || p.sample_edges[0])?;
    } else if (relation || p.mode == "sat" && p.steps.is_some()) && !p.internal_cells {
        // Direct stepped SAT uses the same transparent-word history as
        // the BLIF transition boundary, without clock conversion.
        storage::lower(&mut left, &f, true)?;
    }
    if p.sample_edges[1] || p.sync[1] {
        storage::lower(&mut right, &f, p.sample_edges[1])?;
    } else if relation && !p.gate_cells {
        storage::lower(&mut right, &f, true)?;
    }
    if p.internal_cells {
        if p.mode == "simplemap" {
            right = left.clone();
            let mapped = flipflop::lower(&mut right, &f, true)?;
            if mapped == 0 {
                return Err("no synchronous cells to map".into());
            }
            hierarchy::lower_dffs(&mut right, p.sample_properties)?;
            println!("c simplemap synchronous_bits={mapped}");
        }
        flipflop::lower(&mut left, &f, false)?;
        hierarchy::lower_dffs(&mut left, p.sample_properties)?;
    }
    if p.gate_cells {
        flipflop::lower(&mut right, &f, false)?;
        hierarchy::lower_dffs(&mut right, p.sync[1])?;
    }
    if let Some(pair) = &p.miter {
        pair.build(&mut left, &p.top, &f)?;
    }
    for (i, side) in [&left, &right].into_iter().enumerate() {
        if p.synth[i] {
            println!("c side={i} native synthesis: binary AND/inverter graph");
        }
        for kind in &p.preserve[i] {
            if !side.contains_key(kind) {
                return Err(format!("unknown preserved module {kind}"));
            }
            println!("c retaining named pin boundaries for {kind}");
        }
    }
    if let Some(ip) = &p.ip_boundary {
        if ip != "mig_axis" || p.mode != "read" || !p.right.is_empty() {
            return Err("IP contract is only available for read -ip-boundary mig_axis".into());
        }
        p.interface_pins = cells::mig_boundary(&mut left, &p.top, &f)?;
    }
    if let Some(files) = &p.pdk {
        skywater::load(&mut right, &p.other, files)?;
    }
    drop(phase);
    let phase = profile::group("tech_lower");
    if p.xilinx {
        netlist::lower(&mut right, &p.other, &f)?;
    }
    drop(phase);
    let phase = profile::group("link_designs");
    f.internal_cells = p.internal_cells;
    hierarchy::link(&mut left, &p.top, &f)?;
    if sample_edges || p.sample_edges[0] {
        clocking::sample_module(&mut left, &p.top, &f, p.formal_memory[0].is_some())?;
    }
    if !right.is_empty() {
        f.internal_cells = p.gate_cells || p.mode == "simplemap";
        hierarchy::link(&mut right, &p.other, &f)?;
        if p.sample_edges[1] {
            clocking::sample_module(&mut right, &p.other, &f, p.formal_memory[1].is_some())?;
        }
        if p.pdk.is_some() {
            skywater::events(right.get_mut(&p.other).ok_or("missing PDK netlist")?)?;
        }
    }
    drop(phase);
    let phase = profile::group("gold_design");
    if p.mode != "read" {
        for (lib, id) in [(&left, &p.top), (&right, &p.other)] {
            if let Some(key) = lib.get(id).and_then(|m| m.nba_feedback.as_ref()) {
                return Err(format!("possible non-settling combinational NBA on {key}"));
            }
        }
    }
    let mut a = elab::Design::build(&left, &p.top, &f, 0)?;
    if let Some(job) = &p.simulator {
        a.seed_undriven_outputs()?;
        return job.run(&f, &a, &p.top);
    }
    a.check_drivers(&f)?;
    if p.mode == "assertpmux" {
        let frame = a.frame(&f, &equiv::fresh(&f, &a.inputs), &equiv::fresh(&f, &a.regs))?;
        if frame.checks.is_empty() {
            return Err("missing multiplexer assertions".into());
        }
        println!("SETUP assertions={}", frame.checks.len());
        return Ok(true);
    }
    if !p.fminit.empty() {
        let count = p.fminit.validate(&f, &a)?;
        if p.mode == "prepare" {
            println!("SETUP assumptions={count}");
            return Ok(true);
        }
    }
    if a.outputs.is_empty() && !(p.mode == "sat" && p.assertions && p.right.is_empty()) {
        return Err("no output ports".into());
    }
    if p.sample_properties
        || (p.sync[0] && p.pdk.is_none() && !(p.eqy_depth.is_some() && a.separate_events))
    {
        a.sample_clocked_properties(&f)?;
    }
    if p.implicit_clock {
        if a.edge.is_none() || a.separate_events || a.asynchronous.is_some() {
            return Err("formalff requires one synchronous clock".into());
        }
        if p.formal_init {
            let mut count = 0;
            for (name, &width) in &a.regs {
                if !a.initial.contains_key(name) {
                    a.initial.insert(name.clone(), f.formal_word(width));
                    count += 1;
                }
            }
            if p.expected_init.is_some_and(|n| n != count) {
                return Err(format!("unexpected anyinit count {count}"));
            }
        }
    }
    drop(phase);
    let phase = profile::group("gate_design");
    f.gate.set(true);
    let mut b = if right.is_empty() {
        None
    } else {
        let gate = elab::Design::build(&right, &p.other, &f, 0)?;
        gate.check_drivers(&f)?;
        Some(gate)
    };
    if let Some(ref mut gate) = b {
        gate.is_gate = true;
        if p.sync[1] && p.pdk.is_none() && !(p.eqy_depth.is_some() && gate.separate_events) {
            gate.sample_clocked_properties(&f)?;
        }
    }
    for (i, d) in std::iter::once(&a).chain(b.iter()).enumerate() {
        if p.stats[i] {
            println!(
                "c stat side={i} inputs={} outputs={} registers={} state_bits={}",
                d.inputs.len(),
                d.outputs.len(),
                d.regs.len(),
                d.regs.values().sum::<usize>()
            );
        }
    }
    drop(phase);
    let phase = profile::group("rule_setup");
    f.gate.set(false);
    if !p.hide_outputs.is_empty() {
        for design in std::iter::once(&mut a).chain(b.iter_mut()) {
            for name in design.outputs.clone().keys() {
                for selector in &p.hide_outputs {
                    if rules::matches_pattern(selector, name)? {
                        design.outputs.remove(name);
                    }
                }
            }
            if design.outputs.is_empty() {
                return Err("no retained output".into());
            }
        }
    }
    if let Some(k) = p.eqy_depth {
        let peer = b.as_ref().ok_or("missing gate design")?;
        let mut rules = std::mem::take(&mut p.rules);
        rules.bind(&mut p, &a, peer)?;
        if !rules.setup {
            rules.check_memories(&f, &a, peer)?;
        }
        p.rules = rules;
        if p.rules.debug {
            eprintln!(
                "> INFO: [eqy] gold_ids={} gate_ids={} ports={} internal={} strategies={}",
                a.names().len(),
                peer.names().len(),
                p.rename.len(),
                p.rules.links.len(),
                p.rules.strategies.len()
            );
        }
        if a.edge.is_some() {
            let mut budgets = vec![];
            let mut active_depth = 0;
            for port in a.outputs.keys() {
                let plans = p.rules.eligible(&p.top, port)?;
                if !p.rules.setup && !plans.iter().any(|s| s.native() || s.dummy()) {
                    return Err(format!("no native strategy for {port}"));
                }
                for plan in plans.iter().filter(|s| s.native()) {
                    active_depth = active_depth.max(plan.depth()?);
                    budgets.push(plan.timeout());
                }
            }
            if budgets.iter().all(Option::is_some) {
                if let Some(limit) = budgets.into_iter().flatten().max() {
                    p.deadline = Some(std::time::Instant::now() + limit);
                }
            }
            p.induct = true;
            let depth = if active_depth == 0 { k } else { active_depth };
            p.eqy_depth = Some(depth);
            p.steps = Some(depth);
        } else if !p.recode.is_empty() {
            return Err("recode requires state".into());
        }
    }
    p.rules.prepare_directory()?;
    if let Some(dir) = &p.rules.directory {
        let matches = p
            .rename
            .iter()
            .chain(p.rules.links.iter())
            .map(|(g, t)| format!("{g} {t}\n"))
            .collect::<String>();
        fs::write(dir.join("matched.ids"), matches).map_err(|e| e.to_string())?;
    }
    if p.induct && p.rules.setup {
        for (name, width) in &a.outputs {
            p.rules.describe(&p.top, name, *width, None)?;
        }
    }
    let inactive = p.eqy_depth.is_some()
        && !p.rules.setup
        && p.induct
        && a.outputs.keys().any(|key| {
            p.rules
                .eligible(&p.top, key)
                .is_ok_and(|plans| plans.iter().all(|s| s.dummy()))
        });
    drop(phase);
    let start = std::time::Instant::now();
    let ok = if inactive {
        println!("UNKNOWN no proving strategy selected");
        false
    } else if p.pdk.is_some() {
        netlist::reset_equivalence(&p, &f, &a, b.as_ref().ok_or("missing cell netlist")?)?
    } else if let Some((top, job)) = &p.warmup {
        let gate = b.as_ref().ok_or("missing gate for writeback")?;
        netlist::compare(&p, &f, &a, gate, &left, &right, top, job)?
    } else {
        equiv::run(&p, &a, b.as_ref(), &f)?
    };
    if p.induct && !p.rules.setup {
        if let Some(k) = p.eqy_depth {
            println!("c sequential job backend=native-cdcl depth={k}");
            if let Some(deadline) = p.deadline {
                println!(
                    "c strategy time_us={} remaining_us={}",
                    start.elapsed().as_micros(),
                    deadline
                        .saturating_duration_since(std::time::Instant::now())
                        .as_micros()
                );
            }
        }
    }
    let expired = p.eqy_depth.is_some()
        && !p.rules.setup
        && p.deadline
            .is_some_and(|end| std::time::Instant::now() >= end);
    if let Some(dir) = &p.rules.directory {
        let status = if expired {
            "TIMEOUT"
        } else if p.rules.setup {
            "SETUP"
        } else if ok {
            "PASS"
        } else if p.negative_result.get() {
            "FAIL"
        } else {
            "UNKNOWN"
        };
        fs::write(dir.join("status"), format!("{status}\n")).map_err(|e| e.to_string())?;
    }
    if expired {
        println!("UNKNOWN strategy timeout");
        return Ok(false);
    }
    if !ok
        && p.deadline
            .is_some_and(|end| std::time::Instant::now() >= end)
    {
        return Ok(p.tolerate_timeout || !(p.verify || p.falsify));
    }
    Ok(if p.falsify {
        p.negative_result.get()
    } else {
        ok || !p.verify
    })
}

fn main() -> ExitCode {
    let begin = std::time::Instant::now();
    let startup = profile::start(profile::Stage::Startup);
    let args: Vec<_> = env::args().skip(1).collect();
    drop(startup);
    let eqy = args.first().is_some_and(|a| a == "eqy");
    let result = {
        let _span = profile::start(profile::Stage::Dispatch);
        execute(args)
    };
    profile::report(begin);
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(if eqy { 2 } else { 1 }),
        Err(e) => {
            eprintln!("> ERR: [logicsat] {e}");
            ExitCode::from(if eqy { 1 } else { 2 })
        }
    }
}
