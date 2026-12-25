//! Read declarative front-end commands. Never execute job text in a shell.
use crate::equiv::Plan;
use crate::rtl::Res;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone)]
pub enum Transform {
    Copy(String, String),
    Rename(String, String),
    Splice(String),
    Share(String),
    Count(String, String, usize),
}

#[derive(Default, Clone)]
struct Side {
    sources: Vec<String>,
    top: String,
    roots: Vec<PathBuf>,
    synth: bool,
    preserve: Vec<String>,
    sample_properties: bool,
    inline: Option<String>,
    il: Option<std::sync::Arc<str>>,
    edges_first: bool,
    internal_cells: bool,
    sampled_edges: bool,
    formal_memory: bool,
    mapped_memory: Option<bool>,
    implicit_clock: bool,
    formal_init: bool,
    expected_init: Option<usize>,
    fminit: crate::formal::Initial,
    stats: bool,
}

fn tokenize(line: &str) -> Res<Vec<String>> {
    let mut fields = vec![];
    let mut quoted = false;
    let mut word = String::new();
    for c in line.chars() {
        match c {
            '"' => quoted = !quoted,
            '#' if !quoted => break,
            _ if !quoted && c.is_whitespace() => {
                if !word.is_empty() {
                    fields.push(std::mem::take(&mut word));
                }
            }
            _ => word.push(c),
        }
    }
    if quoted {
        return Err("unterminated quoted field".into());
    }
    if !word.is_empty() {
        fields.push(word);
    }
    Ok(fields)
}

fn source(side: &mut Side, tokens: &[String], root: &Path) -> Res<()> {
    let cmd = &tokens[0][..];
    let mut words = tokens[1..].iter().map(String::as_str);
    match cmd {
        "read_rtlil" if tokens.len() == 2 => {
            let file = root.join(&tokens[1]);
            side.sources.push(format!("+rtlil:{}", file.display()));
            side.internal_cells = true;
        }
        "clk2fflogic" if tokens.len() == 1 && !side.sample_properties => side.sampled_edges = true,
        "read_verilog" | "read" => {
            while let Some(x) = words.next() {
                match x {
                    "-icells" => side.internal_cells = true,
                    "-formal" => side.sources.push("-DFORMAL=1".into()),
                    "-sv" | "-verilog" | "-vlog95" | "-vlog2k" => {}
                    "-D" => side
                        .sources
                        .push(format!("-D{}", words.next().ok_or("missing define")?)),
                    _ if x.starts_with("-D") => side.sources.push(x.to_owned()),
                    _ if x.starts_with("-I") => {
                        let dir = if x.len() == 2 {
                            words.next().ok_or("missing include path")?
                        } else {
                            &x[2..]
                        };
                        side.roots.push(root.join(dir));
                    }
                    _ if x.starts_with('-') => return Err(format!("unhandled read option {x}")),
                    _ => side
                        .sources
                        .push(root.join(x).to_string_lossy().into_owned()),
                }
            }
        }
        "setattr"
            if tokens.len() == 5
                && tokens[1] == "-set"
                && tokens[2] == "keep_hierarchy"
                && tokens[3] == "1" =>
        {
            side.preserve.push(
                tokens[4]
                    .strip_prefix("*/t:")
                    .ok_or("expected module type selector")?
                    .into(),
            );
        }
        "chformal" if tokens.len() == 2 && tokens[1] == "-lower" => {}
        "memory_map" if tokens.len() == 1 => side.mapped_memory = Some(true),
        "memory_map" if tokens.len() == 2 && tokens[1] == "-formal" => {
            side.mapped_memory = Some(true);
            if !side.formal_memory {
                side.edges_first = side.sampled_edges;
            }
            side.formal_memory = true;
        }
        "stat" if tokens.len() == 1 => side.stats = true,
        "async2sync" if tokens.len() == 1 => side.sample_properties = true,
        "memory"
            if tokens[1..]
                .iter()
                .all(|x| matches!(x.as_str(), "-nomap" | "-nordff")) =>
        {
            if !tokens.iter().any(|x| x == "-nomap") {
                side.mapped_memory = Some(true);
            } else if side.mapped_memory.is_none() {
                side.mapped_memory = Some(false);
            }
        }
        "prep" | "hierarchy" | "synth" => {
            side.synth |= cmd == "synth";
            if cmd == "synth" {
                side.mapped_memory = Some(true);
            }
            while let Some(x) = words.next() {
                match x {
                    "-top" => side.top = words.next().ok_or("missing top")?.into(),
                    "-flatten" | "-check" => {}
                    _ => return Err(format!("unhandled {cmd} option {x}")),
                }
            }
        }
        "proc" | "flatten" | "opt_clean" if tokens.len() == 1 => {}
        _ => return Err(format!("unsupported HDL command {cmd}")),
    }
    Ok(())
}

// RTLIL memory lowering needs the actual command order on each side.
fn prepare_il(side: &mut Side) -> Res<()> {
    if let Some(il) = &side.il {
        side.inline = Some(crate::rtlil::mapped(
            il,
            side.formal_memory.then_some(side.edges_first),
            false,
        )?);
    }
    if side.formal_memory {
        for path in &mut side.sources {
            if let Some(file) = path.strip_prefix("+rtlil:") {
                let mode = if side.edges_first {
                    "+sampledil:"
                } else {
                    "+mappedil:"
                };
                *path = format!("{mode}{file}");
            }
        }
    }
    Ok(())
}

fn resolve(side: &mut Side) -> Res<()> {
    prepare_il(side)?;
    if side.sources.is_empty() && side.inline.is_none() {
        return Err("specify RTL files".into());
    }
    let mut headers = BTreeMap::new();
    for root in &side.roots {
        for f in fs::read_dir(root).map_err(|e| e.to_string())? {
            let path = f.map_err(|e| e.to_string())?.path();
            if matches!(
                path.extension().and_then(|x| x.to_str()),
                Some("vh" | "svh")
            ) {
                let name = path.file_name().unwrap().to_string_lossy().into_owned();
                headers.entry(name).or_insert(path);
            }
        }
    }
    for (key, file) in headers {
        side.sources.push(format!("-I={key}={}", file.display()));
    }
    if side.top.is_empty() {
        let modules = crate::rtl::load(&side.sources, side.inline.as_deref())?;
        if modules.len() != 1 {
            return Err("select a top module".into());
        }
        side.top = modules.into_keys().next().unwrap();
    }
    Ok(())
}

fn pair(mut a: Side, mut b: Side, extras: Vec<String>) -> Res<Plan> {
    if a.inline.is_some()
        || b.inline.is_some()
        || a.implicit_clock
        || b.implicit_clock
        || !a.fminit.empty()
        || !b.fminit.empty()
    {
        return Err("use a single library for inline RTL or formalff".into());
    }
    resolve(&mut a)?;
    resolve(&mut b)?;
    let mut tokens = vec!["equiv".into(), a.top];
    tokens.extend(a.sources);
    tokens.push("--".into());
    tokens.extend(b.sources);
    tokens.extend(["-top-gate".to_owned(), b.top]);
    tokens.extend(extras);
    let mut job = Plan::parse(&tokens)?;
    job.synth = [a.synth, b.synth];
    job.stats = [a.stats, b.stats];
    job.internal_cells = a.internal_cells;
    job.gate_cells = b.internal_cells;
    job.sync = [a.sample_properties, b.sample_properties];
    job.sample_edges = [a.sampled_edges, b.sampled_edges];
    job.formal_memory = [
        a.formal_memory.then_some(a.edges_first),
        b.formal_memory.then_some(b.edges_first),
    ];
    job.preserve = [a.preserve, b.preserve];
    Ok(job)
}

pub fn eqy(file: &str) -> Res<Plan> {
    let path = Path::new(file);
    let root = path.parent().unwrap_or(Path::new("."));
    let text = if file == "-" {
        std::io::read_to_string(std::io::stdin().lock()).map_err(|e| e.to_string())?
    } else {
        fs::read_to_string(path).map_err(|e| e.to_string())?
    };
    let mut section = String::new();
    let mut scope = String::new();
    let (mut gold, mut gate) = (Side::default(), Side::default());
    let mut rules = crate::rules::Rules {
        insbuf: true,
        ..Default::default()
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut wildcard = true;
    let mut recode = BTreeMap::new();
    let mut have_sides = [false; 2];
    let mut blocked_command = None;
    let mut pdk = None;
    let mut warmup = None;
    let mut xilinx = false;
    let mut hide_outputs = vec![];
    let mut zero = [false; 2];
    for line in text.lines() {
        let line = line.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if let Some(header) = line.strip_prefix('[').and_then(|h| h.strip_suffix(']')) {
            let parts = tokenize(header)?;
            section = parts.first().ok_or("empty section")?.clone();
            match section.as_str() {
                "gold" => have_sides[0] = true,
                "gate" => have_sides[1] = true,
                "script" => have_sides = [true; 2],
                _ => {}
            }
            scope = parts[1..].join(" ");
            let required = match section.as_str() {
                "strategy" | "collect" | "match" | "partition" => 2,
                "recode" => 3,
                _ => 1,
            };
            if parts.len() != required {
                return Err(format!("bad EQY section {header}"));
            }
            if section == "strategy" {
                if !seen.insert(scope.clone()) {
                    return Err("duplicate strategy name".into());
                }
                rules
                    .strategies
                    .push(crate::rules::Strategy::new(scope.clone()));
            }
            if !matches!(
                &*section,
                "gold"
                    | "gate"
                    | "script"
                    | "match"
                    | "partition"
                    | "collect"
                    | "recode"
                    | "strategy"
                    | "options"
            ) {
                return Err(format!("unsupported EQY section {section}"));
            }
            continue;
        }
        let fields = tokenize(line)?;
        let w: Vec<_> = fields.iter().map(String::as_str).collect();
        // Recognize a functional library import, never run job-provided code.
        if let ("gate", ["exec", "--", "python3", "formal_pdk_proc.py", udp, cells, "-o", out]) =
            (section.as_str(), w.as_slice())
        {
            if pdk
                .replace(([root.join(udp), root.join(cells)], root.join(out)))
                .is_some()
            {
                return Err("duplicate functional library".into());
            }
            continue;
        }
        // A literal delay needs only a Rust timer. Never pass job text
        // to a shell, including extra arguments or substitutions.
        if let ("gold" | "gate" | "script", ["exec", "--", "sleep", seconds]) =
            (section.as_str(), w.as_slice())
        {
            if !seconds.bytes().all(|c| c.is_ascii_digit()) {
                return Err("invalid integer delay".into());
            }
            let seconds = seconds
                .parse::<u32>()
                .map_err(|_| "invalid integer delay")?;
            rules.delay = rules
                .delay
                .checked_add(std::time::Duration::from_secs(seconds.into()))
                .ok_or("delay overflow")?;
            continue;
        }
        // Diagnose invalid configuration before rejecting external job steps.
        // These strings are never executed, including on the error path.
        if matches!(section.as_str(), "gold" | "gate" | "script") && w.first() == Some(&"exec") {
            blocked_command = Some("external command disabled in native EQY");
            continue;
        }
        if matches!(section.as_str(), "match" | "partition" | "collect")
            && !crate::rules::matches_pattern(&scope, &gold.top)?
        {
            return Err(format!(
                "scope {scope} does not match elaborated top {}",
                gold.top
            ));
        }
        match (&*section, w.as_slice()) {
            ("gate", ["read_verilog", "-nowb", "-noblackbox", "+/xilinx/cells_sim.v"]) => {
                xilinx = true
            }
            ("gate", ["logger", "-nowarn", _]) => {}
            ("script", ["sim", "-w", ..])
                if !gold.top.is_empty() && gold.top == gate.top && warmup.is_none() =>
            {
                warmup = Some((
                    gold.top.clone(),
                    crate::sim::Job::parse(&fields[2..], false)?,
                ));
            }
            ("script", ["cd", id]) if *id == gold.top || *id == ".." => {}
            ("script", ["delete", "-output", ..]) if fields.len() > 2 => {
                hide_outputs.extend_from_slice(&fields[2..])
            }
            ("script", ["setundef", "-zero", "-undriven", "-init"]) => zero = [true, true],
            ("gold" | "gate", ["setundef", "-zero", "-undriven", "-init"]) => {
                zero[usize::from(section == "gate")] = true
            }
            // These passes name, preserve, or divide signals. The native
            // backend matches the intact bit graph before proving all outputs.
            (
                "gold" | "gate" | "script",
                ["rename", "-hide", _, ..]
                | ["splitnets", _]
                | ["splitcells"]
                | ["clean"]
                | ["setattr", "-set", "keep", "1", _]
                | ["setattr", "-mod", "-set", "unique", "1", _],
            ) => {}
            ("gate", ["flatten", pats @ ..]) if pats.iter().all(|s| s.starts_with("t:")) => {}
            ("gate", ["uniquify", pats @ ..]) if pats.iter().all(|s| s.starts_with("t:")) => {}
            ("gold" | "gate", ["opt", opts @ ..])
                if opts
                    .iter()
                    .all(|s| matches!(*s, "-fast" | "-keepdc" | "-fine" | "-noff")) => {}
            ("gold", _) => source(&mut gold, &fields, root)?,
            ("gate", _) => source(&mut gate, &fields, root)?,
            ("script", _) => {
                source(&mut gold, &fields, root)?;
                source(&mut gate, &fields, root)?;
            }
            ("options", [key, state]) if matches!(*state, "on" | "off") => match *key {
                "insbuf" => rules.insbuf = *state == "on",
                "splitnets" => rules.splitnets = *state == "on",
                _ => return Err(format!("unknown option {key}")),
            },
            ("match", ["nodefault"]) => rules.nodefault = true,
            (
                "match",
                ["gold-match" | "gate-match" | "final-gold-match" | "final-gate-match", _, ..],
            ) if w.len() <= 3 => rules.matchers.push(fields),
            ("match", ["gold-nomatch" | "gate-nomatch", _]) => rules.matchers.push(fields),
            (
                "collect",
                ["solo" | "nosolo" | "bind" | "nobind" | "join" | "nojoin" | "solo-group"
                | "solo-join" | "nogroup", _],
            )
            | ("collect", ["group", _, ..])
                if w.len() <= 3 =>
            {
                rules.groups.push(fields)
            }
            ("partition", ["name" | "path", _, _]) | ("partition", ["merge" | "amend", _, ..])
                if w.len() <= 3 =>
            {
                rules.groups.push(fields)
            }
            (
                "partition",
                ["final" | "sticky" | "nosticky" | "nomerge" | "noname" | "noamend" | "ramend", _],
            ) => rules.groups.push(fields),
            ("recode", [from, to]) => {
                let (top, name) = scope
                    .split_once(' ')
                    .ok_or("recode needs module and register")?;
                if top != gold.top {
                    return Err("recode scope".into());
                }
                let table = recode.entry(name.to_owned()).or_insert_with(BTreeMap::new);
                if table.insert(from.to_string(), to.to_string()).is_some() {
                    return Err("duplicate state".into());
                }
            }
            ("strategy", _) => {
                if let ["xprop", x] = w.as_slice() {
                    wildcard = *x == "on";
                }
                rules
                    .strategies
                    .last_mut()
                    .ok_or("missing strategy")?
                    .option(&w)?;
            }
            _ => return Err(format!("unsupported [{section}] rule {line}")),
        }
    }
    if !have_sides[0] || !have_sides[1] {
        return Err(format!(
            "section [{}] missing",
            if have_sides[0] { "gate" } else { "gold" }
        ));
    }
    let mut depth = 0;
    for s in &rules.strategies {
        let limit = s.depth()?;
        if s.native() {
            depth = depth.max(limit);
        }
    }
    if let Some(error) = blocked_command {
        return Err(error.into());
    }
    if depth == 0 && !rules.strategies.is_empty() && rules.strategies.iter().all(|s| s.dummy()) {
        depth = 1;
    }
    if depth == 0 {
        return Err("no native strategy available for this job".into());
    }
    let library = if let Some((files, generated)) = pdk {
        let index = gate
            .sources
            .iter()
            .position(|s| std::path::Path::new(s) == generated)
            .ok_or("generated library was not read")?;
        gate.sources.remove(index);
        Some(files)
    } else {
        None
    };
    rules.memory_mode = [gold.mapped_memory, gate.mapped_memory];
    let mut p = pair(gold, gate, vec![])?;
    p.pdk = library;
    if zero[0] != zero[1] {
        return Err("setundef requires a paired zero policy".into());
    }
    if warmup.is_some() && zero != [true, true] {
        return Err("writeback requires explicit zero initialization".into());
    }
    if zero[0] {
        p.zero = warmup.is_none();
        wildcard = false;
    }
    p.warmup = warmup;
    p.hide_outputs = hide_outputs;
    p.xilinx = xilinx;
    p.eqy_depth = Some(depth);
    p.partition = true;
    p.rules = rules;
    p.recode = recode;
    p.verify = true;
    p.gold_x = wildcard;
    p.undef = wildcard;
    Ok(p)
}

fn index_objects(side: &Side) -> Res<crate::rtlil::selection::Graph> {
    if let Some(source) = &side.il {
        return crate::rtlil::selection::Graph::read(source);
    }
    let mut current = side.clone();
    resolve(&mut current)?;
    let lib = crate::rtl::load(&current.sources, current.inline.as_deref())?;
    crate::rtlil::selection::Graph::declarations(&lib, &current.top)
}

pub fn yosys(text: &str) -> Res<Vec<Plan>> {
    let mut current = Side::default();
    let mut named = BTreeMap::new();
    let mut selectors: Option<crate::rtlil::selection::Graph> = None;
    let mut rng = 314_159_265u32;
    let mut stages: Vec<Vec<String>> = vec![];
    let mut compare = None;
    let mut expose = None;
    let mut miter = None;
    let mut evert = false;
    let mut boundaries = BTreeMap::<String, [String; 2]>::new();
    let mut transforms = vec![];
    let mut selected = None;
    let mut jobs = Vec::new();
    let mut clock_ops = Vec::new();
    let mut converted = false;
    let mut pending_il: Option<String> = None;
    let mut parallel_mux = false;
    let mut lines = text.lines();
    let mut commands = vec![];
    while let Some(line) = lines.next() {
        let code = line.split('#').next().unwrap_or("").trim();
        if let Some((start, end)) = code.split_once("<<") {
            let fields = tokenize(start)?;
            if !matches!(
                fields.first().map(String::as_str),
                Some("read_verilog" | "read_rtlil")
            ) || end.trim().is_empty()
            {
                return Err("invalid inline RTL command".into());
            }
            let mut source = String::new();
            loop {
                let part = lines.next().ok_or("missing inline RTL terminator")?;
                if part.trim() == end.trim() {
                    break;
                }
                source.push_str(part);
                source.push('\n');
            }
            commands.push((fields, Some(source)));
        } else {
            for cmd in code.split(';') {
                commands.push((tokenize(cmd)?, None));
            }
        }
    }
    let mut queried = false;
    let mut expected_error = false;
    let mut pending_count = false;
    for (mut words, inline) in commands {
        if words.is_empty() {
            continue;
        }
        if words[0] != "assertpmux" {
            if let Some(source) = pending_il.take() {
                current.il = Some(source.into());
                current.internal_cells = true;
            }
        }
        if expected_error && words[0] != "sim" {
            return Err("expected a simulation command".into());
        }
        if pending_count && words[0] != "sat" {
            return Err("cell count assertion must precede a SAT query".into());
        }
        if words == ["design", "-reset"] {
            current = Side::default();
            parallel_mux = false;
            clock_ops.clear();
            converted = false;
            named.clear();
            selectors = None;
            stages.clear();
            compare = None;
            miter = None;
            expose = None;
            evert = false;
            boundaries.clear();
            transforms.clear();
            selected = None;
            queried = false;
            continue;
        }
        if queried && words[0] == "miter" && miter.is_some() && !transforms.is_empty() {
            miter = None;
            queried = false;
        }
        if queried
            && !matches!(
                words[0].as_str(),
                "sat" | "formalff" | "select" | "sim" | "logger"
            )
        {
            return Err("reset design before changing SAT sources".into());
        }
        // Defer object reconstruction until a selection is actually read.
        // SAT elaboration remains independent of inspection-only commands.
        let verb = words[0].as_str();
        let inspect = verb == "select"
            && !current.formal_init
            && clock_ops.is_empty()
            && (current.il.is_some()
                || words.get(1).is_some_and(|v| {
                    matches!(
                        v.as_str(),
                        "-list"
                            | "-count"
                            | "-set"
                            | "-module"
                            | "-assert-any"
                            | "-assert-none"
                            | "-assert-min"
                            | "-assert-max"
                            | "-assert-mod-count"
                            | "-unset"
                            | "-add"
                            | "-del"
                            | "-clear"
                    )
                })
                || words
                    .iter()
                    .any(|s| s.starts_with('@') || s.starts_with("%R"))
                || (words.len() >= 4
                    && words[1] == "-assert-count"
                    && (!words[3..].iter().any(|s| s.contains("t:"))
                        || transforms.is_empty() && words[3].contains("/t:"))));
        if matches!(
            verb,
            "proc"
                | "hierarchy"
                | "prep"
                | "synth"
                | "memory_collect"
                | "memory"
                | "memory_map"
                | "opt"
                | "opt_clean"
                | "clean"
                | "simplemap"
                | "flatten"
        ) {
            stages.push(words.clone());
        }
        if inspect || verb == "sat" && selectors.is_some() {
            if selectors.is_none() {
                selectors = Some(index_objects(&current)?);
            }
            let graph = selectors.as_mut().unwrap();
            if !stages.is_empty() {
                let mut input = current.clone();
                resolve(&mut input)?;
                let lib = if stages.iter().any(|c| {
                    matches!(
                        c[0].as_str(),
                        "proc" | "prep" | "synth" | "memory" | "memory_map"
                    )
                }) {
                    crate::rtl::load(&input.sources, input.inline.as_deref())?
                } else {
                    Default::default()
                };
                graph.rebuild(&stages, &input.top, &lib, input.internal_cells)?;
                stages.clear();
            }
            if inspect {
                graph.run(&words[1..], &mut rng)?;
                continue;
            }
        }
        match words[0].as_str() {
            "simplemap" if current.il.is_some() && clock_ops.is_empty() && words.len() == 1 => {}
            "opt_clean" | "clean" if words[1..].iter().all(|s| s == "-purge") => {}
            "memory_collect" if words.len() == 1 => {}
            "logger" if words == ["logger", "-expect", "error", "Signal difference", "1"] => {
                expected_error = true
            }
            "sim" => {
                let mut side = current.clone();
                resolve(&mut side)?;
                let sim = crate::sim::Job::parse(&words[1..], expected_error)?;
                expected_error = false;
                queried = true;
                jobs.push(Plan {
                    mode: "sim".into(),
                    top: side.top,
                    left: side.sources,
                    inline: side.inline,
                    simulator: Some(sim),
                    undef: true,
                    internal_cells: side.internal_cells,
                    ..Plan::default()
                });
            }
            "select"
                if !converted
                    && words.len() == 4
                    && words[1] == "-assert-count"
                    && ["t:$dff", "t:$adff", "t:$dffsr", "t:$_DFF_", "t:$_DFFSR_"]
                        .iter()
                        .any(|k| words[3].starts_with(k)) =>
            {
                clock_ops.push(crate::clocking::Step::Count(
                    words[3][2..].into(),
                    words[2].parse().map_err(|_| "invalid cell count")?,
                ));
            }
            "design"
                if !converted
                    && words.len() == 3
                    && matches!(words[1].as_str(), "-save" | "-stash") =>
            {
                clock_ops.push(crate::clocking::Step::Save(
                    words[2].clone(),
                    words[1] == "-stash",
                ));
            }
            "design"
                if !converted && words.len() == 5 && words[1] == "-import" && words[3] == "-as" =>
            {
                clock_ops.push(crate::clocking::Step::Import(
                    words[2].clone(),
                    words[4].clone(),
                ));
            }
            "simplemap" if !converted && words.len() == 1 => {
                clock_ops.push(crate::clocking::Step::Map)
            }
            "clk2fflogic" if !converted && words.len() == 1 => {
                converted = true;
                current.sampled_edges = true;
            }
            "read_rtlil"
                if current.sources.is_empty()
                    && current.inline.is_none()
                    && current.il.is_none() =>
            {
                pending_il = Some(match (inline, words.len()) {
                    (Some(body), 1) => body,
                    (None, 2) => fs::read_to_string(&words[1]).map_err(|e| e.to_string())?,
                    _ => return Err("expected one RTLIL input".into()),
                });
            }
            "assertpmux"
                if words[1..]
                    .iter()
                    .all(|s| matches!(s.as_str(), "-noinit" | "-always")) =>
            {
                let body = pending_il.take().ok_or("missing RTLIL input")?;
                current.inline = Some(crate::rtlil::translate(
                    &body,
                    words.iter().any(|t| t == "-noinit"),
                    words.iter().any(|t| t == "-always"),
                )?);
                parallel_mux = true;
            }
            "equiv_opt"
                if words == ["equiv_opt", "-assert", "simplemap"] && current.internal_cells =>
            {
                resolve(&mut current)?;
                jobs.push(Plan {
                    mode: "simplemap".into(),
                    top: current.top.clone(),
                    other: current.top.clone(),
                    left: current.sources.clone(),
                    inline: current.inline.clone(),
                    internal_cells: true,
                    evert: true,
                    verify: true,
                    ..Plan::default()
                });
                queried = true;
            }
            "fminit" => current.fminit.parse(&words[1..])?,
            "select"
                if !queried
                    && words.len() >= 4
                    && words[1] == "-assert-count"
                    && words[3] == "t:$eq" =>
            {
                current.fminit.assert_cells(&words[2], &words[4..])?;
            }
            "share"
                if words.len() > 1
                    && !queried
                    && words[1..].iter().all(|s| !s.starts_with('-')) =>
            {
                transforms.extend(words[1..].iter().cloned().map(Transform::Share));
            }
            "select"
                if !queried
                    && words.len() == 4
                    && words[1] == "-assert-count"
                    && words[3].contains("/t:")
                    && !current.formal_init =>
            {
                let (module, kind) = words[3].split_once("/t:").unwrap();
                if !matches!(kind, "$mul" | "$div") {
                    return Err("unsupported resource selector".into());
                }
                transforms.push(Transform::Count(
                    module.into(),
                    kind.into(),
                    words[2].parse().map_err(|_| "bad count")?,
                ));
            }
            "copy" if words.len() == 3 && named.is_empty() => {
                transforms.push(Transform::Copy(words[1].clone(), words[2].clone()));
            }
            "cd" if words.len() == 2 && !transforms.is_empty() => {
                selected = if words[1] == ".." {
                    None
                } else {
                    Some(words[1].clone())
                };
            }
            "splice" if words.len() == 1 && !transforms.is_empty() => {
                transforms.push(Transform::Splice(
                    selected.clone().ok_or("select a module for splice")?,
                ));
            }
            "rename" if words.len() == 3 && !transforms.is_empty() => {
                transforms.push(Transform::Rename(words[1].clone(), words[2].clone()));
            }
            "flatten" if words.len() == 2 && miter.is_some() && words[1] == current.top => {}
            "flatten" | "opt" if words.len() == 2 && boundaries.contains_key(&words[1]) => {}
            "expose"
                if words.len() == 5
                    && words[1] == "-shared"
                    && words[2] == "-evert-dff"
                    && expose.is_none() =>
            {
                expose = Some([words[3].clone(), words[4].clone()]);
                evert = true;
            }
            "read_verilog" => {
                if current.inline.is_some() || current.il.is_some() {
                    return Err("inline HDL must be the last source".into());
                }
                if let Some(i) = words.iter().position(|w| w == "-icells") {
                    words.remove(i);
                    current.internal_cells = true;
                }
                current.inline = inline;
                source(&mut current, &words, Path::new("."))?;
            }
            "formalff" if words.len() == 2 && words[1] == "-clk2ff" => {
                current.implicit_clock = true
            }
            "formalff"
                if words.len() == 2 && words[1] == "-ff2anyinit" && current.implicit_clock =>
            {
                current.formal_init = true
            }
            "select"
                if words.len() == 4
                    && words[1] == "-assert-count"
                    && current.formal_init
                    && words[3] == format!("{}/t:$anyinit", current.top) =>
            {
                current.expected_init = Some(words[2].parse().map_err(|_| "invalid cell count")?);
                pending_count = true;
            }
            "opt" if words.len() == 1 => {
                // Constant folding and cone pruning run during graph construction.
            }
            "async2sync" if words.len() == 1 => current.sample_properties = true,
            "expose"
                if words.len() == 4
                    && words[1] == "-shared"
                    && !words[2..].iter().any(|arg| arg.starts_with('-'))
                    && expose.is_none() =>
            {
                expose = Some([words[2].clone(), words[3].clone()]);
            }
            "cd" if words.len() == 2 && miter.is_some() && words[1] == current.top => {}
            "rename" if words.len() == 3 => {
                current.top = words[1].clone();
                named.insert(words[2].clone(), std::mem::take(&mut current));
            }
            "miter" => {
                let mut rest = words[1..].iter();
                let mut names = vec![];
                let mut equiv = false;
                let mut x = false;
                let mut make_assert = false;
                let mut make_outputs = false;
                let mut compare_ports = false;
                for v in rest.by_ref() {
                    match v.as_str() {
                        "-equiv" => equiv = true,
                        "-ignore_gold_x" => x = true,
                        "-flatten" => {}
                        "-make_outputs" => make_outputs = true,
                        "-make_outcmp" => compare_ports = true,
                        "-make_assert" => make_assert = true,
                        v if v.starts_with('-') => {
                            return Err(format!("unsupported miter option {v}"))
                        }
                        _ => names.push(v.clone()),
                    }
                }
                if !equiv || names.len() != 3 {
                    return Err("expected miter -equiv GOLD GATE TOP".into());
                }
                if evert {
                    let modules = expose.take().ok_or("missing exposed pair")?;
                    if modules[..] != names[..2]
                        || make_assert
                        || make_outputs
                        || compare_ports
                        || x
                        || !named.is_empty()
                        || boundaries.insert(names[2].clone(), modules).is_some()
                    {
                        return Err("invalid shared DFF miter".into());
                    }
                    current.top = names[2].clone();
                    evert = false;
                    continue;
                }
                if named.is_empty() {
                    if x || miter.is_some() {
                        return Err("unsupported miter configuration".into());
                    }
                    let modules = [names[0].clone(), names[1].clone()];
                    if expose.as_ref().is_some_and(|pair| pair != &modules) {
                        return Err("expose and miter module selection differ".into());
                    }
                    miter = Some(crate::hierarchy::Miter {
                        modules,
                        expose: expose.take().is_some(),
                        make_assert,
                        make_outputs,
                        compare_ports,
                    });
                    current.top = names[2].clone();
                } else {
                    if make_assert
                        || compare_ports
                        || expose.is_some()
                        || named.values().any(|s| s.sample_properties)
                    {
                        return Err("unsupported renamed miter configuration".into());
                    }
                    let left = named.remove(&names[0]).ok_or("missing gold rename")?;
                    let right = named.remove(&names[1]).ok_or("missing gate rename")?;
                    compare = Some((left, right, x));
                }
            }
            "sat" => {
                if !clock_ops.is_empty() && !converted {
                    return Err("clock snapshots require clk2fflogic".into());
                }
                queried = true;
                pending_count = false;
                if expose.is_some() {
                    return Err("expose requires a matching miter".into());
                }
                if selectors
                    .as_ref()
                    .is_some_and(|s| !s.includes_top(&current.top))
                {
                    return Err("SAT requires the full top selection".into());
                }
                let mut flags = words[1..].to_vec();
                for arg in &mut flags {
                    if let Some(name) = arg.strip_prefix('@') {
                        *arg = selectors
                            .as_ref()
                            .ok_or("missing selection")?
                            .wires(name, &current.top)?;
                    }
                }
                if !boundaries.is_empty() {
                    let key = if flags
                        .last()
                        .is_some_and(|last| boundaries.contains_key(last))
                    {
                        flags.pop().unwrap()
                    } else {
                        current.top.clone()
                    };
                    let [lt, rt] = boundaries.get(&key).ok_or("select an exposed DFF miter")?;
                    let at = flags
                        .windows(3)
                        .position(|w| w == ["-prove", "trigger", "0"])
                        .ok_or("expected -prove trigger 0")?;
                    flags.drain(at..at + 3);
                    if flags
                        .iter()
                        .any(|v| !matches!(v.as_str(), "-verify" | "-falsify"))
                    {
                        return Err("unsupported exposed state constraint".into());
                    }
                    let mut gold = current.clone();
                    let mut gate = current.clone();
                    gold.top = lt.clone();
                    gate.top = rt.clone();
                    let mut plan = pair(gold, gate, flags)?;
                    plan.evert = true;
                    jobs.push(plan);
                    continue;
                }
                if let Some((a, b, ignore)) = compare.take() {
                    let k = flags
                        .windows(3)
                        .position(|w| w == ["-prove", "trigger", "0"])
                        .ok_or("expected -prove trigger 0")?;
                    flags.drain(k..k + 3);
                    if ignore {
                        flags.push("-gold-x".into());
                    }
                    jobs.push(pair(a, b, flags)?);
                } else {
                    let mut side = current.clone();
                    prepare_il(&mut side)?;
                    // Parse flags first. The only positional argument after
                    // "sat" can be one module selection, never an extra file.
                    let mut args = vec!["sat".to_string(), side.top.clone()];
                    args.extend(side.sources.clone());
                    args.extend(flags);
                    let mut plan = Plan::parse_with_source(&args, side.inline.clone())?;
                    if plan.left.len() == side.sources.len() + 1 {
                        side.top = plan.left.pop().unwrap();
                    }
                    if plan.left != side.sources || !plan.right.is_empty() {
                        return Err("select exactly one SAT module".into());
                    }
                    resolve(&mut side)?;
                    if miter.is_some() && side.top != current.top {
                        return Err("select the constructed miter".into());
                    }
                    plan.miter = miter.clone();
                    if converted {
                        plan.clock_conversion = Some(clock_ops.clone());
                    }
                    plan.transforms = transforms.clone();
                    plan.left = side.sources;
                    plan.top = side.top;
                    plan.other = plan.top.clone();
                    plan.synth[0] = side.synth;
                    plan.preserve[0] = side.preserve;
                    plan.sample_properties = side.sample_properties;
                    plan.stats[0] = side.stats;
                    plan.internal_cells = side.internal_cells;
                    plan.formal_memory[0] = side.formal_memory.then_some(side.edges_first);
                    plan.implicit_clock = side.implicit_clock;
                    plan.formal_init = side.formal_init;
                    plan.expected_init = side.expected_init;
                    plan.fminit = side.fminit;
                    if !plan.zero && !plan.init_unknown && plan.reset.is_none() {
                        plan.init_free = true;
                    }
                    jobs.push(plan);
                }
            }
            _ => source(&mut current, &words, Path::new("."))?,
        }
    }
    if !queried && parallel_mux {
        resolve(&mut current)?;
        jobs.push(Plan {
            mode: "assertpmux".into(),
            top: current.top.clone(),
            inline: current.inline.clone(),
            ..Plan::default()
        });
    }
    if !queried && !current.fminit.empty() {
        resolve(&mut current)?;
        jobs.push(Plan {
            mode: "prepare".into(),
            top: current.top,
            left: current.sources,
            inline: current.inline,
            fminit: current.fminit,
            internal_cells: current.internal_cells,
            ..Plan::default()
        });
    }
    if jobs.is_empty()
        && selectors.is_some()
        && !pending_count
        && !expected_error
        && pending_il.is_none()
    {
        return Ok(jobs);
    }
    if jobs.is_empty() || pending_count || pending_il.is_some() || expected_error {
        return Err("script needs a SAT command".into());
    }
    for job in &mut jobs {
        job.yosys = true;
    }
    Ok(jobs)
}

pub fn template(args: &[String]) -> Res<bool> {
    use std::io::Write;
    let [file, top, gold, gate] = args else {
        return Err("expected CONFIG TOP GOLD GATE".into());
    };
    if [top, gold, gate]
        .iter()
        .any(|s| s.is_empty() || s.contains(['\n', '\r', '#', '"']) || s.starts_with('-'))
    {
        return Err("invalid template field".into());
    }
    let mut output = fs::File::create_new(file).map_err(|e| e.to_string())?;
    write!(output,"[options]\n\n[gold]\nread -sv \"{gold}\"\nprep -top \"{top}\"\n\n[gate]\nread -sv \"{gate}\"\nprep -top \"{top}\"\n\n[strategy simple]\nuse sat\ndepth 10\n").map_err(|e|e.to_string())?;
    eprintln!("eqy template config written to '{file}'.");
    Ok(true)
}

/// Native job controls. Never remove a pre-existing work tree.
pub fn job(args: &[String]) -> Res<Plan> {
    let mut dir = None;
    let mut file = None;
    let mut workers = 1;
    let mut setup = false;
    let mut temporary = false;
    let mut debug = false;
    let mut inspect = vec![];
    let mut backup = false;
    let mut resume = false;
    let mut purge = vec![];
    let mut it = args.iter();
    while let Some(opt) = it.next() {
        match &**opt {
            "-j" | "--jobs" => {
                workers = it
                    .next()
                    .ok_or("missing worker count")?
                    .parse()
                    .map_err(|_| "invalid worker count")?;
                if !(1..=64).contains(&workers) {
                    return Err("worker count outside 1..64".into());
                }
            }
            "-d" => dir = Some(PathBuf::from(it.next().ok_or("missing work directory")?)),
            "-m" | "--setup" => setup = true,
            "-g" | "--debug" => debug = true,
            "-p" => {
                let cmd = it.next().ok_or("missing partition command")?;
                let spec = it.next().ok_or("missing partition selector")?;
                if !matches!(cmd.as_str(), "stat" | "select -list") {
                    return Err(format!("unsupported native partition command {cmd}"));
                }
                inspect.push((cmd.clone(), spec.clone()));
            }
            "-t" | "--tmp" => temporary = true,
            "-c" | "--continue" => resume = true,
            "-b" | "--backup" | "-f" | "--force" => backup = true,
            "-P" | "--purge" => purge.push(it.next().ok_or("missing purge selector")?.clone()),
            "-k" | "--keep-going" => {} // All partitions are visited by default.
            "-" if file.is_none() => file = Some(opt.as_str()),
            path if !path.starts_with('-') && file.is_none() => file = Some(path),
            _ => return Err(format!("unsupported or unsafe EQY option {opt}")),
        }
    }
    let file = file.ok_or("missing EQY file")?;
    if file == "-" && dir.is_none() {
        if setup || resume || backup {
            return Err("stdin requires an explicit result directory for this mode".into());
        }
        temporary = true;
    }
    let mut plan = eqy(file)?;
    if [backup, resume, temporary].iter().filter(|&&v| v).count() > 1
        || !purge.is_empty() && !resume
    {
        return Err("incompatible EQY directory options".into());
    }
    if (setup || backup || resume) && dir.is_none() {
        dir = Some(Path::new(file).with_extension(""));
    }
    if temporary && dir.is_some() {
        return Err("temporary mode conflicts with output directory".into());
    }
    plan.rules.workers = workers;
    plan.rules.backup = backup;
    plan.rules.resume = resume;
    plan.rules.purge = purge;
    plan.rules.setup = setup || !inspect.is_empty();
    plan.rules.debug = debug;
    plan.rules.inspect = inspect;
    plan.rules.directory = dir;
    Ok(plan)
}
