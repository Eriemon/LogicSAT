//! Map a two-state transition boundary to combinational BLIF. The checker
//! consumes an independent byte stream and does not run the mapper.
use crate::elab::{self, Design};
use crate::equiv::fresh;
use crate::logic::{Logic, Op, Word, F, T};
use crate::rtl::{self, Res};
use crate::sat::Lit;
use std::collections::{BTreeMap, HashMap};
use std::io::{self, Read, Write};
use std::time::{Duration, Instant};

type Pins = BTreeMap<String, Lit>;
struct Boundary {
    inputs: Pins,
    outputs: Pins,
    ops: Vec<Op>,
    validity: BTreeMap<Lit, String>,
    class: &'static str,
}

fn pin(map: &mut Pins, kind: &str, key: &str, word: &Word) -> Res<()> {
    for (i, bit) in word.iter().enumerate() {
        if !bit.known() || bit.one == 0 {
            return Err(format!("not a binary boundary: {key}"));
        }
        let name = format!("{kind}_{key}_{i}");
        if name.contains(['#', '\\'])
            || name.contains(char::is_whitespace)
            || map.insert(name, bit.one).is_some()
        {
            return Err("ambiguous BLIF pin".into());
        }
    }
    Ok(())
}

fn boundary(f: &Logic, d: &Design) -> Res<Boundary> {
    d.check_drivers(f)?;
    f.initial_step.set(None);
    let input = fresh(f, &d.inputs);
    let state = fresh(f, &d.regs);
    let mut inputs = Pins::new();
    let mut outputs = Pins::new();
    for (n, w) in &input {
        pin(&mut inputs, "i", n, w)?;
    }
    for (n, w) in &state {
        pin(&mut inputs, "q", n, w)?;
    }
    let fr = d.frame(f, &input, &state)?;
    if !fr.checks.is_empty() || !fr.assumes.is_empty() || !fr.domain.is_empty() {
        return Err("BLIF mapping requires unconditional design logic".into());
    }
    // JSON equivalence uses the defined part as the Boolean payload.
    // Its companion predicate MUST be proved before reporting success.
    let mut validity = BTreeMap::new();
    let mut observe = |kind: &str, name: &str, bits: &Word| -> Res<()> {
        if !f.undef || bits.iter().all(|b| b.known()) {
            return pin(&mut outputs, kind, name, bits);
        }
        for (j, &bit) in bits.iter().enumerate() {
            let condition = f.defined(bit);
            if condition != T {
                validity
                    .entry(condition)
                    .or_insert_with(|| format!("{kind}_{name}_{j}"));
            }
        }
        let payload = bits
            .iter()
            .map(|bit| crate::logic::Bit::bool(bit.one))
            .collect();
        pin(&mut outputs, kind, name, &payload)
    };
    for n in d.outputs.keys() {
        observe("o", n, &fr.signals[n])?;
    }
    if !d.separate_events {
        for (n, w) in &fr.next {
            observe("d", n, w)?;
        }
    }
    if d.edge.is_some() {
        for (i, reaction) in d.reactions(f, &input, &state)?.iter().enumerate() {
            for (n, w) in reaction {
                observe(&format!("e{i}"), n, w)?;
            }
        }
    }
    if let Some(phase) = f.initial_step.get() {
        inputs.insert("initial_phase".into(), phase.one);
    }
    if d.outputs.is_empty() {
        return Err("no observable output".into());
    }
    let class = if d.separate_events {
        "EVENT"
    } else if d.edge.is_some() {
        "STATE"
    } else {
        "COMB"
    };
    Ok(Boundary {
        inputs,
        outputs,
        ops: f.snapshot().0,
        validity,
        class,
    })
}

// Absorb the nearest gates while their combined support fits in one LUT.
fn cut(ops: &[Op], root: Lit) -> Vec<Lit> {
    let mut leaves = vec![root];
    let mut expanded = 0;
    while expanded < 4 {
        let mut next = None;
        for (i, &k) in leaves.iter().enumerate().rev() {
            if let Op::And(a, b) | Op::Parity(a, b) = ops[k as usize] {
                let mut candidate = leaves.clone();
                candidate.remove(i);
                candidate.extend([a.abs(), b.abs()].into_iter().filter(|&l| l != T));
                candidate.sort_unstable();
                candidate.dedup();
                if candidate.len() <= 4 {
                    next = Some(candidate);
                    break;
                }
            }
        }
        let Some(replaced) = next else { break };
        leaves = replaced;
        expanded += 1;
    }
    leaves
}

fn simulate(ops: &[Op], root: Lit, leaves: &[Lit], row: usize) -> Res<bool> {
    let id = root.abs();
    let bit = if id == T {
        true
    } else if let Some(pos) = leaves.iter().position(|&x| x == id) {
        row & (1 << pos) != 0
    } else {
        let eval = |l| simulate(ops, l, leaves, row);
        match ops[id as usize] {
            Op::And(a, b) => eval(a)? && eval(b)?,
            Op::Parity(a, b) => eval(a)? ^ eval(b)?,
            Op::Input => return Err("incomplete LUT support".into()),
        }
    };
    Ok(bit ^ (root < 0))
}

fn emit(b: &Boundary, top: &str) -> Res<()> {
    let _span = crate::profile::start(crate::profile::Stage::BlifWrite);
    let names: HashMap<_, _> = b.inputs.iter().map(|(n, &k)| (k, n)).collect();
    let wire = |id: Lit| {
        names
            .get(&id)
            .map(|v| v.to_string())
            .unwrap_or_else(|| format!("n{id}"))
    };
    let mut live = vec![false; b.ops.len()];
    for l in b.outputs.values() {
        live[l.unsigned_abs() as usize] = true;
    }
    let mut cells = Vec::new();
    for k in (2..live.len()).rev() {
        if !live[k] {
            continue;
        }
        if matches!(b.ops[k], Op::Input) {
            if !names.contains_key(&(k as Lit)) {
                return Err("unbound formal input".into());
            }
            continue;
        }
        let leaves = cut(&b.ops, k as Lit);
        for &i in &leaves {
            live[i as usize] = true;
        }
        cells.push((k as Lit, leaves));
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    let write_net = || -> io::Result<()> {
        writeln!(out, ".model {top}")?;
        for (kind, pins) in [("inputs", &b.inputs), ("outputs", &b.outputs)] {
            write!(out, ".{kind}")?;
            for n in pins.keys() {
                write!(out, " {n}")?;
            }
            writeln!(out)?;
        }
        for (id, leaves) in cells.into_iter().rev() {
            write!(out, ".names")?;
            for &l in &leaves {
                write!(out, " {}", wire(l))?;
            }
            writeln!(out, " n{id}")?;
            for row in 0..(1 << leaves.len()) {
                if simulate(&b.ops, id, &leaves, row).map_err(io::Error::other)? {
                    for i in 0..leaves.len() {
                        write!(out, "{}", (row >> i) & 1)?;
                    }
                    if !leaves.is_empty() {
                        write!(out, " ")?;
                    }
                    writeln!(out, "1")?;
                }
            }
        }
        for (name, &l) in &b.outputs {
            if l.abs() == T {
                writeln!(out, ".names {name}")?;
                if l == T {
                    writeln!(out, "1")?;
                }
            } else {
                writeln!(
                    out,
                    ".names {} {name}\n{} 1",
                    wire(l.abs()),
                    u8::from(l > 0)
                )?;
            }
        }
        writeln!(out, ".end")?;
        out.flush()
    };
    write_net().map_err(|e| e.to_string())
}

// Independently prove a suggested cut by bit-parallel evaluation over every
// assignment of its already checked fanins. No correspondence is assumed.
fn signature(ops: &[Op], l: Lit, inputs: &[Lit], limit: &mut usize) -> Option<u16> {
    *limit = limit.checked_sub(1)?;
    if l.abs() == 1 {
        return Some(if l == T { u16::MAX } else { 0 });
    }
    let id = l.abs();
    for (i, &v) in inputs.iter().enumerate() {
        if v.abs() == id {
            let pattern = [0xaaaa, 0xcccc, 0xf0f0, 0xff00][i];
            return Some(if v == l { pattern } else { !pattern });
        }
    }
    let val = match *ops.get(id as usize)? {
        Op::Input => return None,
        Op::And(a, b) => signature(ops, a, inputs, limit)? & signature(ops, b, inputs, limit)?,
        Op::Parity(a, b) => signature(ops, a, inputs, limit)? ^ signature(ops, b, inputs, limit)?,
    };
    Some(if l < 0 { !val } else { val })
}

fn cover(line: &str, width: usize) -> Res<u16> {
    let mut words = line.split_whitespace();
    let mut mask = u16::MAX;
    if width != 0 {
        let bits = words.next().ok_or("missing cube")?;
        if bits.len() != width {
            return Err("invalid BLIF cube width".into());
        }
        for (j, c) in bits.bytes().enumerate() {
            let var = [0xaaaa, 0xcccc, 0xf0f0, 0xff00][j];
            mask &= match c {
                b'1' => var,
                b'0' => !var,
                b'-' => u16::MAX,
                _ => return Err("invalid cube symbol".into()),
            };
        }
    }
    if words.next() != Some("1") || words.next().is_some() {
        return Err("expected BLIF on-set".into());
    }
    Ok(mask)
}

fn check(f: &Logic, b: &Boundary, top: &str, src: &str) -> Res<bool> {
    let _span = crate::profile::start(crate::profile::Stage::BlifCheck);
    let mut lines = src
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .peekable();
    if lines.next() != Some(format!(".model {top}").as_str()) {
        return Err("BLIF model mismatch".into());
    }
    for (kind, pins) in [(".inputs", &b.inputs), (".outputs", &b.outputs)] {
        let mut words = lines
            .next()
            .ok_or("missing BLIF interface")?
            .split_whitespace();
        if words.next() != Some(kind) || !words.eq(pins.keys().map(String::as_str)) {
            return Err(format!("BLIF {kind} mismatch"));
        }
    }
    let mut nets: HashMap<&str, Lit> = b.inputs.iter().map(|(n, &v)| (n.as_str(), v)).collect();
    let mut checked = 0;
    let mut luts = 0;
    let mut wide = 0;
    loop {
        let line = lines.next().ok_or("missing .end")?;
        if line == ".end" {
            break;
        }
        let mut parts = line.split_whitespace();
        if parts.next() != Some(".names") {
            return Err("unsupported BLIF directive".into());
        }
        let name = parts.next_back().ok_or("missing BLIF target")?;
        if nets.contains_key(name) {
            return Err(format!("duplicate BLIF net {name}"));
        }
        let pins = parts
            .map(|n| {
                nets.get(n)
                    .copied()
                    .ok_or_else(|| format!("undriven BLIF net {n}"))
            })
            .collect::<Res<Vec<_>>>()?;
        if pins.len() > 4 {
            return Err("LUT exceeds four inputs".into());
        }
        let mut table = 0;
        while lines.peek().is_some_and(|l| !l.starts_with('.')) {
            table |= cover(lines.next().unwrap(), pins.len())?;
        }
        let hint = name
            .strip_prefix('n')
            .and_then(|s| s.parse::<Lit>().ok())
            .filter(|&i| {
                i > 1 && (i as usize) < b.ops.len() && !matches!(b.ops[i as usize], Op::Input)
            });
        let expected = b.outputs.get(name).copied().or(hint);
        let value = if let Some(l) =
            expected.filter(|&l| signature(&b.ops, l, &pins, &mut 96) == Some(table))
        {
            checked += 1;
            l
        } else {
            // An unrelated or changed network can still be equivalent.
            // Encode the actual on-set and let the full miter decide.
            f.any(
                (0..1usize << pins.len())
                    .filter(|&i| table & (1 << i) != 0)
                    .map(|row| {
                        f.all(
                            pins.iter()
                                .enumerate()
                                .map(|(i, &v)| if row & (1 << i) == 0 { -v } else { v }),
                        )
                    }),
            )
        };
        if !b.outputs.contains_key(name) {
            luts += 1;
            if pins.len() > 2 {
                wide += 1;
            }
        }
        nets.insert(name, value);
    }
    if lines.next().is_some() {
        return Err("trailing BLIF directives".into());
    }
    let mut differences = Vec::new();
    for (n, &expected) in &b.outputs {
        let &actual = nets
            .get(n.as_str())
            .ok_or_else(|| format!("missing BLIF output {n}"))?;
        let bad = f.xor(actual, expected);
        if bad != F {
            differences.push((n, bad));
        }
    }
    println!(
        "c class={} inputs={} outputs={} luts={} wide={} discharged={}",
        b.class,
        b.inputs.len(),
        b.outputs.len(),
        luts,
        wide,
        checked
    );
    if !differences.is_empty() {
        let mut groups = crate::decompose::Groups::default();
        groups.add(
            "blif",
            0,
            &differences.iter().map(|x| x.1).collect::<Vec<_>>(),
        );
        match groups.solve(f, Instant::now() + Duration::from_secs(60))? {
            crate::sat::Answer::Sat(m) => {
                let (name, _) = differences
                    .iter()
                    .find(|(_, k)| crate::sat::holds(&m, *k))
                    .ok_or("miter replay")?;
                println!("s DIFFERENT {name}");
                for (pin, &l) in &b.inputs {
                    if crate::sat::holds(&m, l) {
                        println!("v {pin} 1");
                    }
                }
                return Ok(false);
            }
            crate::sat::Answer::Open => {
                println!("UNKNOWN");
                return Ok(false);
            }
            crate::sat::Answer::Unsat => {}
        }
    }
    println!("s {}_EQUIVALENT", b.class);
    Ok(true)
}

// Select a top only if the parsed library has one uninstantiated root.
// An ambiguous library must not silently verify a convenient submodule.
fn unique_root(lib: &elab::Library, order: &[String], rank: bool) -> Res<String> {
    use rtl::Action;
    fn mark(a: &Action, used: &mut std::collections::BTreeSet<String>) {
        match a {
            Action::Instance(kind, ..) => {
                used.insert(kind.clone());
            }
            Action::List(items) => {
                for item in items {
                    mark(item, used);
                }
            }
            Action::Branch(_, yes, no) => {
                mark(yes, used);
                mark(no, used);
            }
            Action::Covered(_, x)
            | Action::Loop(_, _, _, _, x, _)
            | Action::Active(_, x, _)
            | Action::Start(x) => mark(x, used),
            _ => {}
        }
    }
    let mut edges = BTreeMap::new();
    let mut used = std::collections::BTreeSet::new();
    for (name, module) in lib {
        let mut links = std::collections::BTreeSet::new();
        for item in &module.body {
            mark(item, &mut links);
        }
        links.retain(|key| lib.contains_key(key));
        used.extend(links.iter().cloned());
        edges.insert(name.clone(), links);
    }
    let roots: Vec<_> = order.iter().filter(|name| !used.contains(*name)).collect();
    if roots.is_empty() {
        return Err("no unique top in source".into());
    }
    if roots.len() == 1 {
        return Ok(roots[0].clone());
    }
    if !rank {
        return Err("multiple independent tops in source".into());
    }
    fn depth(
        key: &str,
        edges: &BTreeMap<String, std::collections::BTreeSet<String>>,
        memo: &mut BTreeMap<String, Option<usize>>,
        limit: usize,
    ) -> Res<usize> {
        if let Some(n) = memo.get(key) {
            return n.ok_or("cyclic module instantiation".into());
        }
        if limit > 128 {
            return Err("module depth limit".into());
        }
        memo.insert(key.to_string(), None);
        let mut best = 0;
        for child in &edges[key] {
            best = best.max(1 + depth(child, edges, memo, limit + 1)?);
        }
        memo.insert(key.to_string(), Some(best));
        Ok(best)
    }
    // Equal-depth modules are visited in reverse declaration order.
    let mut memo = BTreeMap::new();
    let mut ranked = vec![];
    for root in roots {
        ranked.push((depth(root, &edges, &mut memo, 0)?, root));
    }
    let (_, winner) = ranked.iter().max_by_key(|(depth, _)| *depth).unwrap();
    eprintln!("> WARNING: [top] selected {winner} by hierarchy depth from {ranked:?}");
    Ok((*winner).clone())
}

pub fn run(args: &[String]) -> Res<bool> {
    let top = args.get(1).ok_or("missing BLIF top")?;
    let mut files = args[2..].to_vec();
    let zero = args[0] == "equiv-json" && files.first().is_some_and(|s| s == "-set-init-zero");
    if zero {
        files.remove(0);
    }
    let reset = if args[0] == "equiv-json" && files.first().is_some_and(|s| s == "-reset") {
        if zero || files.len() < 6 {
            return Err("choose a single initialization contract".into());
        }
        let level = match files[2].as_str() {
            "0" => false,
            "1" => true,
            _ => return Err("expected reset level 0 or 1".into()),
        };
        let pin = files[1].clone();
        files.drain(..3);
        Some((pin, level))
    } else {
        None
    };
    let reference = if args[0] == "equiv-json" {
        if files.len() < 3 || files[files.len() - 2] != "--" {
            return Err("expected RTL files -- REFERENCE.json".into());
        }
        let path = files.pop().unwrap();
        files.pop();
        Some(path)
    } else {
        None
    };
    let exposed = if let Some(i) = files.iter().position(|t| t == "-expose-wire") {
        files.remove(i);
        if i == files.len() {
            return Err("missing wire name".into());
        }
        Some(files.remove(i))
    } else {
        None
    };
    if files
        .iter()
        .any(|s| s.starts_with('-') && !s.starts_with("-I=") && !s.starts_with("-D"))
    {
        return Err("BLIF expects explicit RTL sources".into());
    }
    let mut f = Logic::new(reference.is_some());
    let (mut lib, order) = rtl::load_ordered(&files, None)?;
    let resolved;
    let top = if top == "-auto-top" || top == "-hierarchy-top" {
        resolved = unique_root(&lib, &order, top == "-hierarchy-top")?;
        &resolved
    } else {
        top
    };
    let pads: std::collections::BTreeSet<_> = lib
        .get(top)
        .ok_or("missing top")?
        .names
        .iter()
        .filter(|decl| decl.kind == "inout")
        .map(|decl| decl.name.clone())
        .collect();
    crate::storage::lower(&mut lib, &f, true)?;
    crate::hierarchy::link(&mut lib, top, &f)?;
    if let Some(id) = exposed {
        elab::expose_wire(lib.get_mut(top).ok_or("missing top")?, &id)?;
        eprintln!("> WARNING: [blif] explicit free input {id}");
    }
    let d = Design::build(&lib, top, &f, 0)?;
    if reference.is_some() {
        f.operands = Some(Default::default());
    }
    let b = boundary(&f, &d)?;
    let operands = f
        .operands
        .take()
        .map(|t| t.into_inner())
        .unwrap_or_default();
    if let Some(path) = reference {
        return crate::transition::run(
            &f,
            top,
            &path,
            zero,
            reset,
            &b.inputs,
            &b.outputs,
            &b.validity,
            operands,
            lib[top].nba_feedback.as_deref(),
            &d.flat_words(&f)?,
            &pads,
        );
    }
    if args[0] == "blif" {
        emit(&b, top)?;
        Ok(true)
    } else {
        let mut text = String::new();
        io::stdin()
            .take(512 * 1024 * 1024 + 1)
            .read_to_string(&mut text)
            .map_err(|e| e.to_string())?;
        if text.len() > 512 * 1024 * 1024 {
            return Err("BLIF input limit".into());
        }
        check(&f, &b, top, &text)
    }
}
