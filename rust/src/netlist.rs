//! Bit-accurate, zero-delay lowering of a synchronous Xilinx structural design.
use crate::cells::port;
use crate::elab::{literal, Library};
use crate::logic::{integer, Logic};
use crate::rtl::{Action, Expr, Module, Process, Res};
use std::collections::BTreeMap;
use Expr::*;

fn index(word: Expr, bit: usize) -> Expr {
    match word {
        Join(words)
            if bit < words.len() && words.iter().all(|x| matches!(x, Slice(_, _, None))) =>
        {
            words[words.len() - 1 - bit].clone()
        }
        _ => Slice(Box::new(word), Box::new(Id(bit.to_string())), None),
    }
}
fn choose(c: Expr, t: Expr, e: Expr) -> Expr {
    if t == e {
        return t;
    }
    if t == Id("1'b1".into()) && e == Id("1'b0".into()) {
        return c;
    }
    Choice(Box::new(c), Box::new(t), Box::new(e))
}
fn binary(op: &str, l: Expr, r: Expr) -> Expr {
    Binary(op.into(), Box::new(l), Box::new(r))
}
fn lut(inputs: &[Expr], table: u128) -> Expr {
    let Some((high, rest)) = inputs.split_last() else {
        return Id(format!("1'b{}", table & 1));
    };
    let width = 1usize << rest.len();
    choose(high.clone(), lut(rest, table >> width), lut(rest, table))
}
fn assign(m: &mut Module, to: Expr, value: Expr) {
    m.body.push(Action::Assign(to, value, false));
}

fn storage(m: &mut Module, clk: &str, name: String, n: usize, d: Expr, init: Expr) {
    m.names.push(port("reg", name.clone(), n));
    m.start.push(Action::Assign(Id(name.clone()), init, false));
    m.synchronous.push(Process {
        events: vec![(clk.into(), true)],
        code: Action::Assign(Id(name), d, true),
    });
}

pub fn lower(lib: &mut Library, top: &str, f: &Logic) -> Res<()> {
    let m = lib.get_mut(top).ok_or("missing structural top")?;
    let mut buffers = BTreeMap::new();
    let actions = std::mem::take(&mut m.body);
    for action in &actions {
        if let Action::Instance(k, _, _, pins) = action {
            if matches!(k.as_str(), "IBUF" | "BUFG") {
                let p: BTreeMap<_, _> = pins.iter().cloned().collect();
                if let (Some(Id(i)), Some(Id(o))) = (p.get("I"), p.get("O")) {
                    buffers.insert(o.clone(), i.clone());
                }
            }
        }
    }
    for item in actions {
        let Action::Instance(kind, label, params, pins) = item else {
            m.body.push(item);
            continue;
        };
        let pin = |key: &str| {
            pins.iter()
                .find(|(k, _)| k == key)
                .map(|pair| pair.1.clone())
                .ok_or_else(|| format!("missing pin {label}.{key}"))
        };
        let init = |key: &str| {
            params
                .iter()
                .find(|(k, _)| k == key)
                .map(|pair| pair.1.clone())
        };
        let clock = |id: &str| -> Res<String> {
            let Id(mut n) = pin(id)? else {
                return Err("non-scalar primitive clock".into());
            };
            for _ in 0..=buffers.len() {
                let Some(s) = buffers.get(&n) else {
                    return Ok(n);
                };
                n = s.clone();
            }
            Err("clock buffer loop".into())
        };
        if params.iter().any(|(k, _)| {
            k != "INIT"
                && !(kind == "RAM32M" && matches!(&**k, "INIT_A" | "INIT_B" | "INIT_C" | "INIT_D"))
        }) {
            return Err(format!("unhandled parameters on {label}"));
        }
        match kind.as_str() {
            "GND" => assign(m, pin("G")?, Id("1'b0".into())),
            "VCC" => assign(m, pin("P")?, Id("1'b1".into())),
            "IBUF" | "OBUF" | "BUFG" => assign(m, pin("O")?, pin("I")?),
            "LUT1" | "LUT2" | "LUT3" | "LUT4" | "LUT5" | "LUT6" => {
                let n = (kind.as_bytes()[3] - b'0') as usize;
                let Some(Id(raw)) = init("INIT") else {
                    return Err("constant LUT INIT required".into());
                };
                let table = integer(&literal(&raw, 0, f)?).ok_or("non-binary LUT")?;
                let inputs = (0..n)
                    .map(|i| pin(&format!("I{i}")))
                    .collect::<Res<Vec<_>>>()?;
                assign(m, pin("O")?, lut(&inputs, table));
            }
            "CARRY4" => {
                let mut c = binary("|", pin("CI")?, pin("CYINIT")?);
                let mut co = vec![];
                let mut sum = vec![];
                for i in 0..4 {
                    let s = index(pin("S")?, i);
                    sum.push(binary("^", s.clone(), c.clone()));
                    c = choose(s, c, index(pin("DI")?, i));
                    co.push(c.clone());
                }
                for (id, mut digits) in [("CO", co), ("O", sum)] {
                    if let Ok(o) = pin(id) {
                        digits.reverse();
                        assign(m, o, Join(digits));
                    }
                }
            }
            "FDRE" | "FDSE" => {
                let set = kind == "FDSE";
                let preset = Id(if set { "1'b1" } else { "1'b0" }.into());
                let name = format!("{label}.Q");
                let update = choose(pin("CE")?, pin("D")?, Id(name.clone()));
                let data = choose(pin(if set { "S" } else { "R" })?, preset.clone(), update);
                storage(
                    m,
                    &clock("C")?,
                    name.clone(),
                    1,
                    data,
                    init("INIT").unwrap_or(preset),
                );
                assign(m, pin("Q")?, Id(name));
            }
            "RAM32M" | "RAM32X1D" => {
                let many = kind == "RAM32M";
                let bus = |base: &str| -> Res<Expr> {
                    Ok(Join(
                        (0..5)
                            .rev()
                            .map(|i| pin(&format!("{base}{i}")))
                            .collect::<Res<_>>()?,
                    ))
                };
                let address = if many { pin("ADDRD")? } else { bus("A")? };
                for group in if many {
                    vec!["A", "B", "C", "D"]
                } else {
                    vec![""]
                } {
                    let width = if many { 2 } else { 1 };
                    let output = if many {
                        format!("DO{group}")
                    } else {
                        "DPO".into()
                    };
                    let key = if many {
                        format!("INIT_{group}")
                    } else {
                        "INIT".into()
                    };
                    let name = if many {
                        format!("{label}.mem_{}", group.to_lowercase())
                    } else {
                        format!("{label}.mem")
                    };
                    let data = pin(&if many {
                        format!("DI{group}")
                    } else {
                        "D".into()
                    })?;
                    let mut d = vec![];
                    for i in (0..32).rev() {
                        let hit = binary(
                            "&",
                            pin("WE")?,
                            binary("==", address.clone(), Id(format!("5'd{i}"))),
                        );
                        for j in (0..width).rev() {
                            let v = if many {
                                index(data.clone(), j)
                            } else {
                                data.clone()
                            };
                            d.push(choose(
                                hit.clone(),
                                v,
                                index(Id(name.clone()), width * i + j),
                            ));
                        }
                    }
                    storage(
                        m,
                        &clock("WCLK")?,
                        name.clone(),
                        width * 32,
                        Join(d),
                        init(&key).unwrap_or(Id("'0".into())),
                    );
                    let read = |addr: Expr| {
                        if many {
                            Join(
                                (0..2)
                                    .rev()
                                    .map(|i| {
                                        Slice(
                                            Box::new(Id(name.clone())),
                                            Box::new(Join(vec![
                                                addr.clone(),
                                                Id(format!("1'b{i}")),
                                            ])),
                                            None,
                                        )
                                    })
                                    .collect(),
                            )
                        } else {
                            Slice(Box::new(Id(name.clone())), Box::new(addr), None)
                        }
                    };
                    if let Ok(o) = pin(&output) {
                        assign(
                            m,
                            o,
                            read(if many {
                                pin(&format!("ADDR{group}"))?
                            } else {
                                bus("DPRA")?
                            }),
                        );
                    }
                    if !many {
                        if let Ok(o) = pin("SPO") {
                            assign(m, o, read(address.clone()));
                        }
                    }
                }
            }
            _ => return Err(format!("unsupported primitive {kind}")),
        }
    }
    println!(
        "c structural processes={} equations={}",
        m.synchronous.len(),
        m.body.len()
    );
    Ok(())
}

use crate::elab::{Design, Frame, Signals};
use crate::equiv::{fresh, translate, Plan};
use crate::logic::{show, Op, ONE, ZERO};
use crate::sat::{holds, Lit};
use crate::sim::Job;
use crate::wave::Trace;

struct Machine {
    q: Signals,
    frame: Frame,
    init: Signals,
}

// Disconnect the DUT and retain the wrapper logic as a combinational source
// of stimulus. Resolve feedback before clocking the circuit.
fn warm(
    f: &Logic,
    d: &Design,
    lib: &Library,
    top: &str,
    dut: &str,
    job: &Job,
    pins: &Signals,
    path: Option<&std::path::Path>,
) -> Res<Machine> {
    if d.edge.as_ref() != Some(&(job.clock.clone(), !job.negative))
        || !d.uniform_events()
        || d.asynchronous.is_some()
    {
        return Err("sim -w needs a single common clock".into());
    }
    let stage_timer = crate::profile::group("wrapper_setup");
    let mut wrapper = lib.get(top).ok_or("missing warmup wrapper")?.clone();
    let mut links = BTreeMap::new();
    let mut code = vec![];
    for act in wrapper.body {
        if let Action::Instance(k, _, params, ports) = act {
            if k != dut || !links.is_empty() || !params.is_empty() {
                return Err("writeback requires one unparameterized instance".into());
            }
            for (pin, value) in ports {
                let Id(net) = value else {
                    return Err("non-wire warmup connection".into());
                };
                if d.outputs.contains_key(&pin) {
                    let item = wrapper
                        .names
                        .iter_mut()
                        .find(|n| n.name == net)
                        .ok_or("unknown wrapper output")?;
                    item.kind = "input".into();
                }
                links.insert(pin, net);
            }
        } else {
            code.push(act);
        }
    }
    if links.get(&job.clock) != Some(&job.clock) {
        return Err("unconnected wrapper clock".into());
    }
    wrapper.body = code;
    let envlib = Library::from([(top.to_owned(), wrapper)]);
    let sim = Logic::new(false);
    let env = Design::build(&envlib, top, &sim, 0)?;
    if !env.regs.is_empty() {
        return Err("stateful testbench".into());
    }
    drop(stage_timer);
    let stage_timer = crate::profile::group("warm_frame");
    let q = fresh(f, &d.regs);
    f.initial_step.set(None);
    let phase = f.initial_bit();
    let frame = d.frame(f, pins, &q)?;
    if !frame.next.values().flatten().all(|b| b.known()) {
        return Err("non-binary gate state".into());
    }
    drop(stage_timer);
    let stage_timer = crate::profile::group("writeback");
    // Only D inputs at an active edge and outputs during settling are
    // observable. In particular, gate warmup need not replay the gold DAG.
    let clocked: Vec<_> = q
        .iter()
        .flat_map(|(n, w)| w.iter().zip(&frame.next[n]))
        .map(|(q, d)| (q.one as usize, d.one))
        .collect();
    let capture = f.replay_cone(clocked.iter().map(|p| p.1));
    let observed = f.replay_cone(
        d.outputs
            .keys()
            .flat_map(|n| frame.signals[n].iter().map(|b| b.one)),
    );
    let mut pending = Vec::with_capacity(clocked.len());
    let mut values = vec![false; f.operations().len()];
    let drive = |values: &mut Vec<bool>, vars: &Signals, bindings: &Signals| -> Res<()> {
        for (n, w) in vars {
            if let Some(v) = bindings.get(n) {
                if v.len() != w.len() {
                    return Err(format!("wrapper width {n}"));
                }
                for (bit, b) in w.iter().zip(v) {
                    if *b != ZERO && *b != ONE {
                        return Err("nonconstant stimulus".into());
                    }
                    values[bit.one as usize] = *b == ONE;
                }
            }
        }
        Ok(())
    };
    drive(&mut values, &q, &d.initial)?;
    let stimulus = job.stimulus(&env)?;
    let mut trace = Trace {
        end: stimulus.end,
        exponent: stimulus.exponent,
        ..Trace::default()
    };
    let mut primary = Signals::new();
    let mut prev = None;
    let mut edges = 0;
    for (&t, signals) in &stimulus.samples {
        for (id, bits) in signals {
            primary.insert(
                id.clone(),
                bits.bytes()
                    .rev()
                    .map(|b| if b == b'1' { ONE } else { ZERO })
                    .collect(),
            );
        }
        let high = primary[&job.clock][0] == ONE;
        if prev == Some(job.negative) && high != job.negative {
            // Read every D from the same pre-edge valuation.
            Logic::replay_ops(capture.iter().copied(), &mut values, &[])?;
            pending.clear();
            pending.extend(clocked.iter().map(|&(q, d)| (q, holds(&values, d))));
            for &(n, v) in &pending {
                values[n] = v;
            }
            edges += 1;
        }
        prev = Some(high);
        values[phase.one as usize] = edges == 0;
        let mut settled = false;
        for _ in 0..32 {
            Logic::replay_ops(observed.iter().copied(), &mut values, &[])?;
            let mut args = primary.clone();
            for (pin, net) in &links {
                if d.outputs.contains_key(pin) {
                    args.insert(
                        net.clone(),
                        frame.signals[pin]
                            .iter()
                            .map(|v| if holds(&values, v.one) { ONE } else { ZERO })
                            .collect(),
                    );
                }
            }
            let result = env.frame(&sim, &args, &Signals::new())?;
            let mut change = false;
            for (pin, word) in pins {
                if let Some(net) = links.get(pin) {
                    let bits = result
                        .signals
                        .get(net)
                        .ok_or_else(|| format!("missing driver {net}"))?;
                    if word.len() != bits.len() {
                        return Err(format!("input width {net}"));
                    }
                    for (v, b) in word.iter().zip(bits) {
                        let id = v.one as usize;
                        let value = *b == ONE;
                        change |= values[id] != value;
                        values[id] = value;
                    }
                }
            }
            if !change {
                settled = true;
                break;
            }
        }
        if !settled {
            return Err("warmup combinational feedback".into());
        }
        let row = d
            .inputs
            .keys()
            .chain(d.outputs.keys())
            .map(|n| (n.clone(), show(&frame.signals[n], &values)))
            .collect();
        trace.samples.insert(t, row);
    }
    if let (Some(root), Some(file)) = (path, &job.vcd) {
        let name = std::path::Path::new(file);
        if name.file_name() != Some(name.as_os_str()) {
            return Err("unsafe writeback VCD name".into());
        }
        trace.write_vcd(dut, root.join(name).to_str().ok_or("VCD output path")?)?;
    }
    drop(stage_timer);
    let init: Signals = q
        .iter()
        .map(|(n, w)| {
            (
                n.clone(),
                w.iter()
                    .map(|b| if holds(&values, b.one) { ONE } else { ZERO })
                    .collect(),
            )
        })
        .collect();
    println!(
        "c writeback edges={edges} registers={} ones={}",
        init.len(),
        init.values().flatten().filter(|&&b| b == ONE).count()
    );
    Ok(Machine { q, frame, init })
}

pub fn compare(
    p: &Plan,
    f: &Logic,
    a: &Design,
    b: &Design,
    lib: &Library,
    peer: &Library,
    top: &str,
    job: &Job,
) -> Res<bool> {
    if a.inputs != b.inputs || a.outputs != b.outputs {
        return Err("warmup interface mismatch".into());
    }
    let inputs = fresh(f, &a.inputs);
    let gold = warm(f, a, lib, top, &p.top, job, &inputs, None)?;
    let gate = warm(
        f,
        b,
        peer,
        top,
        &p.other,
        job,
        &translate(p, &inputs),
        p.rules.directory.as_deref(),
    )?;
    let stage_timer = crate::profile::group("state_export");
    if let Some(dir) = &p.rules.directory {
        for (label, m) in [("gold", &gold), ("gate", &gate)] {
            // Export state bits, constants and aliases driven directly by Q.
            let mut levels = BTreeMap::from([(1, true)]);
            for (name, w) in &m.q {
                for (q, v) in w.iter().zip(&m.init[name]) {
                    levels.insert(q.one, *v == ONE);
                }
            }
            let mut rows = String::new();
            for (name, w) in &m.frame.signals {
                for (i, bit) in w.iter().enumerate() {
                    if let Some(b) = levels.get(&bit.one.abs()) {
                        let index = m.frame.offsets.get(name).map_or(i as isize, |(msb, lsb)| {
                            if msb >= lsb {
                                lsb + i as isize
                            } else {
                                lsb - i as isize
                            }
                        });
                        let key = name.trim_start_matches('\\');
                        let id = if w.len() == 1 {
                            key.to_owned()
                        } else {
                            format!("{key}[{index}]")
                        };
                        rows.push_str(&format!("{id} {}\n", u8::from(*b ^ (bit.one < 0))));
                    }
                }
            }
            std::fs::write(dir.join(format!("{label}_init.txt")), rows)
                .map_err(|e| e.to_string())?;
        }
    }
    if p.rules.setup {
        return Ok(true);
    }
    drop(stage_timer);
    check(f, p, a, &inputs, &gold, &gate)
}

type StateBit = (Lit, Lit, bool, String);
struct Samples<'a> {
    samples: BTreeMap<Lit, Vec<u64>>,
    hot: Vec<(&'a String, &'a crate::logic::Word)>,
    classes: Vec<usize>,
}
struct Relation {
    links: std::collections::HashMap<Lit, Lit>,
    targets: Vec<(String, Lit, Lit)>,
    indices: BTreeMap<Lit, usize>,
    live: Vec<bool>,
}

// A block transfers Q and observable outputs in cycle order. The producer
// must read all old D values before writing the next Q (including Q swaps).
struct Wave {
    gates: Vec<(usize, Op)>,
    values: Vec<u64>,
    outputs: Vec<Lit>,
}
impl Wave {
    fn block(
        &mut self,
        boundary: &[StateBit],
        pins: &[usize],
        history: &[u64],
        begin: usize,
        rows: &mut [u64],
    ) {
        let width = boundary.len() + self.outputs.len();
        let val =
            |v: &[u64], l: Lit| v[l.unsigned_abs() as usize] ^ if l < 0 { u64::MAX } else { 0 };
        let values = &mut self.values;
        for (offset, row) in rows.chunks_exact_mut(width).enumerate() {
            let cycle = begin + offset;
            // D may be a direct or inverted input, not just an internal
            // gate. Capture it before replacing the previous cycle's pins.
            for (slot, (_, d, initial, _)) in row.iter_mut().zip(boundary) {
                *slot = if cycle == 0 {
                    if *initial {
                        !0
                    } else {
                        0
                    }
                } else {
                    val(values, *d)
                };
            }
            for (&k, &v) in pins.iter().zip(&history[cycle * pins.len()..]) {
                values[k] = v;
            }
            for (&word, (q, _, _, _)) in row.iter().zip(boundary) {
                values[*q as usize] = word;
            }
            for &(i, op) in &self.gates {
                values[i] = match op {
                    Op::Input => continue,
                    Op::And(a, b) => val(values, a) & val(values, b),
                    Op::Parity(a, b) => val(values, a) ^ val(values, b),
                };
            }
            for (slot, &x) in row[boundary.len()..].iter_mut().zip(&self.outputs) {
                *slot = val(values, x);
            }
        }
    }
}
// A mismatching lane is replayed serially before it can be reported.
// Equal signatures are only proposals for a subsequent induction check.
fn simulate<'a>(
    f: &Logic,
    p: &Plan,
    a: &Design,
    pins: &Signals,
    l: &'a Machine,
    r: &Machine,
    ops: &[Op],
    boundary: &[StateBit],
) -> Res<Option<Samples<'a>>> {
    let mut samples = BTreeMap::<Lit, Vec<u64>>::new();
    for w in l.q.values().filter(|w| w.len() <= 8) {
        for b in w {
            samples.insert(b.one, Vec::new());
        }
    }
    let mut hot: Vec<_> =
        l.q.iter()
            .filter(|(_, w)| (3..=16).contains(&w.len()))
            .collect();
    let mut values = vec![0u64; ops.len()];
    values[1] = u64::MAX;
    let mut classes = vec![0usize; ops.len()];
    let mut rand = 0x96f53dbef873ab17u64;
    let _elapsed = crate::profile::group("state_simulation");
    // After the first few cycles most prior classes no longer split.
    // The first observed word in a class needs no tree lookup. Exact
    // (old class, normalized word) keys cover all the other words.
    let mut first = vec![(0usize, 0u64, 0usize); boundary.len() + 1];
    let mut splits = BTreeMap::new();

    let ports: Vec<_> = pins.values().flatten().map(|b| b.one as usize).collect();
    let observed: Vec<_> = a
        .outputs
        .keys()
        .flat_map(|name| {
            l.frame.signals[name]
                .iter()
                .zip(&r.frame.signals[p.other_name(name)])
                .enumerate()
                .map(move |(i, (x, y))| (name, i, *x, *y))
        })
        .collect();
    for h in samples.values_mut() {
        h.reserve(2048);
    }
    let mut history = Vec::with_capacity(ports.len() * 2048);
    for cycle in 0..2048 {
        for &pin in &ports {
            rand ^= rand << 13;
            rand ^= rand >> 7;
            rand ^= rand << 17;
            values[pin] = rand;
        }
        // Bias reset toward execution and exercise full-width interfaces.
        for (name, w) in pins {
            if let Some((_, active)) = a.asynchronous.as_ref().filter(|(n, _)| n == name) {
                values[w[0].one as usize] = if (cycle % 64 == 63) == *active { !0 } else { 0 };
            } else if name.ends_with("resetn") || name.ends_with("rst_n") {
                values[w[0].one as usize] = if cycle % 64 == 63 { 0 } else { u64::MAX };
            }
            if w.len() >= 16 && cycle % 3 != 0 {
                let k = (cycle / 3) % 128;
                for (i, b) in w.iter().take(7).enumerate() {
                    values[b.one as usize] = if k & (1 << i) != 0 { !0 } else { 0 };
                }
            }
        }
        if let Some((clock, rise)) = &a.edge {
            values[pins[clock][0].one as usize] = if *rise { !0 } else { 0 };
        }
        history.extend(ports.iter().map(|&pin| values[pin]));
    }
    // With a single worker run one combined graph. There is no need to
    // copy the external pins twice or buffer a second stream of states.
    let parallel = p.rules.workers >= 2 && ops.len() >= 8192;
    let count = if parallel {
        l.q.values().map(Vec::len).sum::<usize>()
    } else {
        boundary.len()
    };
    let (lhs, rhs) = boundary.split_at(count);
    let build = |bits: &[StateBit], outputs: Vec<Lit>| {
        let gates = f.replay_cone(bits.iter().map(|x| x.1).chain(outputs.iter().copied()));
        let mut values = vec![0u64; ops.len()];
        values[1] = u64::MAX;
        Wave {
            gates,
            values,
            outputs,
        }
    };
    let mut outputs: Vec<Lit> = observed.iter().map(|x| x.2.one).collect();
    if !parallel {
        outputs.extend(observed.iter().map(|x| x.3.one));
    }
    let mut left = build(lhs, outputs);
    let lw = lhs.len() + observed.len();
    let rw = rhs.len() + observed.len();
    if lw == 0 || rw == 0 {
        return Err("empty simulation boundary".into());
    }
    let block = if parallel { 32 } else { 1 };
    let stride = if parallel { lw } else { lw + rw };
    std::thread::scope(|scope| -> Res<Option<Samples<'a>>> {
        let (send, receive) = std::sync::mpsc::sync_channel(1);
        let (release, pool) = std::sync::mpsc::channel();
        if parallel {
            let mut worker = build(rhs, observed.iter().map(|x| x.3.one).collect());
            let (ports, history) = (&ports, &history);
            scope.spawn(move || {
                for t in (0..2048).step_by(block) {
                    let mut rows = pool.try_recv().unwrap_or_else(|_| vec![0; rw * block]);
                    worker.block(rhs, ports, history, t, &mut rows);
                    if send.send(rows).is_err() {
                        break;
                    }
                }
            });
        }
        let mut arows = vec![0; stride * block];
        let mut brows = Vec::new();
        for start in (0..2048).step_by(block) {
            left.block(lhs, &ports, &history, start, &mut arows);
            if parallel {
                let next = receive.recv().map_err(|_| "simulation worker stopped")?;
                if !brows.is_empty() {
                    let _ = release.send(brows);
                }
                brows = next;
            }
            for (j, row) in arows.chunks_exact(stride).enumerate() {
                let (a_row, b_row) = if parallel {
                    (row, &brows[j * rw..(j + 1) * rw])
                } else {
                    row.split_at(lw)
                };
                let cycle = start + j;
                let state = a_row[..count].iter().chain(&b_row[..rhs.len()]);
                splits.clear();
                let mut labels = 0usize;
                for ((q, _, initial, _), &word) in boundary.iter().zip(state) {
                    let k = *q as usize;
                    values[k] = word;
                    let previous = classes[k];
                    let value = if *initial { !word } else { word };
                    let slot = &mut first[previous];
                    classes[k] = if previous == 0 && value == 0 {
                        0
                    } else if slot.0 != cycle + 1 {
                        labels += 1;
                        *slot = (cycle + 1, value, labels);
                        labels
                    } else if slot.1 == value {
                        slot.2
                    } else {
                        *splits.entry((previous, value)).or_insert_with(|| {
                            labels += 1;
                            labels
                        })
                    };
                }
                for (key, history) in &mut samples {
                    history.push(values[*key as usize]);
                }
                hot.retain(|(_, w)| {
                    let mut used = 0u64;
                    for b in *w {
                        let mask = values[b.one as usize];
                        if used & mask != 0 {
                            return false;
                        }
                        used |= mask;
                    }
                    used == u64::MAX
                });

                for (idx, &(name, i, x, y)) in observed.iter().enumerate() {
                    let mismatch = a_row[count + idx] ^ b_row[rhs.len() + idx];
                    if mismatch != 0 {
                        let lane = mismatch.trailing_zeros();
                        let mut replay = vec![false; ops.len()];
                        for &(q, _, initial, _) in boundary {
                            replay[q as usize] = initial;
                        }
                        let mut rows = String::new();
                        for t in 0..=cycle {
                            let sample = &history[t * ports.len()..(t + 1) * ports.len()];
                            for (input, v) in pins.values().flatten().zip(sample) {
                                replay[input.one as usize] = v & (1 << lane) != 0;
                            }
                            f.replay(&mut replay, &[])?;
                            for (pin, w) in pins {
                                rows.push_str(&format!("v {} {pin} {}\n", t + 1, show(w, &replay)));
                            }
                            if t == cycle {
                                break;
                            }
                            let data: Vec<_> =
                                boundary.iter().map(|s| holds(&replay, s.1)).collect();
                            for (s, d) in boundary.iter().zip(data) {
                                replay[s.0 as usize] = d;
                            }
                        }
                        if holds(&replay, x.one) == holds(&replay, y.one) {
                            return Err("packed trace failed replay".into());
                        }
                        p.negative_result.set(true);
                        let origin = if a.asynchronous.is_some() {
                            "after_reset"
                        } else {
                            "after_writeback"
                        };
                        println!(
                            "s COUNTEREXAMPLE {origin}={} {name}[{i}]\n{rows}",
                            cycle + 1
                        );
                        return Ok(None);
                    }
                }
            }
        }
        Ok(Some(Samples {
            samples,
            hot,
            classes,
        }))
    })
}

fn correspondence(
    p: &Plan,
    a: &Design,
    l: &Machine,
    r: &Machine,
    ops: &[Op],
    boundary: &[StateBit],
    classes: &[usize],
) -> Relation {
    // Trace matches propose relations only. Prefer a named Q or an explicit
    // memory bit match to two wires that merely looked alike during warmup.
    let mut links = std::collections::HashMap::new();
    let mut targets = vec![];
    let mut indices = BTreeMap::new();
    for (i, (q, _, _, _)) in boundary.iter().enumerate() {
        indices.insert(*q, i);
    }
    let mut live = vec![false; ops.len()];
    let mut stack = vec![];
    for name in a.outputs.keys() {
        for (i, (x, y)) in l.frame.signals[name]
            .iter()
            .zip(&r.frame.signals[p.other_name(name)])
            .enumerate()
        {
            targets.push((format!("out.{name}[{i}]"), x.one, y.one));
            stack.extend([x.one.abs(), y.one.abs()]);
        }
    }
    while let Some(k) = stack.pop() {
        if std::mem::replace(&mut live[k as usize], true) {
            continue;
        }
        match ops[k as usize] {
            Op::And(x, y) | Op::Parity(x, y) => stack.extend([x.abs(), y.abs()]),
            Op::Input => {
                if let Some(&i) = indices.get(&k) {
                    stack.push(boundary[i].1.abs());
                }
            }
        }
    }
    let mut named = BTreeMap::new();
    for (name, w) in &l.frame.signals {
        for (i, x) in w.iter().enumerate() {
            named.insert(format!("{name}[{i}]"), x.one);
            if w.len() == 1 {
                named.insert(name.clone(), x.one);
            }
        }
    }
    let mut lookup = BTreeMap::new();
    for (name, w) in &r.q {
        if let Some(label) = name.trim_start_matches('\\').strip_suffix(".Q") {
            let label = label.strip_suffix("_lopt_merged").unwrap_or(label);
            let (base, suffix) = label
                .split_once('[')
                .map_or((label, String::new()), |(b, r)| (b, format!("[{r}")));
            if let Some(short) = base
                .strip_suffix("_reg")
                .or_else(|| base.strip_suffix("_reg_rep"))
            {
                if let Some(&x) = named.get(&format!("{short}{suffix}")) {
                    lookup.insert(w[0].one, x);
                }
            }
        }
    }
    for rule in &p.rules.matchers {
        if let [op, from, to] = rule.as_slice() {
            if !op.ends_with("gold-match") {
                continue;
            }
            if let Some((&q, &v)) = boundary
                .iter()
                .find(|x| &x.3 == to)
                .and_then(|x| named.get(from).map(|n| (&x.0, n)))
            {
                lookup.insert(q, v);
            }
        }
    }
    let n_gold = l.q.values().map(Vec::len).sum::<usize>();
    let mut partners = std::collections::BTreeSet::new();
    let mut loose = vec![];
    for (q, d, init, id) in &boundary[n_gold..] {
        if !live[*q as usize] {
            continue;
        }
        let key = classes[*q as usize];
        let candidate = lookup
            .get(q)
            .and_then(|x| indices.get(&x.abs()))
            .filter(|&&i| i < n_gold && classes[boundary[i].0 as usize] == key);
        let rep = candidate.copied().or_else(|| {
            if key == 0 {
                return None;
            }
            let mut opts = boundary[..n_gold]
                .iter()
                .enumerate()
                .filter(|(_, x)| live[x.0 as usize] && classes[x.0 as usize] == key);
            let (i, _) = opts.next()?;
            opts.next().is_none().then_some(i)
        });
        if let Some(i) = rep {
            let (x, y, initial, _) = boundary[i];
            let sign = if *init == initial { 1 } else { -1 };
            links.insert(*q, x * sign);
            partners.insert(x);
            targets.push((id.clone(), *d, y * sign));
        } else {
            loose.push(id);
        }
    }
    let mut missing = vec![];
    for (q, d, init, id) in &boundary[..n_gold] {
        if !live[*q as usize] || partners.contains(q) {
            continue;
        }
        let key = classes[*q as usize];
        if key == 0 {
            let c = if *init { 1 } else { -1 };
            links.insert(*q, c);
            targets.push((id.clone(), *d, c));
        } else if let Some(&(x, y, c, _)) = boundary[..n_gold]
            .iter()
            .find(|x| partners.contains(&x.0) && classes[x.0 as usize] == key)
        {
            let sign = if c == *init { 1 } else { -1 };
            links.insert(*q, x * sign);
            targets.push((id.clone(), *d, y * sign));
        } else {
            missing.push(id);
        }
    }
    println!(
        "c independent bits gate={} gold={}",
        loose.len(),
        missing.len()
    );
    Relation {
        links,
        targets,
        indices,
        live,
    }
}

// Over-approximate the reachable control projection. Until the final
// UNSAT step the sampled and discovered set cannot be used as an assumption.
pub(crate) fn close_projection(
    f: &Logic,
    vars: Vec<Lit>,
    next: impl Fn(Lit) -> Lit,
    samples: &BTreeMap<Lit, Vec<u64>>,
    query: &mut Vec<Lit>,
    fixed: &[Vec<Lit>],
    deadline: std::time::Instant,
) -> Res<()> {
    let _measure = crate::profile::group("projection");
    println!("c projection control_bits={}", vars.len());
    if (1..=35).contains(&vars.len()) {
        let data: Vec<_> = vars.iter().map(|q| next(*q)).collect();
        let mut states = std::collections::BTreeSet::new();
        // Transpose the recorded lanes once per word. Avoid a tree lookup for
        // every bit of every lane. This is only a source of initial candidates.
        let history: Vec<_> = vars.iter().map(|q| &samples[q]).collect();
        for t in 0..history[0].len() {
            let mut lanes = [0u64; 64];
            for samples in &history {
                let column = samples[t];
                for (bit, lane) in lanes.iter_mut().enumerate() {
                    *lane = (*lane << 1) | ((column >> bit) & 1);
                }
            }
            states.extend(lanes);
        }
        println!("c projection observed={}", states.len());
        let initial = states.len();
        let mut frontier = Vec::new();
        for iteration in 0..1800 {
            if std::time::Instant::now() >= deadline {
                break;
            }
            let timer = crate::profile::group("project_build");
            let rows: Vec<_> = states.iter().copied().collect();
            let now = membership(f, &vars, &rows);
            let then = membership(f, &data, &rows);
            // Earlier projections may still have undiscovered successors.
            // The frontier is only for discovery. A full pass must close.
            let current = if frontier.is_empty() {
                now
            } else {
                membership(f, &vars, &frontier)
            };
            let mut discovered = vec![];
            let mut roots = query.clone();
            roots.extend([current, -then]);
            let (n, mut db) = f.with_projections(&roots, &data);
            db.extend_from_slice(fixed);
            let stop = deadline.min(std::time::Instant::now() + std::time::Duration::from_secs(4));
            let cone = f.replay_cone(
                roots
                    .iter()
                    .chain(&data)
                    .chain(fixed.iter().flatten())
                    .copied(),
            );
            drop(timer);
            let Some((found, active)) = crate::sat::successors(n, &db, &data, stop, |model| {
                Logic::replay_ops(cone.iter().copied(), model, &roots)?;
                if !fixed.iter().all(|c| c.iter().any(|&l| holds(model, l))) {
                    return Err("invalid control projection witness".into());
                }
                let post = data
                    .iter()
                    .fold(0u64, |s, &v| (s << 1) | u64::from(holds(model, v)));
                discovered.push(post);
                if !states.insert(post) {
                    return Err("projection inconsistent".into());
                }
                Ok(())
            })?
            else {
                println!("c projection open size={}", rows.len());
                break;
            };
            crate::profile::successor_batch(iteration, n, db.len(), found, active, cone.len());
            if found == 0 && !frontier.is_empty() {
                frontier.clear();
                continue;
            }
            discovered.sort_unstable();
            frontier = discovered;
            if found == 0 {
                println!(
                    "c projection closed={} additions={} batches={iteration}",
                    rows.len(),
                    rows.len() - initial
                );
                query.push(now);
                break;
            }
        }
    }
    Ok(())
}

fn session(f: &Logic, guards: &[Lit], targets: &[Lit], fixed: &[Vec<Lit>]) -> crate::sat::Session {
    crate::sat::Projection::circuit(&f.operations(), guards, targets, fixed, false).session()
}

// A round uses one snapshot of the candidate relation. Removing a hypothesis
// weakens the next round, so no lemma or query verdict crosses that boundary.
fn control_closure(
    ops: &[Op],
    workers: usize,
    guards: &[Lit],
    clauses: &[(Lit, Lit, Lit)],
    deadline: std::time::Instant,
) -> Res<Vec<bool>> {
    use crate::sat::Answer;
    let mut invalid = vec![false; clauses.len()];
    for round in 1..=clauses.len() + 1 {
        let _round = crate::profile::group("control_round");
        let mut active = Vec::with_capacity(clauses.len());
        for (i, &(x, y, bad)) in clauses.iter().enumerate() {
            if invalid[i] {
                continue;
            }
            active.push((i, x, y, bad));
        }
        let replay = Logic::replay_plan(
            ops,
            active
                .iter()
                .flat_map(|&(_, x, y, bad)| [x, y, bad])
                .chain(guards.iter().copied()),
        );
        // Workers can share counterexamples but not learned clauses. The
        // hypotheses in db remain frozen until every worker has joined.
        use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
        let rejected: Vec<_> = invalid.iter().copied().map(AtomicBool::new).collect();
        let cursor = AtomicUsize::new(0);
        let mut seen = vec![false; 2 * ops.len()];
        let key = |x: Lit| 2 * x.unsigned_abs() as usize + usize::from(x < 0);
        let mut candidates: Vec<_> = active
            .iter()
            .filter_map(|&(i, _, _, bad)| {
                (bad != -1 && !std::mem::replace(&mut seen[key(bad)], true)).then(|| {
                    let pair = if bad > 1 {
                        match ops[bad as usize] {
                            Op::And(x, y) => [x, y],
                            _ => [bad, bad],
                        }
                    } else {
                        [bad, bad]
                    };
                    (i, bad, pair)
                })
            })
            .collect();
        // Only encode factors that will actually be queried. An AND
        // output still needed inside another cone is included by traversal.
        // Keep the complete original roots for independent model replay.
        let pins: Vec<_> = candidates.iter().flat_map(|c| c.2).collect();
        let pairs = active.iter().map(|&(_, x, y, _)| [-x, -y]);
        let shared = crate::sat::Projection::with_rows(ops, guards, &pins, pairs, false);
        // A positive AND target is equivalent to two unit assumptions.
        // Put its most frequent factor first, retaining the corresponding
        // propagated level across neighbouring targets.
        let mut counts = vec![0usize; seen.len()];
        for (_, _, pair) in &candidates {
            for &factor in pair {
                counts[key(factor)] += 1;
            }
        }
        for (_, _, pair) in &mut candidates {
            if counts[key(pair[1])] > counts[key(pair[0])] {
                pair.swap(0, 1);
            }
        }
        // Group both factors deterministically so neighbouring queries
        // can reuse prefix propagation and start from similar models.
        candidates.sort_by_key(|t| t.2);
        let threads = workers.clamp(1, 8).min(candidates.len().div_ceil(256));
        std::thread::scope(|scope| -> Res<()> {
            let mut tasks = vec![];
            for _ in 0..threads {
                tasks.push(scope.spawn(|| -> Res<()> {
                    let mut current = shared.session();
                    let mut model = Vec::new();
                    loop {
                        let from = cursor.fetch_add(32, Ordering::Relaxed);
                        if from >= candidates.len() {
                            break;
                        }
                        for &(i, bad, pair) in &candidates[from..candidates.len().min(from + 32)] {
                            if rejected[i].load(Ordering::Relaxed) {
                                continue;
                            }
                            let stop = deadline.min(
                                std::time::Instant::now() + std::time::Duration::from_millis(200),
                            );

                            match current.ask(
                                if pair[0] == pair[1] {
                                    &pair[..1]
                                } else {
                                    &pair
                                },
                                stop,
                            )? {
                                Answer::Unsat => continue,
                                Answer::Open => {
                                    for &(j, _, _, root) in &active {
                                        if root == bad {
                                            rejected[j].store(true, Ordering::Relaxed);
                                        }
                                    }
                                }
                                Answer::Sat(m) => {
                                    current.expand_into(&m, &mut model);
                                    Logic::replay_ops(replay.iter().copied(), &mut model, &[bad])?;
                                    if !guards.iter().all(|&v| holds(&model, v))
                                        || active.iter().any(|&(_, x, y, _)| {
                                            holds(&model, x) && holds(&model, y)
                                        })
                                    {
                                        return Err(
                                            "control model violates fixed assumptions".into()
                                        );
                                    }
                                    // Only branch preferences survive here. The
                                    // session and its hypotheses are round-local.
                                    current.prefer(&m);
                                    // Check every frozen premise above, including
                                    // those rejected concurrently. Only publish a
                                    // new rejection when its root is true.
                                    for &(j, _, _, root) in &active {
                                        if holds(&model, root)
                                            && !rejected[j].load(Ordering::Relaxed)
                                        {
                                            rejected[j].store(true, Ordering::Relaxed);
                                        }
                                    }
                                }
                            }
                        }
                    }

                    Ok(())
                }));
            }
            for task in tasks {
                task.join().map_err(|_| "control worker failed")??;
            }
            Ok(())
        })?;
        let mut changed = false;
        for (old, flag) in invalid.iter_mut().zip(rejected) {
            let new = flag.into_inner();
            changed |= *old != new;
            *old = new;
        }
        let removed = invalid.iter().filter(|&&x| x).count();
        println!(
            "c induction round {round} active={} removed={removed}",
            clauses.len() - removed
        );
        if !changed {
            break;
        }
        if std::time::Instant::now() >= deadline {
            break;
        }
    }
    Ok(invalid)
}

// Divide independent cones across workers. Each worker gets one immutable
// CNF for its paths. Confirmed invariants can strengthen later paths in
// that worker, but never become assumptions for a concurrent proof.
fn check_paths(
    f: &Logic,
    guards: &[Lit],
    fixed: &[Vec<Lit>],
    paths: &[(Lit, Vec<Lit>)],
    (partitions, workers): (usize, usize),
    deadline: std::time::Instant,
    limit: std::time::Duration,
    strengthen: bool,
) -> Res<std::collections::BTreeSet<Lit>> {
    if paths.is_empty() {
        return Ok(Default::default());
    }
    let _measure = crate::profile::group(if strengthen {
        "strengthen"
    } else {
        "check_goals"
    });
    let size = paths.len().div_ceil(partitions.max(1));
    let groups = paths.len().div_ceil(size);
    let lanes = workers.clamp(1, 8).min(groups);
    let paired = 2 * lanes <= workers;
    let graph = f.operations();
    let ops = &*graph;
    // Logical cone size should not grow just because fewer threads are
    // available. Each partition gets its own proof database.
    let check = |part: &[(Lit, Vec<Lit>)]| -> Res<Vec<Lit>> {
        let pins: Vec<_> = part.iter().flat_map(|(_, p)| p.iter().copied()).collect();
        let permanent = !strengthen && part.len() == 1;
        let projection = crate::sat::Projection::circuit(ops, guards, &pins, fixed, permanent);
        if permanent {
            let mut single = crate::sat::Session::terminal(projection, paired);
            single.prefer_positive();
            let stop = deadline.min(std::time::Instant::now() + limit);
            return Ok(
                if matches!(single.ask(&[], stop)?, crate::sat::Answer::Unsat) {
                    vec![part[0].0]
                } else {
                    vec![]
                },
            );
        }
        let mut ctx = crate::sat::Session::terminal(projection, paired);
        let mut proven = vec![];
        let mut units = vec![];
        let mut witnesses: std::collections::VecDeque<Vec<bool>> =
            std::collections::VecDeque::new();
        for (id, path) in part {
            let mark = units.len();
            units.extend_from_slice(path);
            let stop = deadline.min(std::time::Instant::now() + limit);
            if witnesses.iter().rev().any(|m| ctx.covers(m, &units)) {
                crate::profile::reused_model();
                units.truncate(mark);
                continue;
            }
            let result = ctx.ask(&units, stop)?;
            if let crate::sat::Answer::Sat(model) = result {
                if strengthen {
                    ctx.prefer(&model);
                }
                if witnesses.len() >= 32 {
                    witnesses.pop_front();
                }
                witnesses.push_back(model);
                units.truncate(mark);
                continue;
            }
            units.truncate(mark);
            if matches!(result, crate::sat::Answer::Unsat) {
                proven.push(*id);
                if strengthen {
                    units.push(-*id);
                }
            }
        }
        Ok(proven)
    };
    let mut known = std::collections::BTreeSet::new();
    if lanes == 1 {
        for part in paths.chunks(size) {
            known.extend(check(part)?);
        }
        return Ok(known);
    }
    let cursor = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| -> Res<_> {
        let mut tasks = Vec::new();
        for _ in 0..lanes {
            tasks.push(scope.spawn(|| -> Res<Vec<Lit>> {
                let mut result = Vec::new();
                loop {
                    let from = cursor.fetch_add(size, std::sync::atomic::Ordering::Relaxed);
                    if from >= paths.len() {
                        break;
                    }
                    result.extend(check(&paths[from..(from + size).min(paths.len())])?);
                }
                Ok(result)
            }));
        }
        for task in tasks {
            known.extend(task.join().map_err(|_| "assumption worker failed")??);
        }
        Ok(known)
    })
}

// Every unresolved step is checked from the concrete writeback state up
// to the depth where the corresponding arbitrary-start step is proved.
fn temporal(
    f: &Logic,
    depth_limit: usize,
    jobs: usize,
    mut rest: Vec<(&str, Lit)>,
    mut query: Vec<Lit>,
    extra: Vec<Lit>,
    fixed: &[Vec<Lit>],
    base: &[Lit],
    pre: &[Lit],
    deadline: std::time::Instant,
) -> Res<bool> {
    let circuit = f.operations().to_vec();
    let _measure = crate::profile::group("temporal");
    // Follow state-to-next arcs to a fixed point. Signals outside that
    // transitive cone cannot affect any base, step or strengthening query.
    let mut stack: Vec<_> = rest
        .iter()
        .map(|r| r.1)
        .chain(extra.iter().copied())
        .collect();
    let mut live = vec![false; circuit.len()];
    while let Some(v) = stack.pop() {
        let i = v.unsigned_abs() as usize;
        if i <= 1 || std::mem::replace(&mut live[i], true) {
            continue;
        }
        match circuit[i] {
            Op::And(a, b) | Op::Parity(a, b) => stack.extend([a, b]),
            Op::Input => {
                for map in [base, pre] {
                    if let Some(&d) = map.get(i).filter(|&&v| v != 0) {
                        stack.push(d);
                    }
                }
            }
        }
    }
    let plan: Vec<_> = circuit
        .iter()
        .copied()
        .enumerate()
        .filter(|(i, _)| live[*i])
        .collect();
    let mut steps = FrameMap::new(&circuit);
    let mut first = FrameMap::new(&circuit);
    first.advance(f, &plan, base);
    // Try strengthening the control induction with clauses found in
    // failed steps. Prove each over the base and under its own history.
    let mut step_checks = vec![];
    let mut learned = std::collections::BTreeSet::new();
    let mut viable = extra;

    // Support is a property of the original graph. Reuse it between
    // candidate selection and the endpoint-specific induction prefix.
    let supports: BTreeMap<_, _> = rest
        .iter()
        .map(|&(_, root)| (root, f.support(&vec![crate::logic::Bit::bool(root)])))
        .collect();
    let mut frames = vec![steps.image.clone()];
    println!("c strengthening candidates={}", viable.len());
    for depth in 1..=depth_limit {
        let from = |row: &[Lit], lit: Lit| row[lit.unsigned_abs() as usize] * lit.signum();
        let t0 = crate::profile::group("base_goals");
        for (_, bad) in &rest {
            let initial = from(&first.image, *bad);
            if initial != -1
                && !matches!(
                    crate::equiv::test(f, &[initial], Some(deadline))?,
                    crate::sat::Verdict::Refuted(_)
                )
            {
                println!("UNKNOWN base at {depth}");
                return Ok(false);
            }
        }
        drop(t0);
        let t = crate::profile::group("unroll");
        steps.advance(f, &plan, pre);
        first.advance(f, &plan, pre);
        drop(t);
        if depth <= 2 {
            let mut again = vec![];
            let limit = std::time::Duration::from_millis(120);
            // A single immutable circuit per depth. Each rule's history is a
            // temporary assumption. Only established invariants join the prefix.
            let mut assumptions = Vec::new();

            let tested = crate::profile::group("initial_candidates");
            // Later hypotheses are optional. Try only exclusions whose
            // leaves can affect a remaining target.
            let mut interest = std::collections::BTreeSet::new();
            if depth > 1 {
                for (_, goal) in &rest {
                    interest.extend(supports[goal].iter().copied());
                }
            }
            let old_len = viable.len();
            for &rule in &viable {
                if depth > 1 {
                    let in_scope = match f.node(rule.abs()) {
                        Op::And(a, b)
                            if matches!(f.node(a.abs()), Op::Input)
                                && matches!(f.node(b.abs()), Op::Input) =>
                        {
                            [a, b]
                                .iter()
                                .all(|x| x.abs() <= 1 || interest.contains(&x.abs()))
                        }
                        _ => f
                            .support(&vec![crate::logic::Bit::bool(rule)])
                            .is_subset(&interest),
                    };
                    if !in_scope {
                        continue;
                    }
                }
                let initial = from(&first.image, rule);
                if initial != -1
                    && !matches!(
                        crate::equiv::test(f, &[initial], Some(deadline))?,
                        crate::sat::Verdict::Refuted(_)
                    )
                {
                    continue;
                }
                let mut path: Vec<_> = frames.iter().map(|row| -from(row, rule)).collect();
                let goal = from(&steps.image, rule);
                if goal > 1 {
                    if let Op::And(a, b) = f.node(goal) {
                        path.splice(0..0, [a, b]);
                    } else {
                        path.insert(0, goal);
                    }
                } else {
                    path.insert(0, goal);
                }

                assumptions.push((rule, path));
            }
            println!(
                "c considered {} of {} for {} goals",
                assumptions.len(),
                old_len,
                rest.len()
            );
            drop(tested);
            assumptions.sort_by_key(|(_, path)| path[0]);
            let passed = check_paths(
                f,
                &query,
                fixed,
                &assumptions,
                (jobs, jobs),
                deadline,
                limit,
                true,
            )?;
            for (rule, _) in assumptions {
                if passed.contains(&rule) {
                    if learned.insert(rule) {
                        query.push(-rule);
                    }
                } else {
                    again.push(rule);
                }
            }
            viable = again;
            println!(
                "c strengthening depth {depth} learned={} pending={}",
                learned.len(),
                viable.len()
            );
        }
        frames.push(steps.image.clone());

        step_checks.clear();
        let mut remaining = vec![];
        let mut pins: Vec<_> = rest
            .iter()
            .map(|&(_, root)| from(&steps.image, root))
            .collect();
        for row in &frames[1..] {
            pins.extend(learned.iter().map(|&r| from(row, r)));
        }
        let build = crate::profile::group("final_build");
        let mut checks = vec![];
        for &(name, root) in &rest {
            let bad = from(&steps.image, root);
            if bad == -1 {
                continue;
            }
            let mut induction = vec![];
            let support = &supports[&root];
            for row in &frames[1..] {
                for &rule in &learned {
                    if let Op::And(a, b) = f.node(rule.abs()) {
                        if support.contains(&a.abs()) && support.contains(&b.abs()) {
                            induction.push(-from(row, rule));
                        }
                    }
                }
            }
            checks.push((name, root, induction, bad));
        }
        // Merge goals only if they survived the first pass and have
        // identical hypotheses. Keep the individual fallback in source order.
        let joint = if depth > 1 && checks.len() > 1 && checks.iter().all(|x| x.2 == checks[0].2) {
            // A balanced OR avoids a long propagation chain across bits.
            let parallel = jobs.clamp(1, 8).min((checks.len() / 5).max(1));
            let mut groups = vec![];
            for part in checks.chunks(checks.len().div_ceil(parallel)) {
                let mut layer: Vec<_> = part.iter().rev().map(|x| x.3).collect();
                while layer.len() > 1 {
                    layer = layer
                        .chunks(2)
                        .map(|part| {
                            if part.len() == 1 {
                                part[0]
                            } else {
                                f.or(part[0], part[1])
                            }
                        })
                        .collect();
                }
                let any = layer[0];
                groups.push((any, vec![any]));
            }
            Some(groups)
        } else {
            None
        };
        // A literal may be made permanent for this depth only if every
        // endpoint already requires it. Never share across depths.
        let mut basis = query.clone();
        if let Some(first) = checks.first() {
            let shared: std::collections::BTreeSet<_> = first
                .2
                .iter()
                .copied()
                .filter(|l| checks[1..].iter().all(|item| item.2.contains(l)))
                .collect();
            if !shared.is_empty() {
                basis.extend(shared.iter().copied());
                for entry in &mut checks {
                    entry.2.retain(|l| !shared.contains(l));
                }
            }
        }
        drop(build);
        if let Some(groups) = joint {
            let _joint = crate::profile::group("final_solve");
            let proved = check_paths(
                f,
                &basis,
                fixed,
                &groups,
                (jobs, jobs),
                deadline,
                std::time::Duration::from_millis(200),
                false,
            )?;
            if groups.iter().all(|(goal, _)| proved.contains(goal)) {
                println!("c depth={} open=0 []", depth + 1);
                return Ok(true);
            }
        }
        let build = crate::profile::group("final_build");
        // Many output lanes can share the same missing invariant. At
        // depth one prove the narrower controls first, leaving the wide
        // group in rest for its next base check and the deeper step.
        let mut widths = BTreeMap::new();
        if depth == 1 && depth_limit > 1 && checks.len() >= 12 {
            for (name, _, _, _) in &checks {
                *widths
                    .entry(name.split('[').next().unwrap())
                    .or_insert(0usize) += 1;
            }
        }
        let postpone = widths.values().any(|&n| n >= 12) && widths.values().any(|&n| n < 12);
        if depth == 1 && (jobs > 1 || postpone) && checks.len() >= 12 {
            // A partition has a private proof state. The unproved endpoints
            // keep their original order for the next concrete base.
            let paths: Vec<_> = (0..jobs.min(3))
                .flat_map(|i| checks.iter().skip(i).step_by(jobs.min(3)))
                .filter(|(name, _, _, _)| !postpone || widths[name.split('[').next().unwrap()] < 12)
                .map(|(_, root, hyp, bad)| {
                    let mut path = hyp.clone();
                    match f.node(bad.abs()) {
                        Op::And(a, b) if *bad > 1 => path.extend([a, b]),
                        _ => path.push(*bad),
                    }
                    (*root, path)
                })
                .collect();
            drop(build);
            if postpone {
                println!(
                    "c deferred lanes={} to next base and step",
                    checks.len() - paths.len()
                );
            }
            let _timer = crate::profile::group("final_solve");
            let proved = check_paths(
                f,
                &basis,
                fixed,
                &paths,
                (if postpone { jobs } else { jobs.min(3) }, jobs),
                deadline,
                std::time::Duration::from_millis(1200),
                false,
            )?;
            rest = checks
                .into_iter()
                .filter(|(_, root, _, _)| !proved.contains(root))
                .map(|(name, root, _, _)| (name, root))
                .collect();
            println!("c depth={} open={} []", depth + 1, rest.len());
            if rest.is_empty() {
                return Ok(true);
            }
            continue;
        }
        let mut final_step = session(f, &basis, &pins, fixed);
        drop(build);
        let solve = crate::profile::group("final_solve");
        // A SAT model for one unresolved endpoint is valid for another
        // only if it also satisfies the latter's full set of hypotheses.
        let mut prior = std::collections::VecDeque::<Vec<bool>>::new();
        for (name, root, mut induction, bad) in checks {
            if bad > 1 {
                if let Op::And(a, b) = f.node(bad) {
                    induction.extend([a, b]);
                } else {
                    induction.push(bad);
                }
            } else {
                induction.push(bad);
            }
            let stop =
                deadline.min(std::time::Instant::now() + std::time::Duration::from_millis(1200));
            let open = if prior.iter().rev().any(|m| final_step.covers(m, &induction)) {
                crate::profile::reused_model();
                false
            } else {
                match final_step.ask(&induction, stop)? {
                    crate::sat::Answer::Unsat => continue,
                    crate::sat::Answer::Open => true,
                    crate::sat::Answer::Sat(model) => {
                        if prior.len() == 32 {
                            prior.pop_front();
                        }
                        prior.push_back(model);
                        false
                    }
                }
            };
            remaining.push((name, root));
            step_checks.push((name, open));
        }
        println!(
            "c depth={} open={} {:?}",
            depth + 1,
            remaining.len(),
            &step_checks[..step_checks.len().min(4)]
        );
        drop(solve);
        rest = remaining;
        if rest.is_empty() {
            break;
        }
    }
    Ok(rest.is_empty())
}

/// Bit i reports whether the corresponding polarity pair was ever
/// observed. Fold whole words before doing any scalar nonzero tests.
pub(crate) fn observations(a: &[u64], b: &[u64]) -> u8 {
    assert_eq!(a.len(), b.len());
    let mut seen = 0;
    for (aa, bb) in a.chunks(128).zip(b.chunks(128)) {
        let mut masks = [0; 4];
        for (&x, &y) in aa.iter().zip(bb) {
            masks[0] |= x & y;
            masks[1] |= x & !y;
            masks[2] |= !x & y;
            masks[3] |= !x & !y;
        }
        seen |= u8::from(masks[0] != 0)
            | u8::from(masks[1] != 0) << 1
            | u8::from(masks[2] != 0) << 2
            | u8::from(masks[3] != 0) << 3;
        if seen == 15 {
            break;
        }
    }
    seen
}

fn check(f: &Logic, p: &Plan, a: &Design, pins: &Signals, l: &Machine, r: &Machine) -> Res<bool> {
    let _flow = crate::profile::group("processor_check");
    let stage_timer = crate::profile::group("state_setup");
    let (ops, _) = f.snapshot();
    let mut boundary = vec![];
    for m in [l, r] {
        for (id, w) in &m.q {
            for (i, b) in w.iter().enumerate() {
                boundary.push((
                    b.one,
                    m.frame.next[id][i].one,
                    m.init[id][i] == ONE,
                    format!("{id}[{i}]"),
                ));
            }
        }
    }
    drop(stage_timer);
    let Some(Samples {
        samples,
        hot,
        classes,
    }) = simulate(f, p, a, pins, l, r, &ops, &boundary)?
    else {
        return Ok(false);
    };
    let prep = crate::profile::group("relation_setup");
    let Relation {
        links,
        targets,
        indices,
        live,
    } = correspondence(p, a, l, r, &ops, &boundary, &classes);
    let table = f.resolve(&links)?;
    let at = |v: Lit| table[v.unsigned_abs() as usize] * v.signum();
    // Candidate forbidden pairs of control literals. The first sample
    // includes power-up. Every remaining exclusion also needs a step proof.
    let mut clauses = vec![];
    let mut unique = std::collections::BTreeSet::new();
    let keys: Vec<_> = samples
        .keys()
        .copied()
        .filter(|&x| live[x as usize] && at(x).abs() > 1)
        .collect();
    for (k, &x) in keys.iter().enumerate() {
        for &y in &keys[..k] {
            if at(x).abs() == at(y).abs() {
                continue;
            }
            let seen = observations(&samples[&x], &samples[&y]);
            for (i, (s, t)) in [(1, 1), (1, -1), (-1, 1), (-1, -1)].into_iter().enumerate() {
                if seen & (1 << i) != 0 {
                    continue;
                }
                let (u, v) = (s * at(x), t * at(y));
                if !unique.insert((u, v)) {
                    continue;
                }
                let bad = f.and(
                    s * at(boundary[indices[&x]].1),
                    t * at(boundary[indices[&y]].1),
                );
                clauses.push((u, v, bad));
            }
        }
    }
    let mut guards = vec![];
    let mut post_checks = vec![];
    let flags: std::collections::BTreeSet<_> = hot
        .iter()
        .flat_map(|(_, w)| w.iter().map(|b| b.one))
        .collect();
    for (id, w) in hot {
        println!("c onehot candidate {id}");
        let onehot = |bits: &crate::logic::Word| {
            let mut single = -1;
            let mut multi = -1;
            for b in bits {
                let x = at(b.one);
                multi = f.or(multi, f.and(single, x));
                single = f.or(single, x);
            }
            f.and(single, -multi)
        };
        guards.push(onehot(w));
        let post = onehot(&l.frame.next[id]);
        post_checks.push((format!("onehot.{id}"), -post));
    }
    let mut goals = vec![];
    let mut distinct = std::collections::BTreeSet::new();
    for (name, x, y) in targets {
        let bad = f.xor(at(x), at(y));
        if bad != -1 && distinct.insert(bad) {
            goals.push((name, bad));
        }
    }
    goals.extend(post_checks);
    println!(
        "c candidate relations={} goals={}",
        links.len(),
        goals.len()
    );
    let deadline = p
        .deadline
        .unwrap_or_else(|| std::time::Instant::now() + std::time::Duration::from_secs(90));
    drop(prep);
    let combined = crate::profile::group("cone_control");
    let sweep = || {
        let _timer = crate::profile::group("simplification");
        crate::sweep::reduce(f, &goals.iter().map(|g| g.1).collect::<Vec<_>>(), deadline)
    };
    let workers = p.rules.workers;
    let mut pending = BTreeMap::new();
    let mut query = guards;
    println!("c control pairs={}", clauses.len());
    // The two jobs depend only on the original graph. Sweeping can append
    // gates, so give the control workers an immutable prefix and reserve
    // one worker for sweeping. Neither result is assumed by the other.
    let (map, invalid) = if workers >= 3 && clauses.len() >= 1024 {
        let graph = f.operations().to_vec();
        std::thread::scope(|scope| -> Res<_> {
            let t =
                scope.spawn(|| control_closure(&graph, workers - 1, &query, &clauses, deadline));
            let map = sweep()?;
            Ok((map, t.join().map_err(|_| "control closure thread failed")??))
        })?
    } else {
        let map = sweep()?;
        let invalid = control_closure(&f.operations(), workers, &query, &clauses, deadline)?;
        (map, invalid)
    };
    drop(combined);
    if std::time::Instant::now() >= deadline {
        println!("UNKNOWN control budget");
        return Ok(false);
    }
    let fixed: Vec<Vec<Lit>> = clauses
        .iter()
        .enumerate()
        .filter_map(|(i, &(x, y, _))| (!invalid[i]).then(|| vec![-x, -y]))
        .collect();
    let mut proved;
    let mut seed = std::collections::BTreeSet::new();
    let mut patterns = std::collections::BTreeSet::new();
    {
        let _round = crate::profile::group("control_goals");
        let mut inputs: Vec<_> = goals
            .iter()
            .map(|(_, v)| map[v.unsigned_abs() as usize] * v.signum())
            .filter(|&v| v != -1)
            .map(|r| (r, vec![r]))
            .collect();
        // Balance independent bus lanes across workers, while
        // retaining nearby gate IDs within each local projection.
        let width = if p.rules.workers == 1 { 10 } else { 16 };
        let bucket = inputs.len().div_ceil(width).clamp(1, 64);
        inputs.sort_by_key(|(v, _)| v.unsigned_abs());
        inputs.dedup_by_key(|(v, _)| *v);
        let inputs: Vec<_> = (0..bucket)
            .flat_map(|i| {
                inputs
                    .chunks(width)
                    .skip(i)
                    .step_by(bucket)
                    .flatten()
                    .cloned()
            })
            .collect();
        proved = check_paths(
            f,
            &query,
            &fixed,
            &inputs,
            (bucket, p.rules.workers),
            deadline,
            std::time::Duration::from_millis(200),
            false,
        )?;
        // Witnesses must still be rebuilt on each original cone. Keep
        // result order fixed so thread scheduling cannot change predicates.
        let unresolved: Vec<_> = goals
            .iter()
            .filter_map(|(id, v)| {
                let root = map[v.unsigned_abs() as usize] * v.signum();
                (root != -1 && !proved.contains(&root)).then_some((id, root))
            })
            .collect();
        enum Witness {
            Proved,
            Open,
            Active(Vec<Lit>),
        }
        let graph = f.operations();
        let ops = &*graph;
        let slice = unresolved
            .len()
            .max(1)
            .div_ceil(p.rules.workers.clamp(1, 8));
        let base = &query;
        let common = &fixed;
        let observed: Vec<_> = keys.iter().map(|&x| (x, at(x))).collect();
        let remapped = &observed;
        let answers = std::thread::scope(|scope| -> Res<Vec<_>> {
            let tasks: Vec<_> = unresolved
                .chunks(slice)
                .map(|chunk| {
                    scope.spawn(move || -> Res<Vec<_>> {
                        let mut guards = base.clone();
                        let mut model = Vec::new();
                        let mut answers = vec![];
                        for &(_, root) in chunk {
                            guards.push(root);
                            // Rebuild the individual cone to obtain a model independent
                            // of the earlier grouped queries and their temporary pins.
                            let projection =
                                crate::sat::Projection::circuit(ops, &guards, &[], common, false);
                            let mut ctx = projection.session();
                            let stop = deadline.min(
                                std::time::Instant::now() + std::time::Duration::from_millis(200),
                            );
                            let trial = match ctx.ask(&[], stop)? {
                                crate::sat::Answer::Unsat => Witness::Proved,
                                crate::sat::Answer::Open => Witness::Open,
                                crate::sat::Answer::Sat(local) => {
                                    ctx.expand_into(&local, &mut model);
                                    let valid =
                                        |row: &[Lit]| row.iter().any(|&lit| holds(&model, lit));
                                    let mut exact = true;
                                    Logic::emit_cnf(
                                        ops,
                                        &guards,
                                        &[],
                                        &Default::default(),
                                        |row| exact &= valid(row),
                                    );
                                    if !exact || !common.iter().all(|row| valid(row)) {
                                        return Err("control witness failed replay".into());
                                    }
                                    Witness::Active(
                                        remapped
                                            .iter()
                                            .filter_map(|&(x, l)| holds(&model, l).then_some(x))
                                            .collect(),
                                    )
                                }
                            };
                            guards.pop();
                            answers.push(trial);
                        }
                        Ok(answers)
                    })
                })
                .collect();
            let mut answers = vec![];
            for h in tasks {
                answers.extend(h.join().map_err(|_| "witness worker failed")??);
            }
            Ok(answers)
        })?;
        drop(graph);
        for ((id, root), answer) in unresolved.into_iter().zip(answers) {
            let name = id.as_str();
            if matches!(answer, Witness::Proved) {
                proved.insert(root);
                continue;
            }
            let group = name.split('[').next().unwrap();
            let mode = if let Witness::Active(on) = answer {
                if let Some((q, _, _, _)) = boundary.iter().find(|x| x.3 == name) {
                    if links.get(q).is_some_and(|v| flags.contains(&v.abs())) {
                        seed.extend(on.iter().copied().filter(|v| at(*v) == *v));
                    }
                }
                for (j, &y) in on.iter().enumerate() {
                    for (i, &x) in on[..j].iter().enumerate() {
                        let both = samples[&x].iter().zip(&samples[&y]).map(|(a, b)| a & b);
                        if both.clone().all(|w| w == 0) {
                            patterns.insert(vec![at(x), at(y)]);
                        }
                        for &z in &on[..i] {
                            if both.clone().zip(&samples[&z]).all(|(w, v)| w & v == 0) {
                                patterns.insert(vec![at(z), at(x), at(y)]);
                            }
                        }
                    }
                }

                "sat"
            } else {
                "open"
            };
            *pending.entry((mode, group)).or_insert(0usize) += 1;
        }
    }
    if !pending.is_empty() {
        let rest: Vec<_> = goals
            .iter()
            .filter_map(|(id, v)| {
                let root = map[v.unsigned_abs() as usize] * v.signum();
                (root != -1 && !proved.contains(&root)).then_some((id.as_str(), root))
            })
            .collect();
        let stage_timer = crate::profile::group("control_candidates");
        // A zero slot is an unconstrained input, never the literal false.
        let slots = boundary.iter().map(|t| t.0 as usize).max().unwrap_or(0) + 1;
        let mut pre = vec![0; slots];
        let mut base = vec![0; slots];
        for &(q, d, init, _) in &boundary {
            pre[q as usize] = at(d);
            base[q as usize] = if init { 1 } else { -1 };
        }
        // Include unresolved exclusions whose endpoints are single-bit
        // controls or one-hot state bits. A stale decode or a stored flag
        // can require more than one frame for its invariant to close.
        let controls: std::collections::BTreeSet<_> =
            l.q.values()
                .filter(|w| w.len() == 1)
                .map(|w| w[0].one)
                .chain(flags.iter().copied())
                .collect();
        let interest: std::collections::BTreeSet<_> = patterns
            .iter()
            .filter(|v| v.len() == 3)
            .flatten()
            .copied()
            .filter(|x| controls.contains(x))
            .collect();
        for (i, &rejected) in invalid.iter().enumerate() {
            if !rejected {
                continue;
            }
            let (x, y, _) = clauses[i];
            if x > 0
                && y > 0
                && controls.contains(&x)
                && controls.contains(&y)
                && (interest.contains(&x) || interest.contains(&y))
            {
                patterns.insert(vec![x, y]);
            }
        }
        for (&x, history) in &samples {
            if !controls.contains(&x) || !interest.contains(&x) || x != at(x) {
                continue;
            }
            for (&y, other) in samples.range(..x) {
                if !controls.contains(&y) || !interest.contains(&y) || y != at(y) {
                    continue;
                }
                if !history.iter().zip(other).any(|(a, b)| a & b != 0) {
                    continue;
                }
                for &z in &controls {
                    if z == x || z == y || at(z) != z || !live[z as usize] {
                        continue;
                    }
                    if history
                        .iter()
                        .zip(other)
                        .zip(&samples[&z])
                        .all(|((a, b), c)| a & b & c == 0)
                        && history.iter().zip(&samples[&z]).any(|(a, c)| a & c != 0)
                        && other.iter().zip(&samples[&z]).any(|(b, c)| b & c != 0)
                    {
                        let mut tuple = vec![x, y, z];
                        tuple.sort_unstable();
                        patterns.insert(tuple);
                    }
                }
            }
        }
        let next = |x: Lit| at(boundary[indices[&x]].1);
        let depends = |x: Lit| {
            let mut vars = f.support(&vec![crate::logic::Bit::bool(next(x))]);
            vars.remove(&x);
            vars
        };
        let mut focus = flags.clone();
        for &x in &seed {
            if flags.contains(&x) || !controls.contains(&x) {
                continue;
            }
            focus.insert(x);
            let deps = depends(x);
            focus.extend(
                controls
                    .intersection(&deps)
                    .copied()
                    .filter(|v| at(*v) == *v),
            );
        }
        let vars: Vec<_> = focus.into_iter().filter(|v| at(*v) == *v).collect();
        drop(stage_timer);
        close_projection(f, vars, next, &samples, &mut query, &fixed, deadline)?;
        let extra: Vec<_> = patterns
            .into_iter()
            .filter(|row| {
                // Recheck initiation after substitution, independently of simulation.
                row.iter().any(|v| {
                    base.get(v.unsigned_abs() as usize)
                        .is_some_and(|k| *k * v.signum() == -1)
                })
            })
            .map(|row| f.all(row))
            .collect();
        if !temporal(
            f,
            p.eqy_depth.unwrap_or(1),
            p.rules.workers,
            rest,
            query,
            extra,
            &fixed,
            &base,
            &pre,
            deadline,
        )? {
            println!("UNKNOWN state relation {pending:?}");
            return Ok(false);
        }
    }
    println!(
        "s INDUCTIVE bit_relations={} outputs={}",
        links.len(),
        a.outputs.len()
    );
    Ok(true)
}

struct FrameMap {
    image: Vec<Lit>,
}
impl FrameMap {
    fn new(ops: &[Op]) -> Self {
        let image: Vec<_> = (0..ops.len() as Lit).collect();
        Self { image }
    }
    fn advance(&mut self, f: &Logic, plan: &[(usize, Op)], data: &[Lit]) {
        let mut next = vec![0; self.image.len()];
        next[1] = 1;
        for &(i, op) in plan {
            let at = |l: Lit| next[l.unsigned_abs() as usize] * l.signum();
            next[i] = match op {
                Op::Input => {
                    if let Some(d) = data.get(i).filter(|&&v| v != 0) {
                        self.image[d.unsigned_abs() as usize] * d.signum()
                    } else {
                        f.input_lit()
                    }
                }
                Op::And(x, y) => f.and(at(x), at(y)),
                Op::Parity(x, y) => f.xor(at(x), at(y)),
            };
        }
        self.image = next;
    }
}

fn membership(f: &Logic, bits: &[Lit], values: &[u64]) -> Lit {
    if values.is_empty() {
        return -1;
    }
    if bits.is_empty() {
        return 1;
    }
    let mark = 1u64 << (bits.len() - 1);
    let split = values.partition_point(|v| v & mark == 0);
    let lo = membership(f, &bits[1..], &values[..split]);
    let hi = membership(f, &bits[1..], &values[split..]);
    if lo == hi {
        lo
    } else {
        f.or(f.and(-bits[0], lo), f.and(bits[0], hi))
    }
}

// Derive a permutation from reset trajectories, then prove it on *arbitrary*
// common state. The reset trace is a proposal only, never an assumption.
pub fn reset_equivalence(p: &Plan, f: &Logic, a: &Design, b: &Design) -> Res<bool> {
    let (reset, active) = a
        .asynchronous
        .as_ref()
        .ok_or("missing asynchronous reset")?;
    if a.inputs != b.inputs
        || a.outputs != b.outputs
        || a.edge != b.edge
        || a.asynchronous != b.asynchronous
        || a.separate_events
        || b.separate_events
        || !a.uniform_events()
        || !b.uniform_events()
        || !a.initial.is_empty()
        || !b.initial.is_empty()
        || !p.recode.is_empty()
        || p.warmup.is_some()
        || !p.gold_x
        || p.rename.iter().any(|(x, y)| x != y)
    {
        return Err(format!(
            "unsupported clock or state mapping {:?}/{:?} {:?}/{:?}",
            a.edge, a.asynchronous, b.edge, b.asynchronous
        ));
    }
    if p.rules.setup {
        return Ok(true);
    }
    let pins = fresh(f, &a.inputs);
    let mut pressed = pins.clone();
    pressed.insert(reset.clone(), vec![if *active { ONE } else { ZERO }]);
    f.initial_step.set(None);
    let machine = |d: &Design| -> Res<Machine> {
        let q = fresh(f, &d.regs);
        let init = d.frame(f, &pressed, &q)?.next;
        let frame = d.frame(f, &pins, &q)?;
        if init.values().flatten().any(|&x| x != ZERO && x != ONE)
            || !frame.next.values().flatten().all(|x| x.known())
            || !d
                .outputs
                .keys()
                .all(|name| frame.signals[name].iter().all(|x| x.known()))
            || !frame.checks.is_empty()
            || !frame.assumes.is_empty()
            || !frame.writes.is_empty()
            || !frame.domain.is_empty()
        {
            return Err("requires deterministic reset and binary state response".into());
        }
        Ok(Machine { q, frame, init })
    };
    let l = machine(a)?;
    let r = machine(b)?;
    if f.x_sensitive.get() {
        return Err("X-sensitive state correspondence".into());
    }
    let mut state = vec![];
    for m in [&l, &r] {
        for (id, w) in &m.q {
            for (i, q) in w.iter().enumerate() {
                state.push((
                    q.one,
                    m.frame.next[id][i].one,
                    m.init[id][i] == ONE,
                    format!("{id}[{i}]"),
                ));
            }
        }
    }
    let (ops, _) = f.snapshot();
    let Some(sample) = simulate(f, p, a, &pins, &l, &r, &ops, &state)? else {
        return Ok(false);
    };
    let count = l.q.values().map(Vec::len).sum::<usize>();
    if state.len() != 2 * count {
        return Err("state bit count differs".into());
    }
    let mut candidates = BTreeMap::new();
    for (x, y, initial, _) in &state[..count] {
        candidates
            .entry(sample.classes[*x as usize])
            .or_insert_with(Vec::new)
            .push((*x, *y, *initial));
    }
    let mut links = std::collections::HashMap::new();
    let mut pairs = vec![];
    for (q, d, initial, id) in &state[count..] {
        let Some((x, y, init)) = candidates
            .get_mut(&sample.classes[*q as usize])
            .and_then(Vec::pop)
        else {
            println!("UNKNOWN missing state match {id}");
            return Ok(false);
        };
        let sign = if init == *initial { 1 } else { -1 };
        links.insert(*q, x * sign);
        pairs.push((y * sign, *d));
    }
    for name in a.outputs.keys() {
        pairs.extend(
            l.frame.signals[name]
                .iter()
                .zip(&r.frame.signals[name])
                .map(|(x, y)| (x.one, y.one)),
        );
    }
    let image = f.resolve(&links)?;
    let bad = f.any(
        pairs
            .into_iter()
            .map(|(x, y)| f.xor(x, image[y.unsigned_abs() as usize] * y.signum())),
    );
    if matches!(
        crate::equiv::test(f, &[bad], p.deadline)?,
        crate::sat::Verdict::Refuted(_)
    ) {
        println!(
            "s EVENT_INDUCTIVE state_bits={count} outputs={} reset={reset}",
            a.outputs.len()
        );
        return Ok(true);
    }
    println!("UNKNOWN permutation not inductive");
    Ok(false)
}

#[cfg(test)]
#[path = "../../tests/rust/test_simulation.rs"]
mod test_simulation;
