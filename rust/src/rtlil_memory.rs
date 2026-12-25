//! Convert RTLIL port records into native digital read and write logic.
use crate::rtl::Res;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
type Fields = BTreeMap<String, String>;

pub(super) fn resolve<'a>(mut src: &'a str, aliases: &'a Fields) -> Res<&'a str> {
    for _ in 0..=aliases.len() {
        let Some(value) = aliases.get(src) else {
            return Ok(src);
        };
        src = value;
    }
    Err("cyclic constant alias".into())
}

fn required<'a>(map: &'a Fields, key: &str) -> Res<&'a str> {
    map.get(key)
        .map(String::as_str)
        .ok_or_else(|| format!("missing memory field {key}"))
}

fn number(text: &str) -> Res<usize> {
    let value = if let Some((_, b)) = text.split_once("'b") {
        usize::from_str_radix(b, 2)
    } else {
        text.parse()
    };
    value.map_err(|_| format!("invalid memory integer {text}"))
}

// Return LSB first, matching the packing of per-port parameters.
pub(super) fn bits(text: &str, n: usize) -> Res<Vec<char>> {
    if n > 1_048_576 {
        return Err("memory parameter too large".into());
    }
    let mut result = if let Some((_, digits)) = text.split_once("'b") {
        let mut v: Vec<_> = digits.chars().rev().collect();
        v.resize(n, if digits.starts_with('x') { 'x' } else { '0' });
        v
    } else {
        let mut v = number(text)?;
        (0..n)
            .map(|_| {
                let b = if v & 1 == 1 { '1' } else { '0' };
                v >>= 1;
                b
            })
            .collect()
    };
    result.truncate(n);
    if result.iter().any(|v| !matches!(v, '0' | '1' | 'x')) {
        return Err("invalid memory bits".into());
    }
    Ok(result)
}

fn flag(p: &Fields, key: &str, i: usize, default: bool) -> Res<bool> {
    let Some(text) = p.get(key) else {
        return Ok(default);
    };
    match bits(text, i + 1)?[i] {
        '0' => Ok(false),
        '1' => Ok(true),
        _ => Err(format!("unknown {key}")),
    }
}
fn subset(data: &[char]) -> String {
    format!("{}'b{}", data.len(), data.iter().rev().collect::<String>())
}

fn lane(bus: &str, i: usize, width: usize, count: usize) -> String {
    if count == 1 {
        return bus.to_owned();
    }
    if width == 1 {
        format!("{bus}[{i}]")
    } else {
        format!("{bus}[{}:{}]", (i + 1) * width - 1, i * width)
    }
}
fn clock(src: &str, i: usize, count: usize, high: bool) -> Res<String> {
    let net = if count == 1 {
        src
    } else {
        let wires = src
            .strip_prefix('{')
            .and_then(|x| x.strip_suffix('}'))
            .ok_or("memory clocks require scalar pins")?;
        wires
            .split(',')
            .rev()
            .nth(i)
            .ok_or("missing memory clock")?
    };
    if !net
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b"_$".contains(&b))
        || net.is_empty()
    {
        return Err("complex memory clock".into());
    }
    Ok(format!("{}edge {net}", if high { "pos" } else { "neg" }))
}

// Each wide port uses its head's address and controls. Data and write
// enables are contiguous physical lanes, starting with the low bits.
fn groups(
    p: &Fields,
    key: &str,
    count: usize,
    addr: usize,
    size: usize,
    offset: usize,
) -> Res<Vec<(usize, usize)>> {
    let mut result = vec![];
    let mut start = 0;
    while start < count {
        if flag(p, key, start, false)? {
            return Err("orphan wide continuation".into());
        }
        let mut end = start + 1;
        while end < count && flag(p, key, end, false)? {
            end += 1;
        }
        let n = end - start;
        if !n.is_power_of_two()
            || n.trailing_zeros() as usize > addr
            || size % n != 0
            || offset % n != 0
        {
            return Err("invalid wide memory port geometry".into());
        }
        result.resize(end, (start, n));
        start = end;
    }
    Ok(result)
}

struct WritePort {
    binary_enable: bool,
    index: usize,
    group: usize,
    edge: String,
    addr: String,
    data: String,
    en: String,
    priority: Vec<bool>,
}
struct ReadPort {
    edge: Option<String>,
    addr: String,
    data: String,
    en: String,
    transparent: Vec<bool>,
    collision: Vec<bool>,
    init: Option<String>,
    arst: Option<(String, String)>,
    srst: Option<(String, String)>,
    ce_over_srst: bool,
}
struct Init {
    addr: String,
    data: String,
    en: String,
    words: usize,
    priority: usize,
}
struct Memory {
    w: usize,
    size: usize,
    offset: usize,
    addr: usize,
    write: Vec<WritePort>,
    read: Vec<ReadPort>,
    init: Vec<Init>,
}
#[derive(Default)]
pub(super) struct Banks(BTreeMap<String, Memory>, usize);

impl Banks {
    pub(super) fn declare(&mut self, id: String, w: usize, size: usize, offset: usize) -> Res<()> {
        if w == 0
            || size == 0
            || w > 8192
            || size > 8192
            || offset > 1_048_576
            || size * w > 1_048_576
        {
            return Err("memory dimensions exceed budget".into());
        }
        let bank = Memory {
            w,
            size,
            offset,
            addr: 0,
            write: vec![],
            read: vec![],
            init: vec![],
        };
        if self.0.insert(id, bank).is_some() {
            return Err("duplicate RTLIL memory".into());
        }
        Ok(())
    }
    pub(super) fn begin_sync(&mut self) {
        self.1 += 1;
    }
    pub(super) fn write(
        &mut self,
        id: &str,
        event: &str,
        pins: Vec<String>,
        priority: &str,
    ) -> Res<()> {
        let m = self.0.get_mut(id).ok_or("undeclared memory")?;
        if event != "always" && !event.starts_with("posedge ") && !event.starts_with("negedge ") {
            return Err("level-sensitive memory update".into());
        }
        let preceding = m.write.iter().filter(|p| p.group == self.1).count();
        let pri = if priority == "0'x" {
            vec![]
        } else {
            bits(&super::constant(priority)?, preceding)?
                .into_iter()
                .map(|b| b == '1')
                .collect()
        };
        m.write.push(WritePort {
            binary_enable: false,
            index: m.write.len(),
            group: self.1,
            edge: if event == "always" {
                String::new()
            } else {
                event.into()
            },
            addr: pins[0].clone(),
            data: pins[1].clone(),
            en: pins[2].clone(),
            priority: pri,
        });
        Ok(())
    }

    pub(super) fn cell(
        &mut self,
        kind: &str,
        p: &Fields,
        c: &Fields,
        primary: &BTreeSet<String>,
    ) -> Res<()> {
        let id = required(p, "MEMID")?;
        let w = number(required(p, "WIDTH")?)?;
        let packed = matches!(kind, "$mem_v2" | "$mem");
        if packed {
            self.declare(
                id.into(),
                w,
                number(required(p, "SIZE")?)?,
                number(required(p, "OFFSET")?)?,
            )?;
        }
        let m = self
            .0
            .get_mut(id)
            .ok_or_else(|| format!("unknown RTLIL memory {id}"))?;
        if w != m.w {
            return Err("memory width mismatch".into());
        }
        if matches!(kind, "$meminit" | "$meminit_v2") {
            m.init.push(Init {
                addr: required(c, "ADDR")?.into(),
                data: required(c, "DATA")?.into(),
                en: c
                    .get("EN")
                    .cloned()
                    .unwrap_or_else(|| format!("{w}'b{}", "1".repeat(w))),
                words: number(required(p, "WORDS")?)?,
                priority: number(required(p, "PRIORITY")?)?,
            });
            return Ok(());
        }
        let addr = number(required(p, "ABITS")?)?;
        if addr == 0 || addr > 64 || m.addr != 0 && m.addr != addr {
            return Err("memory address width".into());
        }
        m.addr = addr;
        let nw = if packed {
            number(required(p, "WR_PORTS")?)?
        } else {
            usize::from(kind.starts_with("$memwr"))
        };
        let nr = if packed {
            number(required(p, "RD_PORTS")?)?
        } else {
            usize::from(kind.starts_with("$memrd"))
        };
        if nw > 16 || nr > 32 || nw * w > 8192 || nr * w > 8192 {
            return Err("memory port budget".into());
        }
        if packed {
            m.init.push(Init {
                addr: m.offset.to_string(),
                data: required(p, "INIT")?.into(),
                en: format!("{w}'b{}", "1".repeat(w)),
                words: m.size,
                priority: 0,
            });
        }
        let unpack = |prefix: &str, key: &str, i: usize, width: usize, n: usize| -> Res<String> {
            let k = if packed {
                format!("{prefix}_{key}")
            } else {
                key.to_owned()
            };
            let wire = required(c, &k)?;
            if n == 1 {
                return Ok(wire.into());
            }
            Ok(lane(&format!("$memory_{id}_{k}"), i, width, n))
        };
        let write_groups = groups(p, "WR_WIDE_CONTINUATION", nw, addr, m.size, m.offset)?;
        let read_groups = groups(p, "RD_WIDE_CONTINUATION", nr, addr, m.size, m.offset)?;
        let address = |side: &str, i: usize, group: (usize, usize), count: usize| -> Res<String> {
            let base = unpack(side, "ADDR", group.0, addr, count)?;
            if group.1 == 1 {
                return Ok(base);
            }
            Ok(format!(
                "((({base}) & ~{addr}'d{}) | {addr}'d{})",
                group.1 - 1,
                i - group.0
            ))
        };
        let event = |side: &str, prefix: &str, head: usize, count: usize| -> Res<String> {
            let key = format!("{prefix}CLK");
            let input = required(c, &key)?;
            let pol = flag(p, &format!("{prefix}CLK_POLARITY"), head, true)?;
            if packed && count > 1 && clock(input, head, count, pol).is_err() {
                return clock(&format!("$memory_{id}_{side}_clk_{head}"), 0, 1, pol);
            }
            clock(input, head, count, pol)
        };
        for i in 0..nw {
            let prefix = if packed { "WR_" } else { "" };
            let head = write_groups[i].0;
            let edge = if flag(p, &format!("{prefix}CLK_ENABLE"), head, false)? {
                event("WR", prefix, head, nw)?
            } else {
                String::new()
            };
            let mut priority = vec![];
            let index = if packed {
                i
            } else if let Some(key) = p.get("PORTID") {
                number(key)?
            } else {
                m.write.len()
            };
            if index >= 16 {
                return Err("invalid memory write port id".into());
            }
            for j in 0..index {
                priority.push(if packed {
                    flag(
                        p,
                        "WR_PRIORITY_MASK",
                        head * nw + write_groups[j].0,
                        kind == "$mem" && write_groups[j].0 < head,
                    )?
                } else {
                    flag(p, "PRIORITY_MASK", j, kind == "$memwr")?
                });
            }
            if packed
                && (head..nw)
                    .any(|j| flag(p, "WR_PRIORITY_MASK", head * nw + j, false).unwrap_or(true))
            {
                return Err("invalid memory priority direction".into());
            }
            m.write.push(WritePort {
                index,
                binary_enable: required(c, &format!("{prefix}EN"))?
                    .trim_matches(['{', '}'])
                    .split(',')
                    .all(|n| primary.contains(n)),
                group: 0,
                edge,
                addr: address("WR", i, write_groups[i], nw)?,
                data: unpack("WR", "DATA", i, w, nw)?,
                en: unpack("WR", "EN", i, w, nw)?,
                priority,
            });
        }
        for i in 0..nr {
            let prefix = if packed { "RD_" } else { "" };
            let head = read_groups[i].0;
            let sync = flag(p, &format!("{prefix}CLK_ENABLE"), head, false)?;
            let edge = if sync {
                Some(event("RD", prefix, head, nr)?)
            } else {
                None
            };
            let reset = |pin: &str| -> Res<Option<(String, String)>> {
                let key = format!("{prefix}{pin}");
                if !sync || c.get(&key).is_none_or(|v| number(v) == Ok(0)) {
                    return Ok(None);
                }
                let signal = unpack("RD", pin, head, 1, nr)?;
                let values = bits(required(p, &format!("{key}_VALUE"))?, nr * w)?;
                Ok(Some((signal, subset(&values[i * w..(i + 1) * w]))))
            };
            let mut transparent = vec![];
            let mut collision = vec![];
            for j in 0..if packed { nw } else { 16 } {
                let bit = if packed {
                    head * nw + write_groups[j].0
                } else {
                    j
                };
                let fallback = flag(p, &format!("{prefix}TRANSPARENT"), head, false)?;
                transparent
                    .push(sync && flag(p, &format!("{prefix}TRANSPARENCY_MASK"), bit, fallback)?);
                collision.push(sync && flag(p, &format!("{prefix}COLLISION_X_MASK"), bit, false)?);
            }
            let init = if sync && p.contains_key(&format!("{prefix}INIT_VALUE")) {
                let val = bits(&p[&format!("{prefix}INIT_VALUE")], nr * w)?;
                Some(subset(&val[i * w..(i + 1) * w]))
            } else {
                None
            };
            m.read.push(ReadPort {
                edge,
                addr: address("RD", i, read_groups[i], nr)?,
                data: unpack("RD", "DATA", i, w, nr)?,
                en: unpack("RD", "EN", head, 1, nr)?,
                transparent,
                collision,
                init,
                arst: reset("ARST")?,
                srst: reset("SRST")?,
                ce_over_srst: sync && flag(p, &format!("{prefix}CE_OVER_SRST"), head, false)?,
            });
        }
        Ok(())
    }
    pub(super) fn buses(&self, kind: &str, p: &Fields, c: &Fields) -> Res<String> {
        let mut out = String::new();
        if !matches!(kind, "$mem_v2" | "$mem") {
            return Ok(out);
        }
        let id = required(p, "MEMID")?;
        let m = &self.0[id];
        for (side, n) in [("RD", m.read.len()), ("WR", m.write.len())] {
            if n <= 1 {
                continue;
            }
            if let Some(clk) = c.get(&format!("{side}_CLK")) {
                if clock(clk, 0, n, true).is_err() {
                    let net = format!("$memory_{id}_{side}_clk");
                    writeln!(out, "wire [{}:0] {net}={clk};", n - 1).unwrap();
                    for i in 0..n {
                        writeln!(out, "wire {net}_{i}={net}[{i}];").unwrap();
                    }
                }
            }
            for (port, w) in [
                ("ADDR", m.addr),
                ("EN", if side == "RD" { 1 } else { m.w }),
                ("DATA", m.w),
                ("ARST", 1),
                ("SRST", 1),
            ] {
                if matches!(port, "ARST" | "SRST")
                    && (side != "RD" || !c.contains_key(&format!("RD_{port}")))
                {
                    continue;
                }
                let k = format!("{side}_{port}");
                let src = required(c, &k)?;
                let net = format!("$memory_{id}_{k}");
                writeln!(out, "wire [{}:0] {net};", n * w - 1).unwrap();
                if k == "RD_DATA" {
                    writeln!(out, "assign {src}={net};").unwrap();
                } else {
                    writeln!(out, "assign {net}={src};").unwrap();
                }
            }
        }
        Ok(out)
    }
}

impl Banks {
    pub(super) fn emit(
        &mut self,
        aliases: &Fields,
        edges_first: Option<bool>,
        primary: &BTreeSet<String>,
    ) -> Res<String> {
        let mut out = String::new();
        for (id, m) in &mut self.0 {
            // proc_memwr assigns IDs in reverse process order. Priority masks
            // inside each sync block are relative to earlier writes in it.
            m.write.sort_by_key(|p| {
                if p.group == 0 {
                    p.index
                } else {
                    usize::MAX - p.group
                }
            });
            let (mut group, mut offset) = (0usize, 0usize);
            for (i, p) in m.write.iter_mut().enumerate() {
                if p.group == 0 && p.index != i {
                    return Err("duplicate or missing memory port id".into());
                }
                if group != p.group {
                    group = p.group;
                    offset = i;
                }
                if group > 0 {
                    p.priority.splice(0..0, std::iter::repeat_n(false, offset));
                }
            }
            let (w, size) = (m.w, m.size);
            let last = m.offset + size - 1;
            let prefix = format!("$memory_{id}");
            if m.write.len() > 16
                || m.read.len() > 32
                || m.write.len().max(1) * m.read.len().max(1) * w > 32768
            {
                return Err("memory expansion limit".into());
            }
            let mut image = vec!['x'; size * w];
            m.init.sort_by_key(|i| i.priority);
            for init in &m.init {
                let base = number(resolve(&init.addr, aliases)?)?
                    .checked_sub(m.offset)
                    .ok_or("memory init below offset")?;
                if base > size || init.words > size - base {
                    return Err("memory init outside bank".into());
                }
                let data = bits(resolve(&init.data, aliases)?, w * init.words)?;
                let mask = bits(resolve(&init.en, aliases)?, w)?;
                for (i, bit) in data.into_iter().enumerate() {
                    match mask[i % w] {
                        '1' => image[base * w + i] = bit,
                        '0' => {}
                        _ => return Err("undefined initialization mask".into()),
                    }
                }
            }
            let rom = m.write.is_empty();
            let distinct = m.write.iter().map(|p| &p.edge).collect::<BTreeSet<_>>();
            let asynchronous = m.write.iter().any(|p| p.edge.is_empty())
                || (edges_first == Some(true) && distinct.len() > 1);
            if asynchronous {
                let sample =
                    edges_first.ok_or("asynchronous memory requires memory_map -formal")?;
                if sample && m.read.iter().any(|port| port.edge.is_some()) {
                    return Err("clocked read must be lowered before clk2fflogic".into());
                }
                for (k, p) in m.write.iter_mut().enumerate() {
                    if p.edge.is_empty() || !sample {
                        continue;
                    }
                    // clk2fflogic captures the complete transaction before
                    // the edge. A purely asynchronous port remains live.
                    let (edge, clock) = p.edge.split_once(' ').ok_or("missing memory clock")?;
                    let pos = match edge {
                        "posedge" => 1,
                        "negedge" => 0,
                        _ => return Err("invalid port edge".into()),
                    };
                    let root = format!("{prefix}_sample{k}");
                    let abits = m.addr;
                    if abits == 0 {
                        return Err("unknown mixed write address width".into());
                    }
                    writeln!(out, "reg {root}_clk; initial {root}_clk=1'b{pos};").unwrap();
                    writeln!(
                        out,
                        "reg [{}:0] {root}_a; reg [{}:0] {root}_d, {root}_e;",
                        abits - 1,
                        w - 1
                    )
                    .unwrap();
                    // At the binary EQY input boundary a masked-off data
                    // bit can be canonicalized: that bit cannot be observed.
                    // Preserve D for unknown-capable enables in SAT mode.
                    let data = if p.binary_enable {
                        format!("(({}) & ({}))", p.data, p.en)
                    } else {
                        p.data.clone()
                    };
                    writeln!(out,"always @(posedge $global_clock) begin {root}_clk<={clock}; {root}_a<={}; {root}_d<={data}; {root}_e<={}; end",p.addr,p.en).unwrap();
                    let cmp = if primary.contains(clock) { "==" } else { "===" };
                    writeln!(
                        out,
                        "wire {root}_fire=({root}_clk{cmp}1'b{})&&({clock}{cmp}1'b{pos});",
                        1 - pos
                    )
                    .unwrap();
                    p.addr = format!("{root}_a");
                    p.data = format!("{root}_d");
                    p.en = format!("{root}_fire?{root}_e:{w}'b0");
                }
            }
            if asynchronous && w * size * m.write.len() > 65536 {
                return Err("asynchronous write expansion limit".into());
            }
            writeln!(
                out,
                "{} [{}:0] {id}[{}:{last}];",
                if rom || asynchronous { "wire" } else { "reg" },
                w - 1,
                m.offset
            )
            .unwrap();
            for (i, row) in image.chunks(w).enumerate() {
                if asynchronous {
                    continue;
                }
                if !rom && row.iter().all(|&b| b == 'x') {
                    continue;
                }
                writeln!(
                    out,
                    "{} {id}[{}]={};",
                    if rom { "assign" } else { "initial" },
                    m.offset + i,
                    subset(row)
                )
                .unwrap();
            }
            if !rom {
                let clocks: BTreeSet<_> = m.write.iter().map(|p| &p.edge).collect();

                for (i, p) in m.write.iter().enumerate() {
                    writeln!(
                        out,
                        "wire [{}:0] {prefix}_en{i}={}, {prefix}_wd{i}={};",
                        w - 1,
                        p.en,
                        p.data
                    )
                    .unwrap();
                }
                if asynchronous {
                    // Each port overlays the previous word in port order.
                    // The read path sees this sample's merged word immediately.
                    for (row, init) in image.chunks(w).enumerate() {
                        let a = row + m.offset;
                        // Use the same word identity as an elaborated source array.
                        let held = format!("\\{prefix}_hold[{a}] ");
                        writeln!(out, "reg [{}:0] {held};", w - 1).unwrap();
                        if init.iter().any(|&b| b != 'x') {
                            writeln!(out, "initial {held}={};", subset(init)).unwrap();
                        }
                        let mut word = held.clone();
                        for (k, p) in m.write.iter().enumerate() {
                            let mask = format!("{prefix}_mask_{a}_{k}");
                            let next = format!("{prefix}_stage_{a}_{k}");
                            writeln!(
                                out,
                                "wire [{}:0] {mask}=(({})=={a})?{prefix}_en{k}:{w}'b0;",
                                w - 1,
                                p.addr
                            )
                            .unwrap();
                            let bits = (0..w)
                                .rev()
                                .map(|bit| {
                                    format!("{mask}[{bit}]?{prefix}_wd{k}[{bit}]:{word}[{bit}]")
                                })
                                .collect::<Vec<_>>();
                            writeln!(out, "wire [{}:0] {next}={{{}}};", w - 1, bits.join(","))
                                .unwrap();
                            word = next;
                        }
                        writeln!(out,"assign {id}[{a}]={word}; always @(posedge $global_clock) {held}<={word};").unwrap();
                    }
                } else if clocks.len() > 1 {
                    // Preserve the RTLIL write port order. The sampled pass
                    // visits separate Verilog processes from last to first.
                    for (i, port) in m.write.iter().enumerate().rev() {
                        writeln!(out, "always @({}) begin", port.edge).unwrap();
                        for j in 0..w {
                            writeln!(
                                out,
                                "if ({prefix}_en{i}[{j}]) {id}[{}][{j}] <= {prefix}_wd{i}[{j}];",
                                port.addr
                            )
                            .unwrap();
                        }
                        writeln!(out, "end").unwrap();
                    }
                } else {
                    let mut process = format!("always @({}) begin\n", m.write[0].edge);
                    for (i, port) in m.write.iter().enumerate() {
                        let rd = format!("{prefix}_old{i}");
                        writeln!(out, "wire [{}:0] {rd}={id}[{}];", w - 1, port.addr).unwrap();
                        let mut bits = vec![];
                        for j in (0..w).rev() {
                            let mut data = format!("{rd}[{j}]");
                            let mut prior = vec![];
                            let mut collisions = vec![];
                            for (k, p) in m.write.iter().enumerate() {
                                let hit = if k == i {
                                    format!("{prefix}_en{k}[{j}]")
                                } else {
                                    format!(
                                        "({prefix}_en{k}[{j}]&&(({})==({})))",
                                        p.addr, port.addr
                                    )
                                };
                                for (other, previous) in prior.iter().enumerate() {
                                    if !p.priority.get(other).copied().unwrap_or(false) {
                                        collisions.push(format!("({hit}&&{previous})"));
                                    }
                                }
                                data = format!("({hit}?{prefix}_wd{k}[{j}]:{data})");
                                prior.push(hit);
                            }
                            if !collisions.is_empty() {
                                data = format!("(({})?1'bx:{data})", collisions.join("||"));
                            }
                            bits.push(data);
                        }
                        writeln!(
                            process,
                            "if(|{prefix}_en{i}) {id}[{}] <= {{{}}};",
                            port.addr,
                            bits.join(",")
                        )
                        .unwrap();
                    }
                    writeln!(out, "{process}end").unwrap();
                }
            }
            for (i, port) in m.read.iter().enumerate() {
                let rd = format!("{prefix}_read{i}");
                writeln!(out, "wire [{}:0] {rd}={id}[{}];", w - 1, port.addr).unwrap();
                if let Some(edge) = &port.edge {
                    let mut lanes = vec![];
                    for j in (0..w).rev() {
                        let mut data = format!("{rd}[{j}]");
                        for (k, p) in m.write.iter().enumerate() {
                            let forward = port.transparent.get(k) == Some(&true);
                            let unknown = port.collision.get(k) == Some(&true);
                            if !forward && !unknown {
                                continue;
                            }
                            if p.edge != *edge || forward && unknown {
                                return Err("incompatible synchronous collision mode".into());
                            }
                            let update = if unknown {
                                "1'bx".to_string()
                            } else {
                                format!("{prefix}_wd{k}[{j}]")
                            };
                            data = format!(
                                "(({prefix}_en{k}[{j}]&&(({})==({})))?{update}:{data})",
                                port.addr, p.addr
                            );
                        }
                        lanes.push(data);
                    }
                    let q = format!("{prefix}_q{i}");
                    writeln!(out, "reg [{}:0] {q};", w - 1).unwrap();
                    if let Some(v) = &port.init {
                        if v.split_once("'b")
                            .is_some_and(|(_, b)| b.contains(['1', '0']))
                        {
                            writeln!(out, "initial {q}={v};").unwrap();
                        }
                    }
                    // The async control overrides both EN and the synchronous
                    // reset. CE_OVER_SRST chooses whether EN gates the latter.
                    let mut body = format!("if({}) {q} <= {{{}}};", port.en, lanes.join(","));
                    if let Some((rst, val)) = &port.srst {
                        let cond = if port.ce_over_srst {
                            format!("({rst})&&({})", port.en)
                        } else {
                            rst.clone()
                        };
                        body = format!("if({cond}) {q}<={val}; else {body}");
                    }
                    let mut event = edge.clone();
                    if let Some((rst, val)) = &port.arst {
                        let pin = format!("{prefix}_arst{i}");
                        writeln!(out, "wire {pin}={rst};").unwrap();
                        event.push_str(&format!(" or posedge {pin}"));
                        body = format!("if({pin}) {q}<={val}; else {body}");
                    }
                    writeln!(out, "always @({event}) {body} assign {}={q};", port.data).unwrap();
                } else {
                    writeln!(out, "assign {}={rd};", port.data).unwrap();
                }
            }
        }
        Ok(out)
    }
}
