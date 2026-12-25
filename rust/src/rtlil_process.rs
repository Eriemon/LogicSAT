//! Translate RTLIL process trees without imposing textual order on wire dependencies.
use super::memory::Banks;
use super::{connection, constant, mapped_id};
use crate::rtl::Res;
use std::collections::BTreeMap;
use std::iter::Peekable;

type Names = BTreeMap<String, String>;
#[derive(Clone)]
struct Driver {
    data: String,
    // Retain nested decisions for latch feedback and asynchronous loads.
    mux: Option<std::rc::Rc<(String, Driver, Driver)>>,
}
type Drivers = BTreeMap<String, Driver>;

fn condition(signal: &str, token: &str) -> Res<String> {
    if let Some((width, bits)) = token.split_once('\'') {
        if bits.contains('-') {
            if width.parse::<usize>().ok() != Some(bits.len())
                || bits.len() > 8192
                || !bits.bytes().all(|v| b"01-".contains(&v))
            {
                return Err("invalid switch wildcard".into());
            }
            let mask: String = bits
                .chars()
                .map(|c| if c == '-' { '0' } else { '1' })
                .collect();
            return Ok(format!(
                "(({signal}&{width}'b{mask})=={width}'b{})",
                bits.replace('-', "0")
            ));
        }
    }
    Ok(format!("({signal}=={})", constant(token)?))
}

type Widths = BTreeMap<String, usize>;

// RTLIL evaluates a case's assignments in order. Write each selected
// field back into its enclosing word before the next switch merges it.
// The rightmost member of a concatenation takes the low data bits.
fn assign_word(out: &mut Drivers, widths: &Widths, dst: String, data: String) -> Res<()> {
    if !dst.contains(['[', '{']) {
        out.insert(dst, Driver { data, mux: None });
        return Ok(());
    }
    let mut offset = 0;
    for part in dst.split([',', '{', '}']).filter(|p| !p.is_empty()).rev() {
        let (name, range) = part
            .split_once('[')
            .map_or((part, None), |(s, r)| (s, Some(r)));
        let width = *widths
            .get(name)
            .ok_or_else(|| format!("unknown RTLIL destination {name}"))?;
        let (hi, lo) = if let Some(idx) = range {
            let idx = idx.strip_suffix(']').ok_or("invalid RTLIL destination")?;
            let (hi, lo) = idx.split_once(':').unwrap_or((idx, idx));
            let parse = |s: &str| s.parse::<usize>().map_err(|_| "invalid index");
            (parse(hi)?, parse(lo)?)
        } else {
            (width - 1, 0)
        };
        if hi >= width || hi < lo {
            return Err("invalid RTLIL process slice".into());
        }
        let old = out.get(name).map_or("'x", |v| v.data.as_str());
        let mask: String = (0..width)
            .rev()
            .map(|i| if (lo..=hi).contains(&i) { '1' } else { '0' })
            .collect();
        let mask = format!("{width}'b{mask}");
        let shift = format!("((({{{data}}} >> {offset}) | {width}'b0) << {lo})");
        let value = format!("((({old}) & ~{mask}) | ({shift} & {mask}))");
        if value.len() > 1_000_000 {
            return Err("RTLIL slice expansion limit".into());
        }
        out.insert(
            name.to_owned(),
            Driver {
                data: value,
                mux: None,
            },
        );
        offset += hi - lo + 1;
    }
    Ok(())
}

fn actions<'a>(
    lines: &mut Peekable<impl Iterator<Item = Vec<&'a str>>>,
    names: &Names,
    widths: &Widths,
    depth: usize,
    mut out: Drivers,
    muxes: &mut String,
) -> Res<Drivers> {
    if depth > 64 {
        return Err("RTLIL switch depth".into());
    }
    let mut parallel = false;
    while let Some(row) = lines.peek() {
        match row[0] {
            "attribute" => {
                if let ["attribute", "\\parallel_case", v] = row.as_slice() {
                    parallel = matches!(*v, "1" | "1'1");
                }
                lines.next();
            }
            "assign" => {
                parallel = false;
                let assign = lines.next().unwrap();
                if assign[1..] == ["{", "}", "{", "}"] {
                    continue;
                }
                let mut i = 1;
                let dst = connection(&assign, &mut i, names, 0)?;
                let data = connection(&assign, &mut i, names, 0)?;
                if i != assign.len() {
                    return Err("invalid process assignment".into());
                }
                assign_word(&mut out, widths, dst, data)?;
            }
            "switch" => {
                let switch = lines.next().unwrap();
                let mut i = 1;
                let test = connection(&switch, &mut i, names, 0)?;
                if i != switch.len() {
                    return Err("invalid switch selector".into());
                }
                // proc_rmdead removes a trailing default after the entire
                // binary selector space is covered. An unreachable self-hold
                // would otherwise introduce a false combinational loop.
                let selector_width = if let Some((id, range)) = test.split_once('[') {
                    range.strip_suffix(']').and_then(|r| {
                        let (hi, lo) = r.split_once(':').unwrap_or((r, r));
                        let hi = hi.parse::<usize>().ok()?;
                        let lo = lo.parse::<usize>().ok()?;
                        (hi < *widths.get(id)? && lo <= hi).then(|| hi - lo + 1)
                    })
                } else {
                    widths.get(&test).copied()
                }
                .filter(|&w| w <= 16);
                let mut patterns = std::collections::BTreeSet::new();
                let mut arms = vec![];
                let mut fallback = None;
                loop {
                    let row = lines.next().ok_or("unterminated RTLIL switch")?;
                    match row.as_slice() {
                        ["end"] => break,
                        ["attribute", ..] => continue,
                        ["case", bits @ ..] if fallback.is_none() => {
                            let writes =
                                actions(lines, names, widths, depth + 1, out.clone(), muxes)?;
                            if bits.is_empty() {
                                fallback = Some(writes);
                                continue;
                            }
                            let tokens: Vec<_> = bits
                                .iter()
                                .flat_map(|s| s.split(','))
                                .filter(|s| !s.is_empty())
                                .collect();
                            let mut matches = vec![];
                            let mut pos = 0;
                            while pos < tokens.len() {
                                let s = tokens[pos];
                                if s == "{" || s.starts_with(['$', '\\']) {
                                    let input = connection(&tokens, &mut pos, names, 0)?;
                                    matches.push(format!("({test}=={input})"));
                                } else {
                                    if let Some((n, b)) = s.split_once('\'') {
                                        if selector_width == Some(b.len())
                                            && n.parse().ok() == selector_width
                                            && b.bytes().all(|c| matches!(c, b'0' | b'1'))
                                        {
                                            patterns.insert(b);
                                        }
                                    }
                                    matches.push(condition(&test, s)?);
                                    pos += 1;
                                }
                            }
                            if matches.is_empty() {
                                return Err("missing RTLIL case match".into());
                            }
                            arms.push((matches.join("||"), writes));
                        }
                        _ => return Err("invalid RTLIL case order".into()),
                    }
                }
                if selector_width.is_some_and(|w| patterns.len() == 1usize << w) {
                    // No branch can select the textual default. Preserve the
                    // mux comparison for unknown selectors with an X fallback.
                    let mut unused = out.clone();
                    if let Some((_, first)) = arms.first() {
                        for key in first.keys() {
                            if !out.contains_key(key)
                                && arms.iter().all(|(_, branch)| branch.contains_key(key))
                            {
                                unused.insert(
                                    key.clone(),
                                    Driver {
                                        data: "'x".into(),
                                        mux: None,
                                    },
                                );
                            }
                        }
                    }
                    fallback = Some(unused);
                }
                let base = out.clone();
                out.extend(fallback.unwrap_or_default());
                let destinations: std::collections::BTreeSet<_> = arms
                    .iter()
                    .flat_map(|(_, w)| w.keys())
                    .cloned()
                    .chain(out.keys().cloned())
                    .collect();
                // Use the same primitive as a proc-exported netlist. In
                // undef mode a multi-hot parallel selection is X, whereas
                // ordinary cases must keep first-match priority.
                if std::mem::take(&mut parallel) && arms.len() > 1 {
                    for dst in &destinations {
                        if !dst.starts_with("$rtlil_")
                            && (!out.contains_key(dst)
                                || arms.iter().any(|(_, a)| !a.contains_key(dst)))
                        {
                            return Err(format!("incomplete RTLIL parallel switch for {dst}"));
                        }
                        let fallback = out.get(dst).map(|s| s.data.as_str()).unwrap_or("'x");
                        let values: Vec<_> = arms
                            .iter()
                            .map(|(_, a)| a.get(dst).map(|d| d.data.as_str()).unwrap_or("'x"))
                            .collect();
                        if values.iter().all(|&s| s == fallback) {
                            continue;
                        }
                        let w = *widths.get(dst).ok_or("missing parallel case width")?;
                        if arms.len() * w > 8192 {
                            return Err("parallel case too large".into());
                        }
                        let net = format!("$process_mux_{}", muxes.len());
                        let mut labels = vec![];
                        for (idx, value) in values.iter().enumerate() {
                            let label = format!("{net}_in{idx}");
                            muxes.push_str(&format!("wire [{}:0] {label}={value};\n", w - 1));
                            labels.push(label);
                        }
                        let data = labels.join(",");
                        let select = arms
                            .iter()
                            .map(|(cond, _)| cond.as_str())
                            .collect::<Vec<_>>()
                            .join(",");
                        muxes.push_str(&format!("wire [{}:0] {net}; $pmux #(.WIDTH({w}),.S_WIDTH({})) {net}_cell(.A({fallback}),.B({{{data}}}),.S({{{select}}}),.Y({net}));\n",w-1,arms.len()));
                        out.insert(
                            dst.clone(),
                            Driver {
                                data: net,
                                mux: None,
                            },
                        );
                    }
                    continue;
                }
                for (cond, writes) in arms.iter().rev() {
                    for dst in &destinations {
                        let on = writes.get(dst).or_else(|| base.get(dst));
                        let off = out.get(dst);
                        if on.is_none() && off.is_none() {
                            continue;
                        }
                        // A private process temporary may be local to one arm.
                        // Its unselected value is undefined, never a held register.
                        let value = |d: Option<&Driver>| match d {
                            Some(driver) => Ok(driver.clone()),
                            None if dst.starts_with("$rtlil_") => Ok(Driver {
                                data: "'x".to_owned(),
                                mux: None,
                            }),
                            None => Err(format!("incomplete RTLIL switch for {dst}")),
                        };
                        let on = value(on)?;
                        let off = value(off)?;
                        if on.data == off.data {
                            continue;
                        }
                        if on.data.len() + off.data.len() + cond.len() > 1_000_000 {
                            return Err("RTLIL mux expansion limit".into());
                        }
                        let data = format!("(({cond})?({}):({}))", on.data, off.data);
                        out.insert(
                            dst.clone(),
                            Driver {
                                data,
                                mux: Some(std::rc::Rc::new((cond.clone(), on, off))),
                            },
                        );
                    }
                }
            }
            _ => break,
        }
    }
    Ok(out)
}

// Follow only process-local aliases. A missing path is a hold only if
// its leaf is precisely the old value of this same updated word.
fn feedback(src: &Driver, dst: &str, drivers: &Drivers, depth: usize) -> Res<Option<String>> {
    // A flat case with many alternatives is a deep mux chain even
    // when the process tree is shallow. Bound this walk independently.
    if depth > 512 {
        return Err(format!(
            "RTLIL feedback traversal limit for {dst}: {}",
            src.data.chars().take(44).collect::<String>()
        ));
    }
    if src.data == dst {
        return Ok(Some("begin end".into()));
    }
    if let Some((cond, a, b)) = src.mux.as_deref() {
        let yes = feedback(a, dst, drivers, depth + 1)?;
        let no = feedback(b, dst, drivers, depth + 1)?;
        if yes.is_none() && no.is_none() {
            return Ok(None);
        }
        let statement = |block: Option<String>, d: &Driver| {
            block.unwrap_or_else(|| format!("{dst}={};", d.data))
        };
        let yes = statement(yes, a);
        let no = statement(no, b);
        return Ok(Some(format!(
            "if({cond}) begin {yes} end else begin {no} end"
        )));
    }
    if let Some(driver) = drivers.get(&src.data) {
        return feedback(driver, dst, drivers, depth + 1);
    }
    Ok(None)
}

pub(super) fn lower<'a>(
    lines: &mut Peekable<impl Iterator<Item = Vec<&'a str>>>,
    names: &Names,
    widths: &Widths,
    aliases: &mut Names,
    inv: &Names,
    mem: &mut Banks,
    muxes: &mut String,
) -> Res<String> {
    let drivers = actions(lines, names, widths, 0, Drivers::new(), muxes)?;
    let mut body = String::new();
    for (dst, source) in &drivers {
        body.push_str(&format!("assign {dst}={};\n", source.data));
        aliases.insert(dst.clone(), source.data.clone());
    }
    let mut events: Vec<(String, Vec<(String, String)>)> = vec![];
    let mut mode = String::new();
    loop {
        let row = lines.next().ok_or("unterminated RTLIL process")?;
        match row.as_slice() {
            ["end"] => break,
            ["attribute", ..] => {}
            ["sync", which @ ("always" | "init" | "global")] => {
                if *which == "always" {
                    mem.begin_sync();
                }
                mode = (*which).into();
                if mode == "global" {
                    events.push(("posedge $global_clock".into(), vec![]));
                }
            }
            ["sync", edge @ ("posedge" | "negedge" | "high" | "low"), pin] => {
                mem.begin_sync();
                mode = format!("{edge} {}", mapped_id(pin, names)?);
                events.push((mode.clone(), vec![]));
            }
            ["update", ..] => {
                let mut i = 1;
                let dst = connection(&row, &mut i, names, 0)?;
                let src = connection(&row, &mut i, names, 0)?;
                if i != row.len() {
                    return Err("invalid process update".into());
                }
                match mode.as_str() {
                    "init" => {
                        let value = super::memory::resolve(&src, aliases)?;
                        if !value.starts_with(|c: char| c.is_ascii_digit()) {
                            return Err("nonconstant init".into());
                        }
                        body.push_str(&format!("initial {dst}={value};\n"));
                    }
                    "always" => {
                        if let Some(driver) = drivers.get(&src) {
                            if let Some(code) = feedback(driver, &dst, &drivers, 0)? {
                                body.push_str(&format!("always_latch begin {code} end\n"));
                                continue;
                            }
                        }
                        // Keep the process boundary for feedback through external muxes.
                        if widths.contains_key(&dst) && widths.contains_key(&src) {
                            body.push_str(&format!("always @* {dst}={src};\n"));
                        } else {
                            body.push_str(&format!("assign {dst}={src};\n"));
                        }
                        aliases.insert(dst, src);
                    }
                    _ => events
                        .last_mut()
                        .ok_or("update without event")?
                        .1
                        .push((dst, src)),
                }
            }
            ["memwr", id, ..] => {
                let mut i = 2;
                let mut port = vec![];
                for _ in 0..3 {
                    port.push(connection(&row, &mut i, names, 0)?);
                }
                if i + 1 != row.len() {
                    return Err("invalid memory write".into());
                }
                mem.write(&mapped_id(id, names)?, &mode, port, row[i])?;
            }
            _ => return Err(format!("unsupported RTLIL sync item {}", row[0])),
        }
    }
    // Partition by destination. Unrelated words in one RTLIL process
    // can legitimately be updated by unrelated clocks.
    let mut by_word: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for (event, updates) in events {
        for (dst, data) in updates {
            let group = by_word.entry(dst).or_default();
            if group.iter().any(|(pin, _)| pin == &event) {
                return Err("duplicate sync update".into());
            }
            group.push((event.clone(), data));
        }
    }
    let mut groups: BTreeMap<String, String> = BTreeMap::new();
    for (dst, updates) in by_word {
        let mut edges = vec![];
        let mut controls = vec![];
        let mut source = None;
        for (trigger, data) in &updates {
            let (edge, pin) = trigger.split_once(' ').ok_or("missing RTLIL control")?;
            match edge {
                "low" | "high" => controls.push((pin, edge == "high", data.as_str())),
                _ => {
                    if source.is_some_and(|s| s != data) {
                        return Err("unrelated edge updates".into());
                    }
                    source = Some(data);
                    edges.push((pin, edge == "posedge"));
                }
            }
        }
        if edges.is_empty() {
            if controls.is_empty() {
                continue;
            }
            body.push_str("always_latch begin ");
            for (i, (pin, high, data)) in controls.iter().enumerate() {
                if i > 0 {
                    body.push_str("else ");
                }
                body.push_str(&format!(
                    "if({}{pin}) {dst}={data}; ",
                    if *high { "" } else { "!" }
                ));
            }
            body.push_str("end\n");
            continue;
        }
        let src = source.ok_or("missing synchronous data")?;
        let mut decision = drivers.get(src);
        while edges.len() > 1 {
            let (cond, on, off) = decision
                .and_then(|s| s.mux.as_deref())
                .ok_or("missing asynchronous decision")?;
            let mut found = None;
            for (j, &(pin, active)) in edges.iter().enumerate() {
                for (id, inverted) in std::iter::once((pin, false)).chain(
                    inv.iter()
                        .filter(|(_, v)| *v == pin)
                        .map(|(n, _)| (n.as_str(), true)),
                ) {
                    for bit in [false, true] {
                        if cond == &format!("({id}==1'b{})", u8::from(bit)) {
                            if found.is_some() {
                                return Err("ambiguous asynchronous control".into());
                            }
                            found = Some((
                                j,
                                if bit ^ inverted == active {
                                    (on, off)
                                } else {
                                    (off, on)
                                },
                            ));
                        }
                    }
                }
            }
            let (j, (load, next)) = found.ok_or("unresolved asynchronous event")?;
            let (pin, active) = edges.remove(j);
            controls.push((pin, active, load.data.as_str()));
            decision = Some(next);
        }
        let (clk, pos) = edges[0];
        let mut event = format!("{}edge {clk}", if pos { "pos" } else { "neg" });
        let mut writes = String::new();
        for (pin, high, data) in controls {
            event.push_str(&format!(
                " or {}edge {pin}",
                if high { "pos" } else { "neg" }
            ));
            writes.push_str(&format!(
                "if({}{pin}) {dst}<={data}; else ",
                if high { "" } else { "!" }
            ));
        }
        writes.push_str(&format!("{dst}<={src};\n"));
        // Keep independent reset trees separate for edge recognition.
        if event.contains(" or ") {
            body.push_str(&format!("always @({event}) {writes}"));
        } else {
            groups.entry(event).or_default().push_str(&writes);
        }
    }
    for (event, writes) in groups {
        body.push_str(&format!("always @({event}) begin\n{writes}end\n"));
    }
    Ok(body)
}
