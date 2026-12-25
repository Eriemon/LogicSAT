//! Digital RTLIL modules, process trees and memory ports.
#[path = "rtlil_memory.rs"]
mod memory;
#[path = "rtlil_process.rs"]
mod process;
use crate::rtl::Res;
use std::collections::BTreeMap;
use std::fmt::Write;

fn identifier(token: &str) -> Res<&str> {
    let id = token
        .strip_prefix('\\')
        .ok_or("expected public RTLIL identifier")?;
    if !id.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        || !id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
    {
        return Err("invalid RTLIL identifier".into());
    }
    Ok(id)
}

fn positive(s: &str) -> Res<usize> {
    s.parse::<usize>()
        .ok()
        .filter(|n| (1..=8192).contains(n))
        .ok_or("invalid RTLIL width or port".into())
}

// Only data signals connected directly to public output pins can omit
// usage analysis. Never infer a signature for an unknown internal cell.
pub fn translate(source: &str, noinit: bool, always: bool) -> Res<String> {
    let mut lines = source
        .lines()
        .map(|l| {
            l.split('#')
                .next()
                .unwrap_or("")
                .split_whitespace()
                .collect::<Vec<_>>()
        })
        .filter(|w| !w.is_empty());
    let header = lines.next().ok_or("empty RTLIL")?;
    let ["module", name] = header.as_slice() else {
        return Err("expected RTLIL module".into());
    };
    let top = identifier(name)?;
    let mut pins = BTreeMap::new();
    let mut wires = String::new();
    let mut signals = BTreeMap::new();
    let mut assignments = BTreeMap::new();
    loop {
        let line = lines.next().ok_or("incomplete RTLIL module")?;
        match line.as_slice() {
            ["end"] => break,
            ["wire", rest @ ..] => {
                let (width, rest) = match rest {
                    ["width", n, tail @ ..] => (positive(n)?, tail),
                    _ => (1, rest),
                };
                if let [name] = rest {
                    let id = identifier(name)?;
                    if signals.insert(id, ("wire", width)).is_some() {
                        return Err("duplicate RTLIL wire".into());
                    }
                    wires.push_str(&format!("wire [{}:0] {id};\n", width - 1));
                    continue;
                }
                let [dir, num, name] = rest else {
                    return Err("invalid RTLIL port".into());
                };
                let n = identifier(name)?;
                if !matches!(*dir, "input" | "output")
                    || signals.insert(n, (*dir, width)).is_some()
                    || pins
                        .insert(positive(num)?, format!("{dir} [{}:0] {n}", width - 1))
                        .is_some()
                {
                    return Err("invalid or duplicate RTLIL port".into());
                }
            }
            ["cell", "$pmux", _] => {
                let mut params = BTreeMap::new();
                let mut connections = BTreeMap::new();
                loop {
                    let fields = lines.next().ok_or("unterminated parallel mux")?;
                    match fields.as_slice() {
                        ["end"] => break,
                        ["parameter", k, n] | ["parameter", "signed", k, n] => {
                            if params.insert(identifier(k)?, positive(n)?).is_some() {
                                return Err("duplicate parameter".into());
                            }
                        }
                        ["connect", pin, wire] => {
                            if connections
                                .insert(identifier(pin)?, identifier(wire)?)
                                .is_some()
                            {
                                return Err("duplicate connection".into());
                            }
                        }
                        _ => return Err("unsupported RTLIL cell statement".into()),
                    }
                }
                if params.len() != 2 || connections.len() != 4 {
                    return Err("incorrect parallel mux signature".into());
                }
                let width = *params.get("WIDTH").ok_or("missing WIDTH")?;
                let select = *params.get("S_WIDTH").ok_or("missing S_WIDTH")?;
                let port = |id: &str, size: usize| -> Res<&str> {
                    let n = *connections.get(id).ok_or("missing parallel mux pin")?;
                    if !signals.get(n).is_some_and(|&(dir, w)| {
                        w == size
                            && if id == "Y" {
                                dir != "input"
                            } else {
                                dir == "input"
                            }
                    }) {
                        return Err(format!("invalid parallel mux pin {id}"));
                    }
                    Ok(n)
                };
                let a = port("A", width)?;
                let b = port("B", width * select)?;
                let s = port("S", select)?;
                let y = port("Y", width)?;
                if select > 512 {
                    return Err("parallel mux expansion limit".into());
                }
                let exclusive = format!("(({s} & ({s} - 1'b1)) == 0)");
                let mut expr = String::new();
                for i in 0..select {
                    expr.push_str(&format!("{s}[{i}] ? {b}[{} +: {width}] : ", width * i));
                }
                // In this flat subset an internal Y cannot feed a consumer.
                // Its assertion still exists, but its enable is low unless
                // -always explicitly asks to check unused muxes.
                let skip = if !always && signals[y].0 == "wire" {
                    "1'b1 || "
                } else if noinit {
                    "$initstate || "
                } else {
                    ""
                };
                let body = format!(
                    "assign {y} = {exclusive} ? ({expr}{a}) : 'x;\nassert ({skip}{exclusive});\n"
                );
                if assignments.insert(y, body).is_some() {
                    return Err("multiply driven parallel mux".into());
                }
            }
            _ => return Err("unsupported RTLIL module item".into()),
        }
    }
    if lines.next().is_some()
        || assignments.is_empty()
        || signals.values().filter(|(dir, _)| *dir != "input").count() != assignments.len()
    {
        return Err("expected one complete observable mux module".into());
    }
    Ok(format!(
        "module {top}({});\n{wires}{}endmodule",
        pins.into_values().collect::<Vec<_>>().join(","),
        assignments.into_values().collect::<String>()
    ))
}

// Handle identifiers in both classic text and the root/suffix table used
// by newer write_rtlil. Never use an optional pretty-print comment as an ID.
fn mapped_id(token: &str, names: &BTreeMap<String, String>) -> Res<String> {
    let raw = if let Some(id) = token.strip_prefix("$pub@") {
        names
            .get(id)
            .ok_or_else(|| format!("unknown wire handle {id}"))?
            .as_str()
    } else if let Some(id) = token.strip_prefix("$priv@") {
        if !names.contains_key(id) || !id.bytes().all(|b| b.is_ascii_digit()) {
            return Err("unknown internal handle".into());
        }
        return Ok(format!("$rtlil_{id}"));
    } else {
        token.strip_prefix('\\').unwrap_or(token)
    };
    if raw.is_empty()
        || !raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"_$".contains(&b))
        || raw.starts_with(|c: char| c.is_ascii_digit())
    {
        // Preserve brackets in a name (e.g. a mapped memory row) rather
        // than parsing them as a second selection. Terminate the escape.
        if !raw.is_empty()
            && raw
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"_$.[]:/#-".contains(&b))
            && !raw.starts_with(|c: char| c.is_ascii_digit())
        {
            return Ok(format!("\\{raw} "));
        }
        return Err(format!("unsupported RTLIL name {raw}"));
    }
    Ok(raw.to_owned())
}

fn constant(s: &str) -> Res<String> {
    if let Some((size, bits)) = s.split_once('\'') {
        let n = positive(size)?;
        // A signed RTLIL token still stores a fixed bit pattern. Its
        // arithmetic interpretation is supplied by the consuming cell.
        let bits = bits.strip_prefix('s').unwrap_or(bits);
        if !bits.bytes().all(|x| b"01xzm-".contains(&x)) {
            return Err("invalid RTLIL bit constant".into());
        }
        let bits = &bits[bits.len().saturating_sub(n)..];
        // satgen imports a constant's logic and undef rails separately.
        // Only S1 sets the former and only Sx sets the latter. Case
        // wildcards are consumed by the process matcher before this path.
        let fill = match bits.as_bytes().first() {
            None | Some(b'x') => "x",
            _ => "0",
        };
        Ok(format!(
            "{n}'b{}{}",
            fill.repeat(n - bits.len()),
            bits.replace(['z', 'm', '-'], "0")
        ))
    } else {
        Ok(s.parse::<i32>()
            .map_err(|_| "invalid RTLIL integer")?
            .to_string())
    }
}

fn connection(
    parts: &[&str],
    i: &mut usize,
    names: &BTreeMap<String, String>,
    depth: usize,
) -> Res<String> {
    if depth > 64 {
        return Err("nested RTLIL concatenation".into());
    }
    let token = *parts.get(*i).ok_or("missing RTLIL signal")?;
    *i += 1;
    if token == "{" {
        let mut fields = vec![];
        while parts.get(*i) != Some(&"}") {
            fields.push(connection(parts, i, names, depth + 1)?);
        }
        *i += 1;
        if fields.is_empty() {
            return Err("empty RTLIL connection".into());
        }
        return Ok(format!("{{{}}}", fields.join(",")));
    }
    if token.starts_with(|c: char| c.is_ascii_digit() || c == '-') {
        return constant(token);
    }
    let mut id = mapped_id(token, names)?;
    if let Some(index) = parts.get(*i).filter(|p| p.starts_with('[')) {
        let range = index
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .ok_or("invalid RTLIL select")?;
        if range.split(':').count() > 2 || range.split(':').any(|s| s.parse::<usize>().is_err()) {
            return Err("invalid RTLIL index".into());
        }
        id.push_str(index);
        *i += 1;
    }
    Ok(id)
}

// A hash is a comment delimiter only at a token boundary outside a
// quoted field. Generated clock IDs and source paths often contain '#'.
fn fields(line: &str) -> Vec<&str> {
    let mut words = vec![];
    let mut start = None;
    let (mut quoted, mut escape) = (false, false);
    for (i, c) in line.char_indices() {
        if start.is_none() && c == '#' {
            break;
        }
        if !quoted && c.is_whitespace() {
            if let Some(at) = start.take() {
                words.push(&line[at..i]);
            }
            continue;
        }
        start.get_or_insert(i);
        if c == '"' && !escape {
            quoted = !quoted;
        }
        escape = c == '\\' && !escape;
    }
    if let Some(at) = start {
        words.push(&line[at..]);
    }
    words
}

#[path = "selection.rs"]
pub(crate) mod selection;
fn twine(fields: &[&str], names: &mut BTreeMap<String, String>) -> Res<()> {
    match fields {
        ["root", id, s] | ["suffix", id, _, s] => {
            let text = s
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .ok_or("bad RTLIL name table")?;
            let mut name = if fields[0] == "suffix" {
                names
                    .get(fields[2])
                    .cloned()
                    .ok_or("missing parent handle")?
            } else {
                String::new()
            };
            name.push_str(text);
            if name.len() > 8192 || names.insert(id.to_string(), name).is_some() {
                return Err("invalid RTLIL name entry".into());
            }
        }

        _ => return Err("malformed name table".into()),
    }
    Ok(())
}

pub fn mapped(source: &str, edges_first: Option<bool>, binary_inputs: bool) -> Res<String> {
    if source.len() > 4_000_000 {
        return Err("RTLIL input limit".into());
    }
    let mut names = BTreeMap::new();
    let mut result = String::new();
    let mut module = None;
    let mut init = None;
    let mut ports = BTreeMap::new();
    let mut body = String::new();
    let mut aliases = BTreeMap::new();
    let mut widths = BTreeMap::new();
    let mut inverted = BTreeMap::new();
    let mut primary = std::collections::BTreeSet::new();
    let mut memories = memory::Banks::default();
    let mut metadata = 0;
    let mut iter = source
        .lines()
        .map(fields)
        .filter(|row| !row.is_empty())
        .peekable();
    while let Some(fields) = iter.next() {
        match fields.as_slice() {
            ["autoidx", _] => {}
            ["metadata"] | ["twines"] => metadata += 1,
            ["end"] if metadata > 0 => metadata -= 1,
            ["root", ..] | ["suffix", ..] if metadata > 0 => twine(&fields, &mut names)?,
            ["attribute", "\\init", "0'x"] => init = None,
            ["wire", "width", "0", _] if module.is_some() && init.is_none() => {}
            ["attribute", "\\init", value] if init.is_none() => init = Some(constant(value)?),
            ["attribute", "\\init", ..] => return Err("invalid or repeated initial value".into()),
            ["attribute", "\\blackbox" | "\\whitebox", "0" | "1'0"] => {}
            ["attribute", "\\blackbox" | "\\whitebox", ..] => {
                return Err("opaque RTLIL module".into())
            }
            ["attribute", ..] => {}
            ["module", name] if module.is_none() => module = Some(mapped_id(name, &names)?),
            ["parameter", id, data] | ["parameter", "signed", id, data] if module.is_some() => {
                let signed = if fields.len() == 4 { " signed" } else { "" };
                body.push_str(&format!(
                    "parameter{signed} {}={};\n",
                    mapped_id(id, &names)?,
                    constant(data)?
                ));
            }
            ["wire", options @ ..] if module.is_some() && !options.is_empty() => {
                let mut width = 1;
                let mut port = None;
                let name = mapped_id(options.last().unwrap(), &names)?;
                let mut opts = options[..options.len() - 1].iter().copied();
                while let Some(k) = opts.next() {
                    match k {
                        "width" => width = positive(opts.next().ok_or("missing RTLIL width")?)?,
                        "input" | "output" => {
                            port = Some((k, positive(opts.next().ok_or("missing port index")?)?))
                        }
                        "signed" | "upto" => {}
                        "offset" => {
                            opts.next()
                                .ok_or("missing offset")?
                                .parse::<isize>()
                                .map_err(|_| "invalid wire offset")?;
                        }
                        _ => return Err(format!("unhandled wire flag {k}")),
                    }
                }
                // RTLIL selections use zero-based bit offsets. Cell parameters
                // carry the signedness of each arithmetic input.
                if widths.insert(name.clone(), width).is_some() {
                    return Err("duplicate RTLIL wire".into());
                }
                let mut field = format!("[{}:0] {name}", width - 1);
                if let Some(value) = init.take() {
                    field.push_str(&format!("={value}"));
                }
                if let Some((dir, num)) = port {
                    if binary_inputs && dir == "input" {
                        primary.insert(name.clone());
                    }
                    if ports.insert(num, format!("{dir} {field}")).is_some() {
                        return Err("duplicate RTLIL port number".into());
                    }
                } else {
                    body.push_str(&format!("wire {field};\n"));
                }
            }
            ["memory", spec @ ..] if module.is_some() && !spec.is_empty() => {
                let mut width = 1;
                let mut size = None;
                let mut offset = 0;
                let mut attrs = spec[..spec.len() - 1].iter();
                while let Some(&k) = attrs.next() {
                    let val = attrs.next().ok_or("missing memory attribute")?;
                    match k {
                        "width" => width = positive(val)?,
                        "size" => size = Some(positive(val)?),
                        "offset" => offset = val.parse().map_err(|_| "memory offset")?,
                        _ => return Err(format!("unknown memory attribute {k}")),
                    }
                }
                memories.declare(
                    mapped_id(spec.last().unwrap(), &names)?,
                    width,
                    size.ok_or("missing memory size")?,
                    offset,
                )?;
            }
            ["process", _] if module.is_some() => {
                let lowered = process::lower(
                    &mut iter,
                    &names,
                    &widths,
                    &mut aliases,
                    &inverted,
                    &mut memories,
                    &mut body,
                )?;
                body.push_str(&lowered);
            }
            ["connect", rest @ ..] if module.is_some() => {
                let mut pos = 0;
                let dest = connection(rest, &mut pos, &names, 0)?;
                let src = connection(rest, &mut pos, &names, 0)?;
                if pos != rest.len() {
                    return Err("RTLIL assignment has extra fields".into());
                }
                aliases.insert(dest.clone(), src.clone());
                body.push_str(&format!("assign {dest}={src};\n"));
            }
            ["cell", kind, label] if module.is_some() => {
                let kind = mapped_id(kind, &names)?;
                let label = mapped_id(label, &names)?;
                let ram = matches!(
                    &*kind,
                    "$mem"
                        | "$mem_v2"
                        | "$memrd"
                        | "$memrd_v2"
                        | "$memwr"
                        | "$memwr_v2"
                        | "$meminit"
                        | "$meminit_v2"
                );
                let (mut params, mut pins) = (BTreeMap::new(), BTreeMap::new());
                loop {
                    let line = iter.next().ok_or("unterminated RTLIL cell")?;
                    match line.as_slice() {
                        ["end"] => break,
                        ["parameter", k, v] | ["parameter", "signed", k, v] => {
                            let key = identifier(k)?.to_string();
                            let val = if kind == "$check"
                                && matches!(key.as_str(), "FLAVOR" | "FORMAT")
                            {
                                v.trim_matches('"').to_string()
                            } else if key == "MEMID" && ram {
                                let raw = v.trim_matches('"').trim_start_matches('\\');
                                mapped_id(raw, &names)?
                            } else if (ram || kind == "$check") && *v == "0'x" {
                                "0'bx".to_string()
                            } else {
                                constant(v)?
                            };
                            if params.insert(key, val).is_some() {
                                return Err("duplicate cell parameter".into());
                            }
                        }
                        ["connect", pin, rest @ ..] => {
                            if (ram || kind == "$check" || kind == "$ff") && *rest == ["{", "}"] {
                                continue;
                            }
                            let mut pos = 0;
                            let src = connection(rest, &mut pos, &names, 0)?;
                            if pos != rest.len() {
                                return Err("RTLIL pin has extra fields".into());
                            }
                            if pins.insert(identifier(pin)?.to_string(), src).is_some() {
                                return Err("duplicate cell pin".into());
                            }
                        }
                        _ => return Err(format!("unsupported {kind} field")),
                    }
                }
                if kind == "$ff" && pins.is_empty() && params.get("WIDTH").is_some_and(|w| w == "0")
                {
                    continue;
                }
                if kind == "$check" {
                    let flavor = params.get("FLAVOR").ok_or("missing formal flavor")?;
                    if !matches!(flavor.as_str(), "assert" | "assume") {
                        return Err(format!("unsupported check {flavor}"));
                    }
                    let number = |key: &str| -> Res<usize> {
                        let text = params.get(key).ok_or_else(|| format!("missing {key}"))?;
                        if let Some((_, digits)) = text.split_once("'b") {
                            usize::from_str_radix(digits, 2)
                                .map_err(|_| "invalid formal parameter".into())
                        } else {
                            text.parse().map_err(|_| "invalid formal parameter".into())
                        }
                    };
                    let mut initial = false;
                    let trigger = match number("TRG_ENABLE")? {
                        0 => "*".to_owned(),
                        1 => {
                            let count = number("TRG_WIDTH")?;
                            if count == 0 {
                                initial = true;
                                "*".to_owned()
                            } else {
                                if count > 512 {
                                    return Err("check trigger budget".into());
                                }
                                let pol = memory::bits(
                                    params.get("TRG_POLARITY").ok_or("trigger polarity")?,
                                    count,
                                )?;
                                let src = pins.get("TRG").ok_or("missing check trigger")?;
                                let net = format!("$event_bus_{}", body.len());
                                writeln!(body, "wire [{}:0] {net}={src};", count - 1).unwrap();
                                let mut events = vec![];
                                for (i, b) in pol.into_iter().enumerate() {
                                    let edge = match b {
                                        '1' => "posedge",
                                        '0' => "negedge",
                                        _ => return Err("unknown check trigger polarity".into()),
                                    };
                                    let pin = format!("{net}_{i}");
                                    writeln!(body, "wire {pin}={net}[{i}];").unwrap();
                                    events.push(format!("{edge} {pin}"));
                                }
                                format!("({})", events.join(" or "))
                            }
                        }
                        _ => return Err("invalid check trigger enable".into()),
                    };
                    let enable = pins.get("EN").ok_or("missing check enable")?;
                    let test = pins.get("A").ok_or("missing check predicate")?;
                    body.push_str(&format!(
                        "always @{trigger} if ({}({enable})) {flavor}({test});\n",
                        if initial { "$initstate && " } else { "" }
                    ));
                    continue;
                }
                if ram {
                    memories.cell(&kind, &params, &pins, &primary)?;
                    body.push_str(&memories.buses(&kind, &params, &pins)?);
                    continue;
                }
                if matches!(kind.as_str(), "$logic_not" | "$not" | "$_NOT_") {
                    if let (Some(y), Some(a)) = (pins.get("Y"), pins.get("A")) {
                        inverted.insert(y.clone(), a.clone());
                    }
                }
                let args = |map: BTreeMap<String, String>| {
                    map.into_iter()
                        .map(|(k, v)| format!(".{k}({v})"))
                        .collect::<Vec<_>>()
                };
                let params = args(params);
                let pins = args(pins);
                let params = if params.is_empty() {
                    String::new()
                } else {
                    format!("#({})", params.join(","))
                };
                body.push_str(&format!("{kind} {params} {label}({});\n", pins.join(",")));
            }
            ["end"] => {
                let name = module.take().ok_or("unexpected RTLIL end")?;
                body.push_str(&memories.emit(&aliases, edges_first, &primary)?);
                memories = memory::Banks::default();
                aliases.clear();
                widths.clear();
                primary.clear();
                inverted.clear();
                result.push_str(&format!(
                    "module {name}({});\n{body}endmodule\n",
                    std::mem::take(&mut ports)
                        .into_values()
                        .collect::<Vec<_>>()
                        .join(",")
                ));
                body.clear();
            }
            _ => return Err(format!("unsupported mapped RTLIL item {}", fields[0])),
        }
    }
    if metadata != 0 || module.is_some() || init.is_some() || result.is_empty() {
        return Err("incomplete mapped RTLIL".into());
    }
    Ok(result)
}
