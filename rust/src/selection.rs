//! Selection over imported RTLIL identities, before generated helper wires.
use super::{fields, mapped_id, twine};
use crate::rtl::Res;
use std::collections::{BTreeMap, BTreeSet};

type Set = BTreeSet<usize>;
type Values = BTreeMap<String, String>;

#[path = "rebuild.rs"]
mod rebuild;

#[derive(Clone, Default)]
struct Item {
    module: String,
    name: String,
    kind: char,
    direction: String,
    width: usize,
    cell: String,
    attrs: Values,
    parameters: Values,
}
struct Edge {
    src: usize,
    dst: usize,
    // A direct connection has no cell and remains traversable in
    // combinational-only expansion.
    port: Option<(usize, String, bool)>,
}
#[derive(Default)]
pub struct Graph {
    items: Vec<Item>,
    labels: Values,
    index: BTreeMap<(String, String), usize>,
    modules: BTreeMap<String, Values>,
    edges: Vec<Edge>,
    saved: BTreeMap<String, Set>,
    current: Set,
    active: Option<String>,
    lowered: bool,
}

fn public(s: &str) -> &str {
    s.trim_end().trim_start_matches('\\')
}
fn number(v: &str) -> Option<i128> {
    if let Some((_, bits)) = v.split_once('\'') {
        i128::from_str_radix(bits.trim_start_matches(['s', 'b']), 2).ok()
    } else {
        v.parse().ok()
    }
}

fn matches_values(values: &Values, expr: &str) -> Res<bool> {
    let at = expr.find(['=', '!', '<', '>']).unwrap_or(expr.len());
    let (key, rest) = expr.split_at(at);
    if key.is_empty() {
        return Err("missing property name".into());
    }
    for (k, v) in values {
        if !crate::rules::matches_pattern(key, k)? {
            continue;
        }
        if rest.is_empty() {
            return Ok(true);
        }
        let op = ["<=", ">=", "!=", "=", "<", ">"]
            .into_iter()
            .find(|s| rest.starts_with(s))
            .ok_or("invalid attribute comparison")?;
        let wanted = &rest[op.len()..];
        let yes = match (number(v), number(wanted)) {
            (Some(x), Some(y)) => match op {
                "=" => x == y,
                "!=" => x != y,
                ">" => x > y,
                "<" => x < y,
                "<=" => x <= y,
                _ => x >= y,
            },
            _ if op == "=" || op == "!=" => {
                crate::rules::matches_pattern(wanted, v.trim_matches('"'))? ^ (op == "!=")
            }
            _ => false,
        };
        if yes {
            return Ok(true);
        }
    }
    Ok(false)
}

impl Graph {
    fn add(&mut self, item: Item) -> Res<usize> {
        let n = self.items.len();
        if self
            .index
            .insert((item.module.clone(), item.name.clone()), n)
            .is_some()
        {
            return Err("duplicate selection object".into());
        }
        self.items.push(item);
        Ok(n)
    }

    // Flatten a SigSpec from high to low. Constant bits occupy positions
    // but cannot connect two named objects.
    fn sig(
        &self,
        words: &[&str],
        pos: &mut usize,
        module: &str,
        names: &Values,
        depth: usize,
    ) -> Res<Vec<Option<usize>>> {
        if depth > 64 {
            return Err("selection concatenation limit".into());
        }
        let token = *words.get(*pos).ok_or("missing RTLIL connection")?;
        *pos += 1;
        if token == "{" {
            let mut all = vec![];
            while words.get(*pos) != Some(&"}") {
                all.extend(self.sig(words, pos, module, names, depth + 1)?);
                if all.len() > 1_048_576 {
                    return Err("selection signal limit".into());
                }
            }
            *pos += 1;
            return Ok(all);
        }
        if token.starts_with(|x: char| x.is_ascii_digit() || x == '-') {
            let n = token
                .split_once('\'')
                .map_or(Ok(32), |(w, _)| w.parse::<usize>())
                .map_err(|_| "selection constant width")?;
            if n > 1_048_576 {
                return Err("selection constant limit".into());
            }
            return Ok(vec![None; n]);
        }
        let word = public(&mapped_id(token, names)?).to_owned();
        let i = *self
            .index
            .get(&(module.to_owned(), word))
            .ok_or("wire not declared before connection")?;
        let mut n = self.items[i].width;
        if let Some(index) = words.get(*pos).filter(|s| s.starts_with('[')) {
            let range = index.trim_matches(['[', ']']);
            let (hi, lo) = range.split_once(':').unwrap_or((range, range));
            let parse = |s: &str| s.parse::<usize>().map_err(|_| "invalid selection bit");
            let (hi, lo) = (parse(hi)?, parse(lo)?);
            if hi >= n || lo > hi {
                return Err("out of range connection".into());
            }
            n = hi - lo + 1;
            *pos += 1;
        }
        Ok(vec![Some(i); n])
    }

    pub fn declarations(lib: &crate::elab::Library, top: &str) -> Res<Self> {
        let module = lib.get(top).ok_or("selection missing top")?;
        let f = crate::logic::Logic::new(false);
        let mut g = Self::default();
        g.modules.insert(top.to_owned(), Values::new());
        for d in &module.names {
            if d.rows.is_none()
                && matches!(
                    d.kind.as_str(),
                    "input" | "output" | "wire" | "reg" | "logic" | "inout"
                )
            {
                let width = crate::elab::static_width(lib, module, &f, d)?;
                g.add(Item {
                    module: top.to_owned(),
                    kind: 'w',
                    direction: d.kind.clone(),
                    name: d.name.clone(),
                    width,
                    ..Default::default()
                })?;
            }
        }
        g.current = (0..g.items.len()).collect();
        Ok(g)
    }
    pub fn read(source: &str) -> Res<Self> {
        let mut g = Self::default();
        let mut names = Values::new();
        let mut module = String::new();
        let mut attrs = Values::new();
        let mut cell: Option<usize> = None;
        let mut process = 0usize;
        let mut metadata = 0usize;
        let mut pins = vec![];
        for row in source.lines().map(fields).filter(|r| !r.is_empty()) {
            if process > 0 {
                match row[0] {
                    "switch" => process += 1,
                    "end" => process -= 1,
                    _ => {}
                }
                continue;
            }
            let id = |token: &str| mapped_id(token, &names).map(|v| public(&v).to_owned());
            match row.as_slice() {
                ["autoidx", _] => {}
                ["metadata"] | ["twines"] => metadata += 1,
                ["end"] if metadata > 0 => metadata -= 1,
                ["root", ..] | ["suffix", ..] if metadata > 0 => twine(&row, &mut names)?,
                ["attribute", k, v] => {
                    attrs.insert(id(k)?, v.to_string());
                }
                ["module", top] => {
                    module = id(top)?;
                    g.modules.insert(module.clone(), std::mem::take(&mut attrs));
                }
                ["wire" | "memory", opts @ ..] if !opts.is_empty() => {
                    let name = id(opts.last().unwrap())?;
                    let width = opts
                        .windows(2)
                        .find(|w| w[0] == "width")
                        .map_or(Ok(1), |w| w[1].parse::<usize>())
                        .map_err(|_| "bad wire width")?;
                    if width > 1_048_576 {
                        return Err("wire size limit".into());
                    }
                    let direction = opts
                        .iter()
                        .find(|s| matches!(**s, "input" | "output" | "inout"))
                        .map_or(String::new(), |s| s.to_string());
                    g.add(Item {
                        module: module.clone(),
                        name,
                        width,
                        direction,
                        kind: if row[0] == "wire" { 'w' } else { 'm' },
                        attrs: std::mem::take(&mut attrs),
                        ..Default::default()
                    })?;
                }
                ["process", key] => {
                    g.add(Item {
                        module: module.clone(),
                        name: id(key)?,
                        kind: 'p',
                        attrs: std::mem::take(&mut attrs),
                        ..Default::default()
                    })?;
                    process = 1;
                }
                ["cell", ty, key] => {
                    cell = Some(g.add(Item {
                        module: module.clone(),
                        name: id(key)?,
                        cell: id(ty)?,
                        kind: 'c',
                        attrs: std::mem::take(&mut attrs),
                        ..Default::default()
                    })?);
                }
                ["parameter", k, v] | ["parameter", "signed", k, v] => {
                    if let Some(i) = cell {
                        g.items[i].parameters.insert(id(k)?, v.to_string());
                    }
                }
                ["connect", key, rest @ ..] if cell.is_some() => {
                    let mut pos = 0;
                    let wires = g.sig(rest, &mut pos, &module, &names, 0)?;
                    let nets: Set = wires.into_iter().flatten().collect();
                    pins.push((cell.unwrap(), id(key)?, nets));
                }
                ["connect", parts @ ..] => {
                    let mut pos = 0;
                    let a = g.sig(parts, &mut pos, &module, &names, 0)?;
                    let b = g.sig(parts, &mut pos, &module, &names, 0)?;
                    if a.len() != b.len() {
                        return Err("width mismatch on alias".into());
                    }
                    let links: BTreeSet<_> = a
                        .into_iter()
                        .zip(b)
                        .filter_map(|(x, y)| Some((x?, y?)))
                        .collect();
                    for (dst, src) in links {
                        g.edges.push(Edge {
                            src,
                            dst,
                            port: None,
                        });
                    }
                }
                ["end"] => {
                    if cell.take().is_none() {
                        module.clear();
                    }
                    attrs.clear();
                }
                _ => return Err(format!("unsupported RTLIL selection item {}", row[0])),
            }
        }
        if !module.is_empty() || metadata != 0 || process != 0 {
            return Err("incomplete RTLIL selection input".into());
        }
        // Keep stable parser IDs for SAT while exposing the actual names
        // carried by the private twine table to selection expressions.
        for (key, name) in names {
            g.labels
                .insert(format!("$rtlil_{key}"), name.replace("\\\\", "\\"));
        }
        for (c, pin, nets) in pins {
            let kind = &g.items[c].cell;
            let (input, output, comb) = if g.modules.contains_key(kind) {
                let k = *g
                    .index
                    .get(&(kind.clone(), pin.clone()))
                    .ok_or("unknown module port")?;
                let dir = &g.items[k].direction;
                (dir != "output", dir != "input", false)
            } else {
                let output = matches!(pin.as_str(), "Y" | "Q" | "CO" | "RD_DATA")
                    || pin == "X" && kind == "$alu"
                    || pin == "DATA" && kind.starts_with("$memrd");
                let state = [
                    "$mem",
                    "$dff",
                    "$adff",
                    "$sdff",
                    "$aldff",
                    "$ff",
                    "$sr",
                    "$dlatch",
                    "$adlatch",
                    "$_DFF",
                    "$_DLATCH",
                    "$check",
                    "$assert",
                    "$assume",
                    "$any",
                    "$initstate",
                ]
                .iter()
                .any(|s| kind.starts_with(s));
                (!output, output, !state && kind.starts_with('$'))
            };
            for w in nets {
                if input {
                    g.edges.push(Edge {
                        src: w,
                        dst: c,
                        port: Some((c, pin.clone(), comb)),
                    });
                }
                if output {
                    g.edges.push(Edge {
                        src: c,
                        dst: w,
                        port: Some((c, pin.clone(), comb)),
                    });
                }
            }
        }
        g.current = (0..g.items.len()).collect();
        Ok(g)
    }

    fn saved(&self, key: &str) -> Res<&Set> {
        self.saved
            .get(key)
            .ok_or_else(|| format!("unknown selection @{key}"))
    }

    fn label<'a>(&'a self, item: &'a Item) -> &'a str {
        self.labels.get(&item.name).unwrap_or(&item.name)
    }
    fn objects(&self, term: &str) -> Res<Set> {
        let (scope, filter) = if let Some((m, f)) = term.split_once('/') {
            (m, Some(f))
        } else if let Some(m) = &self.active {
            (m.as_str(), Some(term))
        } else if term.contains(':') && !term.starts_with("A:") && !term.starts_with("N:") {
            ("*", Some(term))
        } else {
            (term, None)
        };
        let mut selected = Set::new();
        let mut mods = BTreeSet::new();
        for (m, attrs) in &self.modules {
            let yes = if let Some(query) = scope.strip_prefix("A:") {
                matches_values(attrs, query)?
            } else {
                crate::rules::matches_pattern(scope.strip_prefix("N:").unwrap_or(scope), m)?
            };
            if yes {
                mods.insert(m);
            }
        }
        let (kind, pat) = filter
            .map(|s| s.split_once(':').unwrap_or(("n", s)))
            .unwrap_or(("n", "*"));
        let patterns = if matches!(kind, "a" | "r" | "s") {
            vec![]
        } else {
            crate::rules::patterns(pat)?
        };
        let matches = |s: &str| patterns.iter().any(|r| r.is_match(s));
        for (i, obj) in self.items.iter().enumerate() {
            if !mods.contains(&obj.module) {
                continue;
            }
            let yes = match kind {
                "n" => matches(self.label(obj)),
                "w" | "c" | "p" | "m" => kind.starts_with(obj.kind) && matches(self.label(obj)),
                "i" | "o" | "x" => {
                    obj.kind == 'w'
                        && matches(self.label(obj))
                        && match kind {
                            "i" => obj.direction == "input" || obj.direction == "inout",
                            "o" => obj.direction == "output" || obj.direction == "inout",
                            _ => matches!(obj.direction.as_str(), "input" | "output" | "inout"),
                        }
                }
                "s" => {
                    let (lo, hi) = pat.split_once(':').unwrap_or((pat, pat));
                    let size = |s: &str| s.parse::<usize>().map_err(|_| "invalid width filter");
                    obj.kind == 'w' && (size(lo)?..=size(hi)?).contains(&obj.width)
                }
                "t" if pat.starts_with('@') => {
                    obj.kind == 'c'
                        && self
                            .saved(&pat[1..])?
                            .iter()
                            .any(|&j| self.items[j].module == obj.cell)
                }
                "t" => obj.kind == 'c' && matches(&obj.cell),
                "a" => matches_values(&obj.attrs, pat)?,
                "r" => obj.kind == 'c' && matches_values(&obj.parameters, pat)?,
                _ => return Err(format!("unsupported RTLIL object selector {kind}")),
            };
            if yes {
                selected.insert(i);
            }
        }
        Ok(selected)
    }

    fn expand(&self, sel: &mut Set, spec: &str) -> Res<()> {
        let mut parts = spec.split(':');
        let command = parts.next().unwrap();
        let mode = ["%cie", "%coe", "%xe", "%ci", "%co", "%x", "%a"]
            .into_iter()
            .find(|x| command.starts_with(x))
            .ok_or("invalid expansion")?;
        let suffix = &command[mode.len()..];
        let (steps, budget) = suffix.split_once('.').unwrap_or((suffix, ""));
        let levels = match steps {
            "*" => self.items.len(),
            "" if mode == "%a" => self.items.len(),
            "" => 1,
            n => n.parse::<usize>().map_err(|_| "invalid expansion depth")?,
        };
        let mut left = if budget.is_empty() {
            usize::MAX
        } else {
            budget.parse().map_err(|_| "invalid expansion size")?
        };
        let mut stops = Set::new();
        let mut rules = vec![];
        for r in parts {
            if r.starts_with(['+', '-']) {
                let (types, ports) = if let Some((t, p)) = r[1..].split_once('[') {
                    (t, p.strip_suffix(']').ok_or("bad port filter")?)
                } else {
                    (&r[1..], "")
                };
                rules.push((r.starts_with('+'), types, ports));
            } else if let Some(name) = r.strip_prefix('@') {
                stops.extend(self.saved(name)?);
            } else {
                stops.extend(
                    self.items
                        .iter()
                        .enumerate()
                        .filter_map(|(i, x)| (self.label(x) == r).then_some(i)),
                );
            }
        }
        let mut adjacent: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for e in &self.edges {
            if let Some((c, pin, combinational)) = &e.port {
                if mode == "%a" || mode.ends_with('e') && !*combinational {
                    continue;
                }
                let ty = &self.items[*c].cell;
                let allowed = rules.iter().find(|(_, k, p)| {
                    (k.is_empty() || k.split(',').any(|s| s == ty))
                        && (p.is_empty() || p.split(',').any(|s| s == pin))
                });
                if !allowed.map_or_else(|| rules.last().is_none_or(|r| !r.0), |r| r.0) {
                    continue;
                }
            }
            if !mode.starts_with("%ci") {
                adjacent.entry(e.src).or_default().push(e.dst);
            }
            if !mode.starts_with("%co") {
                adjacent.entry(e.dst).or_default().push(e.src);
            }
        }
        let mut frontier = sel.clone();
        for _ in 0..levels {
            if frontier.is_empty() || left == 0 {
                break;
            }
            let mut next = Set::new();
            for i in frontier.difference(&stops) {
                for &j in adjacent.get(i).into_iter().flatten() {
                    if left > 0 && sel.insert(j) {
                        left -= 1;
                        next.insert(j);
                    }
                }
            }
            frontier = next;
        }
        Ok(())
    }
    // Match the pinned tool's module, cell, wire iteration order. A
    // random choice removes its item and fills the hole with the tail.
    fn sample(&self, set: &mut Set, count: usize, state: &mut u32) {
        let mut modules = Vec::new();
        let mut seen = BTreeSet::new();
        for o in self.items.iter().rev() {
            if seen.insert(&o.module) {
                modules.push(&o.module);
            }
        }
        let mut pool = vec![];
        for module in modules {
            for kind in ['c', 'w'] {
                pool.extend(set.iter().rev().copied().filter(|&i| {
                    let item = &self.items[i];
                    &item.module == module && item.kind == kind
                }));
            }
        }
        set.clear();
        for _ in 0..count.min(pool.len()) {
            let mut value = *state;
            for shift in [13i32, -17, 5] {
                value ^= if shift < 0 {
                    value >> (-shift)
                } else {
                    value << shift
                };
            }
            *state = value;
            let index = (value as usize & 0x0fff_ffff) % pool.len();
            set.insert(pool.swap_remove(index));
        }
    }

    fn eval(&self, terms: &[String], rng: &mut u32) -> Res<Set> {
        if terms.is_empty() {
            return Ok(self.current.clone());
        }
        let mut stack: Vec<Set> = vec![];
        for t in terms {
            match t.as_str() {
                "%" => stack.push(self.current.clone()),
                "%%" => {
                    let all = stack.drain(..).flatten().collect();
                    stack.push(all);
                }
                "%c" => stack.push(stack.last().ok_or("empty selection stack")?.clone()),
                "%n" => {
                    let x = stack.pop().ok_or("empty selection stack")?;
                    stack.push((0..self.items.len()).filter(|i| !x.contains(i)).collect());
                }
                "%i" | "%d" | "%D" | "%u" => {
                    let b = stack.pop().ok_or("empty selection stack")?;
                    let a = stack.pop().ok_or("missing selection operand")?;
                    stack.push(match t.as_str() {
                        "%i" => &a & &b,
                        "%d" => &a - &b,
                        "%D" => &b - &a,
                        _ => &a | &b,
                    });
                }
                "%m" | "%M" | "%s" | "%C" => {
                    let a = stack.pop().ok_or("empty selection stack")?;
                    let mods: BTreeSet<_> = a
                        .iter()
                        .map(|&i| {
                            if matches!(t.as_str(), "%M" | "%s") {
                                &self.items[i].cell
                            } else {
                                &self.items[i].module
                            }
                        })
                        .collect();
                    let mut result: Set = self
                        .items
                        .iter()
                        .enumerate()
                        .filter_map(|(i, o)| {
                            mods.contains(if t == "%C" { &o.cell } else { &o.module })
                                .then_some(i)
                        })
                        .collect();
                    if t == "%s" {
                        result.extend(a);
                    }
                    stack.push(result);
                }
                _ if t.starts_with("%R") => {
                    let count = if t.len() == 2 {
                        1
                    } else {
                        t[2..]
                            .parse::<usize>()
                            .map_err(|_| "invalid random count")?
                    };
                    self.sample(stack.last_mut().ok_or("empty selection stack")?, count, rng);
                }
                _ if t.starts_with('%') => {
                    self.expand(stack.last_mut().ok_or("empty selection stack")?, t)?
                }
                _ if t.starts_with('@') => stack.push(self.saved(&t[1..])?.clone()),
                _ => stack.push(self.objects(t)?),
            }
        }
        Ok(stack.into_iter().flatten().collect())
    }

    pub fn includes_top(&self, top: &str) -> bool {
        self.items
            .iter()
            .enumerate()
            .filter(|(_, o)| top.is_empty() || o.module == top)
            .all(|(i, _)| self.current.contains(&i))
    }
    pub fn wires(&self, key: &str, top: &str) -> Res<String> {
        let mut names = vec![];
        for &i in self.saved(key)? {
            let obj = &self.items[i];
            if obj.kind == 'w' && (top == obj.module || top.is_empty() && self.modules.len() == 1) {
                if obj.name.contains(',') {
                    return Err("ambiguous wire name".into());
                }
                names.push(obj.name.as_str());
            }
        }
        if names.is_empty() {
            return Err("SAT selection contains no wires in top module".into());
        }
        Ok(names.join(","))
    }

    pub fn run(&mut self, args: &[String], rng: &mut u32) -> Res<()> {
        let cmd = args.first().map(String::as_str).unwrap_or("");
        let arg = || args.get(1).ok_or("selection argument missing");
        let start = match cmd {
            "-clear" => {
                self.active = None;
                self.current = (0..self.items.len()).collect();
                return Ok(());
            }
            "-unset" => {
                self.saved.remove(arg()?);
                return Ok(());
            }
            "-module" => {
                let top = arg()?;
                if !self.modules.contains_key(top) {
                    return Err("unknown selection module".into());
                }
                self.active = Some(top.clone());
                self.current = self
                    .items
                    .iter()
                    .enumerate()
                    .filter_map(|(i, o)| (&o.module == top).then_some(i))
                    .collect();
                return Ok(());
            }
            "-set" | "-assert-count" | "-assert-min" | "-assert-max" | "-assert-mod-count" => {
                arg()?;
                2
            }
            "-assert-any" | "-assert-none" | "-list" | "-count" | "-add" | "-del" => 1,
            _ if cmd.starts_with('-') => return Err(format!("unknown selection action {cmd}")),
            _ => 0,
        };
        let result = self.eval(&args[start..], rng)?;
        let count = result.len();
        let ok = match cmd {
            "-set" => {
                self.saved.insert(arg()?.clone(), result);
                true
            }
            "-add" => {
                self.current.extend(result);
                true
            }
            "-del" => {
                self.current = &self.current - &result;
                true
            }
            "-count" => {
                println!("c selected objects={count}");
                true
            }
            "-list" => {
                for i in result {
                    let o = &self.items[i];
                    println!("{}/{}", o.module, self.label(o));
                }
                true
            }
            "-assert-none" => count == 0,
            "-assert-any" => count > 0,
            "-assert-count" | "-assert-min" | "-assert-max" | "-assert-mod-count" => {
                let n = arg()?
                    .parse::<usize>()
                    .map_err(|_| "invalid selection count")?;
                match cmd {
                    "-assert-min" => count >= n,
                    "-assert-max" => count <= n,
                    "-assert-mod-count" => {
                        result
                            .iter()
                            .map(|&i| &self.items[i].module)
                            .collect::<BTreeSet<_>>()
                            .len()
                            == n
                    }
                    _ => count == n,
                }
            }
            _ => {
                self.current = result;
                true
            }
        };
        if !ok {
            return Err(format!("selection assertion failed: {count} objects"));
        }
        Ok(())
    }
}
