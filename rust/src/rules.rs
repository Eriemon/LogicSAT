//! Ordered matching and partition scheduling for the flattened native graph.
use crate::elab::{Design, Frame};
use crate::equiv::{self, Plan};
use crate::logic::{Logic, Word, F};
use crate::rtl::Res;
use crate::sat::{Lit, Verdict};
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::time::{Duration, Instant};

#[derive(Clone, Default)]
pub struct Rules {
    pub workers: usize,
    pub directory: Option<std::path::PathBuf>,
    pub previous: Option<std::path::PathBuf>,
    pub backup: bool,
    pub resume: bool,
    pub purge: Vec<String>,
    pub setup: bool,
    pub debug: bool,
    pub inspect: Vec<(String, String)>,
    pub splitnets: bool,
    pub insbuf: bool,
    pub nodefault: bool,
    pub matchers: Vec<Vec<String>>,
    pub groups: Vec<Vec<String>>,
    pub links: BTreeMap<String, String>,
    pub strategies: Vec<Strategy>,
    pub delay: Duration,
    // Explicit pass requests distinguish retained memory from the
    // native row-wise representation used for a pair of flat sides.
    pub memory_mode: [Option<bool>; 2],
}

#[derive(Clone)]
pub struct Strategy {
    pub name: String,
    engine: String,
    limits: BTreeMap<String, String>,
    filter: Vec<(String, String)>,
}

impl Strategy {
    pub fn new(name: String) -> Self {
        Self {
            name,
            engine: String::new(),
            limits: BTreeMap::new(),
            filter: vec![],
        }
    }
    pub fn dummy(&self) -> bool {
        self.engine == "dummy"
    }
    pub fn option(&mut self, tokens: &[&str]) -> Res<()> {
        let [key, rest @ ..] = tokens else {
            return Err("empty strategy rule".into());
        };
        if rest.is_empty() {
            return Err("missing strategy value".into());
        }
        let value = rest.join(" ");
        match *key {
            "pin" | "apply" | "noapply" => self.filter.push((key.to_string(), value)),
            "use"
                if self.engine.is_empty()
                    && matches!(&*value, "sat" | "dummy" | "sby" | "imctk") =>
            {
                self.engine = value
            }
            "option" if rest.len() == 2 && matches!(rest[0], "depth" | "timeout" | "mode") => {
                // SBY emits repeated options in order, after the defaults.
                self.limits
                    .insert(format!("option {}", rest[0]), rest[1].into());
            }
            "depth" | "timeout" | "engine" | "xprop" | "rarity_sim_rounds" | "window_min"
            | "window_max" => {
                if self.limits.insert(key.to_string(), value).is_some() {
                    return Err(format!("repeated {key}"));
                }
            }
            _ => return Err(format!("unsupported strategy option {}", tokens.join(" "))),
        }
        Ok(())
    }
    pub fn depth(&self) -> Res<usize> {
        if self.engine.is_empty() {
            return Err(format!("missing use in strategy {}", self.name));
        }
        for (k, v) in &self.limits {
            match k.as_str() {
                "xprop"
                    if matches!(self.engine.as_str(), "sby" | "imctk")
                        && matches!(v.as_str(), "on" | "off") => {}
                "engine" if self.engine == "sby" => {}
                "option mode"
                    if matches!(self.engine.as_str(), "sby" | "imctk") && v == "prove" => {}
                "option depth" | "option timeout"
                    if matches!(self.engine.as_str(), "sby" | "imctk")
                        && v.parse::<u32>().is_ok() => {}
                "depth" | "timeout" if self.engine != "dummy" && v.parse::<u32>().is_ok() => {}
                "rarity_sim_rounds" | "window_min" | "window_max"
                    if self.engine == "imctk" && v.parse::<u32>().is_ok() => {}
                _ => return Err(format!("invalid {} option {k}={v}", self.engine)),
            }
        }
        let depth = self
            .limits
            .get("option depth")
            .or_else(|| self.limits.get("depth"))
            .map(String::as_str)
            .unwrap_or("5")
            .parse::<usize>()
            .map_err(|_| "strategy depth")?;
        if !(1..=4096).contains(&depth) {
            return Err("strategy depth limit".into());
        }
        Ok(depth)
    }
    fn applies(&self, top: &str, label: &str, key: &str) -> Res<bool> {
        let mut enabled = true;
        for (op, pattern) in &self.filter {
            if (op == "pin") != (key == "pin") {
                continue;
            }
            let matched = if let Some((m, p)) = pattern.split_once(' ') {
                matches_pattern(m, top)? && matches_pattern(p, label)?
            } else {
                matches_pattern(pattern, label)?
                    || matches_pattern(pattern, &format!("{top}.{label}"))?
            };
            if matched {
                return Ok(op != "noapply");
            }
            enabled = op == "noapply";
        }
        Ok(key != "pin" && enabled)
    }
}

pub(crate) fn patterns(s: &str) -> Res<Vec<Regex>> {
    let mut patterns = vec![];
    let mut input = s;
    while !input.is_empty() {
        let mut exp = String::new();
        if let Some(body) = input.strip_prefix('/') {
            let mut escaped = false;
            let mut close = None;
            for (i, c) in body.char_indices() {
                if !escaped && c == '/' {
                    close = Some(i);
                    break;
                }
                escaped = c == '\\' && !escaped;
            }
            let end = close.ok_or("unclosed regular expression")?;
            exp = body[..end].replace("\\/", "/");
            input = &body[end + 1..];
            if let Some(tail) = input.strip_prefix('i') {
                input = tail;
                exp = format!("(?i:{exp})");
            }
        } else {
            let mut chars = input.chars().peekable();
            while let Some(c) = chars.next() {
                if c == ',' {
                    break;
                }
                match c {
                    '*' => exp.push_str("(.*)"),
                    '?' => exp.push_str("(.)"),
                    '[' if chars.peek() == Some(&']') => {
                        chars.next();
                        exp = format!("({exp})\\[([0-9]+)\\]");
                    }
                    '[' => {
                        let mut class = String::new();
                        loop {
                            let d = chars.next().ok_or("unclosed character class")?;
                            if d == ']' {
                                break;
                            }
                            class.push(d);
                        }
                        exp.push_str(&format!("([{class}])"));
                    }
                    '\\' => exp.push_str(&regex::escape(
                        &chars.next().ok_or("dangling escape")?.to_string(),
                    )),
                    _ => exp.push_str(&regex::escape(&c.to_string())),
                }
            }
            let remaining = chars.fold(0, |n, c| n + c.len_utf8());
            input = &input[input.len() - remaining..];
        }
        if exp.is_empty() {
            return Err("empty match pattern".into());
        }
        patterns.push(Regex::new(&format!(r"\A(?:{exp})\z")).map_err(|e| e.to_string())?);
        if let Some(tail) = input.strip_prefix(',') {
            input = tail;
        }
    }
    Ok(patterns)
}

pub fn matches_pattern(s: &str, id: &str) -> Res<bool> {
    Ok(s == id || patterns(s)?.iter().any(|r| r.is_match(id)))
}

fn mapped(
    pattern: &str,
    other: Option<&str>,
    ids: &BTreeSet<String>,
) -> Res<Vec<(String, String)>> {
    // Most synthesized names have a literal prefix followed by one or
    // more decimal character classes. [31] matches a single 3 or 1,
    // while [] captures an entire index. Preserve that distinction.
    if !pattern.is_empty()
        && !pattern.starts_with('/')
        && !pattern.contains([',', '*', '?', '\\'])
        && other.is_none_or(|s| !s.contains('\\'))
    {
        let prefix = pattern.split('[').next().unwrap();
        if prefix.len() == pattern.len() {
            return Ok(if ids.contains(prefix) {
                vec![(prefix.to_owned(), other.unwrap_or(prefix).to_owned())]
            } else {
                vec![]
            });
        }
        let mut tail = &pattern[prefix.len()..];
        let mut classes = vec![];
        while let Some((letters, rest)) = tail.strip_prefix('[').and_then(|s| s.split_once(']')) {
            if letters.is_empty() || !letters.bytes().all(|b| b.is_ascii_digit()) {
                break;
            }
            classes.push(letters.as_bytes());
            tail = rest;
        }
        if tail.is_empty() {
            let found = ids
                .range(prefix.to_string()..)
                .take_while(|id| id.starts_with(prefix))
                .filter(|id| {
                    id.len() == prefix.len() + classes.len()
                        && id[prefix.len()..]
                            .bytes()
                            .zip(&classes)
                            .all(|(b, set)| set.contains(&b))
                })
                .map(|id| (id.clone(), other.unwrap_or(id).to_owned()))
                .collect();
            return Ok(found);
        }
    }
    let patterns = patterns(pattern)?;
    let mut out = vec![];
    for id in ids {
        if let Some(caps) = patterns.iter().find_map(|r| r.captures(id)) {
            let Some(rhs) = other else {
                out.push((id.clone(), id.clone()));
                continue;
            };
            let mut name = String::new();
            let mut chars = rhs.chars().peekable();
            while let Some(ch) = chars.next() {
                if ch != '\\' {
                    name.push(ch);
                    continue;
                }
                let c = chars.next().ok_or("invalid match group")?;
                let capture = if c == 'g' && chars.next() == Some('<') {
                    let group: String = chars.by_ref().take_while(|c| *c != '>').collect();
                    caps.name(&group)
                } else if c.is_ascii_digit() {
                    let mut n = c.to_string();
                    while chars.peek().is_some_and(char::is_ascii_digit) {
                        n.push(chars.next().unwrap());
                    }
                    caps.get(n.parse::<usize>().map_err(|_| "invalid group number")?)
                } else {
                    name.push(c);
                    continue;
                };
                name.push_str(capture.ok_or("missing match group")?.as_str());
            }
            out.push((id.clone(), name));
        }
    }
    Ok(out)
}

impl Rules {
    // Work only with our own marked result trees. Even a forced fresh run
    // preserves the old directory, so unrelated files can never be erased.
    pub fn prepare_directory(&mut self) -> Res<()> {
        use std::fs;
        let Some(dir) = &self.directory else {
            return Ok(());
        };
        if dir.file_name().is_none() {
            return Err("invalid EQY result path".into());
        }
        let marker = ".logicsat-eqy";
        if dir.try_exists().map_err(|e| e.to_string())? {
            if !(self.backup || self.resume) {
                return Err("job output already exists".into());
            }
            if !dir
                .symlink_metadata()
                .map_err(|e| e.to_string())?
                .file_type()
                .is_dir()
                || fs::read_to_string(dir.join(marker)).as_deref().ok() != Some("LogicSAT EQY\n")
                || std::env::current_dir()
                    .map_err(|e| e.to_string())?
                    .starts_with(dir.canonicalize().map_err(|e| e.to_string())?)
            {
                return Err("refusing to replace an unrecognized result directory".into());
            }
            let name = dir
                .file_name()
                .unwrap()
                .to_str()
                .ok_or("non-UTF8 output path")?;
            let previous = (0..10000)
                .map(|i| dir.with_file_name(format!("{name}.bak{i:03}")))
                .find(|p| {
                    p.symlink_metadata()
                        .is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
                })
                .ok_or("too many result backups")?;
            fs::rename(dir, &previous).map_err(|e| e.to_string())?;
            if self.resume {
                self.previous = Some(previous);
            }
        } else if self.resume {
            return Err("cannot continue a missing job".into());
        }
        fs::create_dir(dir).map_err(|e| format!("job output {}: {e}", dir.display()))?;
        fs::write(dir.join(marker), "LogicSAT EQY\n").map_err(|e| e.to_string())
    }

    pub fn bind(&mut self, p: &mut Plan, a: &Design, b: &Design) -> Res<()> {
        let gold = a.names();
        let gate = b.names();
        let mut stop = [BTreeSet::new(), BTreeSet::new()];
        let mut rules = self.matchers.clone();
        if !self.nodefault {
            rules.push(vec!["gold-match".into(), "*".into()]);
        }
        for row in rules {
            let op = row[0].trim_start_matches("final-");
            let reverse = op.starts_with("gate-");
            let (from, to) = if reverse {
                (&gate, &gold)
            } else {
                (&gold, &gate)
            };
            for (x, y) in mapped(&row[1], row.get(2).map(String::as_str), from)? {
                if op.ends_with("-nomatch") {
                    stop[usize::from(reverse)].insert(x);
                    continue;
                }
                if !to.contains(&y) {
                    continue;
                }
                let (g, i) = if reverse { (y, x) } else { (x, y) };
                if stop[0].contains(&g) || stop[1].contains(&i) {
                    continue;
                }
                if row[0].starts_with("final-") {
                    stop[0].insert(g.clone());
                    stop[1].insert(i.clone());
                }
                if a.inputs.contains_key(&g) || a.outputs.contains_key(&g) {
                    p.rename.entry(g).or_insert(i);
                } else {
                    self.links.entry(g).or_insert(i);
                }
            }
        }
        for port in a.inputs.keys().chain(a.outputs.keys()) {
            if !p.rename.contains_key(port) {
                return Err(format!("missing match for top port {port}"));
            }
        }
        Ok(())
    }

    pub fn describe(
        &self,
        top: &str,
        name: &str,
        bits: usize,
        cnf: Option<(usize, usize)>,
    ) -> Res<()> {
        let id = format!("{top}.{name}");
        for (cmd, pattern) in &self.inspect {
            if matches_pattern(pattern, &id)? || matches_pattern(pattern, name)? {
                if cmd == "stat" {
                    if let Some((n, m)) = cnf {
                        println!("c partition {id} goals={bits} variables={n} clauses={m}");
                    } else {
                        println!("c partition {id} output_bits={bits}");
                    }
                } else {
                    println!("{id}");
                }
            }
        }
        Ok(())
    }

    // After matching, a retained memory needs a backend capable
    // of carrying it. SAT does not take such partitions. The SBY
    // xprop path cannot transform an unlowered memory cell either.
    pub fn check_memories(&mut self, f: &Logic, gold: &Design, gate: &Design) -> Res<()> {
        if self.memory_mode == [None, None] {
            return Ok(());
        }
        for (i, side) in [gold, gate].into_iter().enumerate() {
            if self.memory_mode[i] == Some(true) {
                continue;
            }
            let Some(id) = side.indexed_memory(f)? else {
                continue;
            };
            let role = if i == 0 { "gold" } else { "gate" };
            let mut xprop = false;
            self.strategies.retain(|s| {
                if s.engine == "sat" {
                    return false;
                }
                if s.engine == "sby" && s.limits.get("xprop").is_none_or(|v| v == "on") {
                    xprop = true;
                    return false;
                }
                true
            });
            if self.strategies.is_empty() {
                return Err(if xprop {
                    format!("Unhandled cell {role}.{id} ($mem_v2) in xprop. Map the memory before proving")
                } else {
                    format!("No configured strategy supports partition with memory {role}.{id}. Apply memory_map")
                });
            }
            eprintln!("> INFO: [eqy] retained memory {role}.{id}, selected compatible strategy");
        }
        Ok(())
    }

    pub fn eligible(&self, top: &str, name: &str) -> Res<Vec<&Strategy>> {
        let mut list = vec![];
        for s in &self.strategies {
            if s.applies(top, name, "pin")? {
                return Ok(vec![s]);
            }
            if s.applies(top, name, "apply")? {
                list.push(s);
            }
        }
        if list.is_empty() {
            return Err(format!("no strategy applies to {name}"));
        }
        Ok(list)
    }
}

// A partition of observable outputs can always be checked using its full input
// cones. Internal matches are useful only after an independent implication proof.
pub fn partitions(
    f: &Logic,
    p: &Plan,
    a: &Design,
    x: &Frame,
    y: &Frame,
    conditions: &[Lit],
) -> Res<BTreeMap<String, Vec<Lit>>> {
    let mut names = BTreeSet::new();
    let mut bits = BTreeMap::<String, Word>::new();
    for name in a.outputs.keys() {
        let w = &x.signals[name];
        names.insert(name.clone());
        bits.insert(name.clone(), w.clone());
    }
    let mut force_split = BTreeSet::new();
    let mut joined = BTreeSet::new();
    let mut assigned = BTreeMap::<String, String>::new();
    let mut frozen = BTreeSet::new();
    let mut excluded = BTreeSet::new();
    let mut bound = BTreeSet::new();
    let mut cuts = BTreeSet::new();
    let mut universe = names.clone();
    universe.extend(p.rules.links.keys().cloned());
    for row in &p.rules.groups {
        let op = &*row[0];
        let pattern = if op == "name" { &row[2] } else { &row[1] };
        let selections = mapped(pattern, None, &universe)?;
        let mut affected = BTreeSet::new();
        for (key, _) in selections {
            if let Some(forbid) = op.strip_prefix("no") {
                excluded.insert((forbid.to_string(), key));
                continue;
            }
            if excluded.contains(&(op.to_string(), key.clone())) {
                continue;
            }
            if op == "bind" {
                bound.insert(key);
                continue;
            }
            if !bits.contains_key(&key) {
                if let Some(internal) = x.signals.get(&key) {
                    if !bound.contains(&key) {
                        cuts.insert(key.clone());
                    }
                    for (pin, w) in &bits {
                        if f.cone_intersects(w, internal) {
                            affected.insert(pin.clone());
                        }
                    }
                }
            } else {
                affected.insert(key);
            }
        }
        if op != "name" && row.len() == 3 {
            for (_, rhs) in mapped(pattern, Some(&row[2]), &universe)? {
                for (name, _) in mapped(&rhs, None, &names)? {
                    affected.insert(name);
                }
            }
        }
        affected.retain(|k| !frozen.contains(k));
        if affected.is_empty() {
            continue;
        }
        let first = affected.first().unwrap().clone();
        match op {
            "solo" => force_split.extend(affected),
            "final" => frozen.extend(affected),
            "join" | "solo-join" => joined.extend(affected),
            "name" | "merge" | "path" | "sticky" | "group" | "solo-group" | "amend" | "ramend" => {
                let group = if op == "name" {
                    row[1].clone()
                } else {
                    assigned.get(&first).cloned().unwrap_or(first)
                };
                let old: BTreeSet<_> = affected
                    .iter()
                    .filter_map(|k| assigned.get(k).cloned())
                    .collect();
                for (key, g) in assigned.iter_mut() {
                    if old.contains(g) && !frozen.contains(key) {
                        *g = group.clone();
                    }
                }
                for pin in affected {
                    assigned.insert(pin, group.clone());
                }
            }
            _ => {}
        }
    }
    if p.rules.insbuf {
        for (lhs, rhs) in &p.rules.links {
            if !bound.contains(lhs) && lhs != rhs {
                cuts.insert(lhs.clone());
            }
        }
    }
    let mut premises = conditions.to_vec();
    for id in cuts {
        let (Some(v), Some(other)) = (x.signals.get(&id), y.signals.get(&p.rules.links[&id]))
        else {
            continue;
        };
        if v.len() != other.len() || v.iter().chain(other).any(|b| b.one == 0) {
            continue;
        }
        let same = f.same(v, other, p.gold_x);
        if same == crate::logic::T {
            continue;
        }
        let mut obligation = premises.clone();
        obligation.push(-same);
        if matches!(
            equiv::test(f, &obligation, p.deadline)?,
            Verdict::Refuted(_)
        ) {
            premises.push(same);
            println!("c proved internal relation {id}");
        } else {
            println!("c retaining complete cone for {id}");
        }
    }
    let mut groups = BTreeMap::<String, Lit>::new();
    for (pin, v) in bits {
        let other = &y.signals[p.other_name(&pin)];
        if (force_split.contains(&pin) || p.rules.splitnets)
            && !joined.contains(&pin)
            && !assigned.contains_key(&pin)
        {
            for (i, (a, b)) in v.iter().zip(other).enumerate() {
                // A user-defined partition can already have this bit name.
                // Neither obligation may replace the other.
                let fail = groups.entry(format!("{pin}[{i}]")).or_insert(F);
                *fail = f.or(*fail, -f.same(&[*a], &[*b], p.gold_x));
            }
        } else {
            let key = assigned.get(&pin).unwrap_or(&pin);
            let entry = groups.entry(key.clone()).or_insert(F);
            *entry = f.or(*entry, -f.same(&v, other, p.gold_x));
        }
    }
    Ok(groups
        .into_iter()
        .map(|(id, fail)| {
            let mut item = premises.clone();
            item.push(fail);
            (id, item)
        })
        .collect())
}

// Check complete output cones. Work in batches so that only jobs live in
// the current worker group need independent CNF databases at the same time.
pub fn schedule(f: &Logic, p: &Plan, jobs: &BTreeMap<String, Vec<Lit>>) -> Res<(bool, bool)> {
    let mut mismatch = false;
    let mut unknown = false;
    let mut index = String::new();
    let mut report = String::new();
    let list: Vec<_> = jobs.iter().enumerate().collect();
    for batch in list.chunks(p.rules.workers.max(1)) {
        let mut queue = Vec::new();
        for &(i, (name, problem)) in batch {
            let plans = p.rules.eligible(&p.top, name)?;
            let (n, formula) = f.formula(problem);
            p.rules
                .describe(&p.top, name, problem.len(), Some((n, formula.len())))?;
            index.push_str(&format!("p{i} {name}\n"));
            if let Some(dir) = &p.rules.directory {
                let cnf = crate::logic::dimacs(n, &formula);
                std::fs::write(dir.join(format!("p{i}.cnf")), &cnf).map_err(|e| e.to_string())?;
                if let Some(old) = p
                    .rules
                    .previous
                    .as_ref()
                    .filter(|_| !p.rules.setup && plans.iter().any(|s| s.native()))
                {
                    let mut invalidated = false;
                    for pattern in &p.rules.purge {
                        for s in &plans {
                            invalidated |=
                                matches_pattern(pattern, &format!("{}.{name}/{}", p.top, s.name))?
                                    || matches_pattern(pattern, name)?;
                        }
                    }
                    let read = |suffix: &str| -> Option<String> {
                        let path = old.join(format!("p{i}.{suffix}"));
                        let info = path.symlink_metadata().ok()?;
                        if info.file_type().is_file() && info.len() <= 64 * 1024 * 1024 {
                            std::fs::read_to_string(path).ok()
                        } else {
                            None
                        }
                    };
                    // A saved PASS flag is never sufficient. Reconstruct the
                    // current formula and independently replay the old trace.
                    if !invalidated && read("cnf").as_ref() == Some(&cnf) {
                        if let Some(trace) = read("drup")
                            .filter(|t| crate::proof::verify("drup", n, &formula, t).is_ok())
                        {
                            std::fs::write(dir.join(format!("p{i}.drup")), trace)
                                .map_err(|e| e.to_string())?;
                            std::fs::write(dir.join(format!("p{i}.status")), "PASS\n")
                                .map_err(|e| e.to_string())?;
                            let line = format!("c partition {name} PASS rechecked DRUP\n");
                            print!("{line}");
                            report.push_str(&line);
                            continue;
                        }
                    }
                }
            }
            if !p.rules.setup {
                queue.push((i, name, plans, n, formula, problem));
            }
        }
        let results = std::thread::scope(|scope| {
            let mut handles = vec![];
            for (i, name, plans, n, formula, problem) in queue {
                let deadline = p.deadline;
                handles.push(scope.spawn(move || -> Res<_> {
                    let mut log = String::new();
                    let mut status = Verdict::Open;
                    for s in plans {
                        let backend = match s.engine.as_str() {
                            "sat" => "native-cdcl",
                            "sby" if s.native() => "native-cdcl",
                            "imctk" if s.native() => "native-cdcl",
                            "dummy" => {
                                log.push_str(&format!("c {name} {} SKIP\n", s.name));
                                continue;
                            }
                            _ => {
                                log.push_str(&format!(
                                    "c {name} {} unavailable {}\n",
                                    s.name, s.engine
                                ));
                                continue;
                            }
                        };
                        let mut until = deadline;
                        if let Some(budget) = s.timeout() {
                            let local = Instant::now() + budget;
                            until = Some(until.map_or(local, |old| old.min(local)));
                        }
                        status = crate::sat::checked(n, &formula, until)?;
                        log.push_str(&format!(
                            "c strategy {} requested={} backend={backend} partition {name} {}\n",
                            s.name,
                            s.engine,
                            match &status {
                                Verdict::Model(_) => "FAIL",
                                Verdict::Refuted(_) => "PASS",
                                Verdict::Open => "UNKNOWN",
                            }
                        ));
                        if !matches!(status, Verdict::Open) {
                            break;
                        }
                    }
                    Ok((i, name, problem, log, status))
                }));
            }
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .map_err(|_| "partition worker failed".to_string())?
                })
                .collect::<Res<Vec<_>>>()
        })?;
        for (i, name, problem, log, status) in results {
            print!("{log}");
            report.push_str(&log);
            let verdict = match status {
                Verdict::Refuted(trace) => {
                    if let Some(dir) = &p.rules.directory {
                        std::fs::write(dir.join(format!("p{i}.drup")), crate::sat::lines(&trace))
                            .map_err(|e| e.to_string())?;
                    }
                    "PASS"
                }
                Verdict::Model(mut values) => {
                    f.replay(&mut values, problem)?;
                    mismatch = true;
                    "FAIL"
                }
                Verdict::Open => {
                    unknown = true;
                    "UNKNOWN"
                }
            };
            println!("c partition {name} {verdict}");
            if let Some(dir) = &p.rules.directory {
                std::fs::write(dir.join(format!("p{i}.status")), format!("{verdict}\n"))
                    .map_err(|e| e.to_string())?;
            }
        }
    }
    if let Some(dir) = &p.rules.directory {
        std::fs::write(dir.join("partition.list"), index).map_err(|e| e.to_string())?;
        std::fs::write(dir.join("strategies.log"), report).map_err(|e| e.to_string())?;
    }
    Ok((mismatch, unknown))
}

impl Strategy {
    pub fn timeout(&self) -> Option<Duration> {
        self.limits
            .get("option timeout")
            .or_else(|| self.limits.get("timeout"))
            .and_then(|v| v.parse().ok())
            .filter(|&n| n != 0)
            .map(Duration::from_secs)
    }
    pub fn native(&self) -> bool {
        match self.engine.as_str() {
            "sat" => true,
            "sby" => self.limits.get("engine").is_none_or(|s| {
                matches!(
                    s.as_str(),
                    "abc pdr -r" | "smtbmc" | "smtbmc bitwuzla" | "smtbmc boolector" | "smtbmc z3"
                )
            }),
            "imctk" => !self.limits.keys().any(|key| {
                matches!(
                    key.as_str(),
                    "rarity_sim_rounds" | "window_min" | "window_max"
                )
            }),
            _ => false,
        }
    }
}
