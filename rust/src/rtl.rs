//! Syntax tree for the source subset. All modules are parsed before elaboration.
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

pub type Res<T> = Result<T, String>;

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Id(String),
    Unary(String, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    Choice(Box<Expr>, Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Box<Expr>, Option<(String, Box<Expr>)>),
    Join(Vec<Expr>),
    CaseKey(Box<Expr>, std::sync::Arc<Vec<Expr>>),
    Repeat(Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
}

pub type Range = Option<(Expr, Expr)>;

#[derive(Clone)]
pub struct Decl {
    pub signed: bool,
    // Only an untyped, unranged parameter inherits the sign of the
    // final expression, including a parent instance override.
    pub inherit_sign: bool,
    pub kind: String,
    pub name: String,
    pub packed: Range,
    pub rows: Range,
    pub inner: Range,
    pub init: Option<Expr>,
}

#[derive(Clone)]
pub enum Action {
    List(Vec<Action>),
    Assign(Expr, Expr, bool),
    Branch(Expr, Box<Action>, Box<Action>),
    Loop(String, Expr, Expr, Expr, Box<Action>, Option<String>),
    Declare(Decl),
    Property(bool, Expr),
    Instance(String, String, Vec<(String, Expr)>, Vec<(String, Expr)>),
    InstanceArray(Box<Action>, Box<(Expr, Expr)>),
    // The flag preserves the always_comb prohibition on inferred
    // storage. An empty event list alone also describes always @*.
    Active(Vec<(String, bool)>, Box<Action>, bool),
    Start(Box<Action>),
    Reject(String),
    Covered(Vec<Expr>, Box<Action>),
}

#[derive(Clone)]
pub struct Process {
    pub events: Vec<(String, bool)>,
    pub code: Action,
}

#[derive(Clone)]
pub struct Module {
    pub names: Vec<Decl>,
    pub opaque: bool,
    pub nba_feedback: Option<String>,
    pub body: Vec<Action>,
    pub start: Vec<Action>,
    pub synchronous: Vec<Process>,
    pub active_positions: BTreeMap<usize, usize>,
    pub functions: BTreeMap<String, (Range, Vec<Decl>, Action, bool)>,
}

fn uncomment(text: &str) -> Res<String> {
    let mut out = String::new();
    let mut rest = text;
    while !rest.is_empty() {
        if rest.starts_with("//") {
            rest = rest.split_once('\n').map_or("", |(_, tail)| tail);
            out.push('\n');
        } else if rest.starts_with("/*") {
            rest = rest[2..].split_once("*/").ok_or("unclosed comment")?.1;
            out.push(' ');
        } else if rest.starts_with("(*") && !rest[2..].trim_start().starts_with(')') {
            let (attr, tail) = rest[2..].split_once("*)").ok_or("unclosed attribute")?;
            rest = tail;
            if attr.split(',').any(|part| part.trim() == "full_case") {
                out.push_str(" $full_case ");
            }
            for field in attr.split(',') {
                if let Some((key, value)) = field.split_once('=') {
                    if key.trim() == "init" {
                        out.push_str(&format!(" $init_attr ({value}) "));
                    }
                }
            }
            for symbol in ["anyconst", "anyseq", "anyinit", "blackbox"] {
                if attr.split(',').any(|p| p.trim() == symbol) {
                    out.push_str(&format!(" ${symbol}_attr "));
                }
            }
            out.push(' ');
        } else {
            let c = rest.chars().next().unwrap();
            out.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    Ok(out)
}

// A sized or unsized base token may be separated from the value
// by whitespace or a macro expansion. A sign precedes the size.
fn needs_digits(token: &str) -> bool {
    let Some((size, suffix)) = token.split_once('\'') else {
        return false;
    };
    size.bytes().all(|b| b.is_ascii_digit() || b == b'_')
        && matches!(
            suffix.as_bytes(),
            [b'd' | b'D' | b'h' | b'H' | b'b' | b'B' | b'o' | b'O']
                | [
                    b's' | b'S',
                    b'd' | b'D' | b'h' | b'H' | b'b' | b'B' | b'o' | b'O'
                ]
        )
}

fn lex(text: &str) -> Res<Vec<String>> {
    let mut tokens = Vec::new();
    let mut s = text.trim_start();
    while !s.is_empty() {
        let first = s.as_bytes()[0];
        if !first.is_ascii() {
            return Err("non-ASCII token".into());
        }
        let n = if first == b'"' {
            let mut quoted = true;
            let mut end = 0;
            let mut escape = false;
            for (i, b) in s.bytes().enumerate().skip(1) {
                if !escape && b == b'"' {
                    quoted = false;
                    end = i + 1;
                    break;
                }
                escape = !escape && b == b'\\';
            }
            if quoted {
                return Err("unterminated string".into());
            }
            end
        } else if first.is_ascii_alphanumeric() || b"_'$".contains(&first) {
            s.bytes()
                .take_while(|ch| ch.is_ascii_alphanumeric() || b"_'$".contains(ch))
                .count()
        } else if first == b'\\' {
            s.bytes().take_while(|ch| !ch.is_ascii_whitespace()).count()
        } else {
            [
                "===", "!==", "<<<", ">>>", "<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "+:",
                "-:", "~&", "~|", "^~", "~^", "++", "--", "**",
            ]
            .iter()
            .find(|t| s.starts_with(**t))
            .map_or(1, |t| t.len())
        };
        let mut end = n;
        if s[..n].contains('\'') {
            while end < s.len()
                && (s.as_bytes()[end] == b'?'
                    || s.as_bytes()[end].is_ascii_alphanumeric()
                    || s.as_bytes()[end] == b'_')
            {
                end += 1;
            }
        }
        let token = s[..end].to_string();
        if tokens.last().is_some_and(|v: &String| needs_digits(v)) && token != "`" {
            if matches!(token.as_str(), "-" | "+") {
                return Err("place the sign before the sized literal".into());
            }
            tokens.last_mut().unwrap().push_str(&token);
        } else {
            tokens.push(token);
        }
        s = s[end..].trim_start();
    }
    Ok(tokens)
}

// No implicit include search or command execution.
pub(crate) fn unit(
    src: &str,
    names: &BTreeMap<String, String>,
    macros: &mut BTreeMap<String, String>,
    depth: usize,
) -> Res<Vec<String>> {
    if depth > 16 {
        return Err("include depth".into());
    }
    let mut output = vec![];
    let mut enabled = vec![true];
    for line in uncomment(src)?
        .replace("\\\r\n", " ")
        .replace("\\\n", " ")
        .lines()
        .map(str::trim)
    {
        let mut fields = line.split_whitespace();
        let Some(key) = fields.next() else { continue };
        let active = *enabled.last().unwrap();
        match key {
            "`ifdef" | "`ifndef" => {
                let present = macros.contains_key(fields.next().ok_or("missing macro name")?);
                enabled.push(active && (present == (key == "`ifdef")));
            }
            "`else" if enabled.len() > 1 => {
                let k = enabled.len() - 1;
                enabled[k] = enabled[k - 1] && !enabled[k];
            }
            "`endif" if enabled.len() > 1 => {
                enabled.pop();
            }
            _ if !active => {}
            "`default_nettype" | "`resetall" => {
                let value = if key == "`resetall" {
                    "wire"
                } else {
                    fields.next().ok_or("missing net type")?
                };
                if !matches!(value, "none" | "wire") {
                    return Err("unsupported default net type".into());
                }
                output.push(format!("`default_nettype_{value}"));
            }
            "`timescale" | "`celldefine" | "`endcelldefine" => {}
            "`include" => {
                let path = fields
                    .next()
                    .ok_or("expected include name")?
                    .trim_matches('"');
                let body = names
                    .get(path)
                    .ok_or_else(|| format!("missing header {path}"))?;
                output.extend(unit(body, names, macros, depth + 1)?);
            }
            "`define" => {
                let name = fields.next().ok_or("expected define")?;
                if let Some((base, _)) = name.split_once('(') {
                    let tail = &line[line.find('(').unwrap() + 1..];
                    let (parameters, body) = tail.split_once(')').ok_or("macro arguments")?;
                    macros.insert(base.to_owned(), format!("@params({parameters}) {body}"));
                } else {
                    macros.insert(name.to_owned(), fields.collect::<Vec<_>>().join(" "));
                }
            }
            "`undef" => {
                macros.remove(fields.next().ok_or("expected undef")?);
            }
            _ => {
                let mut it = lex(line)?.into_iter();
                while let Some(tok) = it.next() {
                    if tok == "`" {
                        let mut name = it.next().ok_or("missing macro")?;
                        let suffix = if let Some(k) = name.find('\'') {
                            name.split_off(k)
                        } else {
                            String::new()
                        };
                        let body = macros
                            .get(&name)
                            .ok_or_else(|| format!("undefined macro {name}"))?;
                        if let Some(rest) = body.strip_prefix("@params(") {
                            let (args, expr) = rest.split_once(')').unwrap();
                            if it.next().as_deref() != Some("(") {
                                return Err("macro call".into());
                            }
                            let mut actual: Vec<Vec<String>> = vec![Vec::new()];
                            let mut nested = 0;
                            loop {
                                let item = it.next().ok_or("unfinished macro")?;
                                match item.as_str() {
                                    "(" | "[" | "{" => nested += 1,
                                    ")" if nested == 0 => break,
                                    ")" | "]" | "}" => nested -= 1,
                                    "," if nested == 0 => {
                                        actual.push(vec![]);
                                        continue;
                                    }
                                    _ => {}
                                }
                                if item == "`" {
                                    let arg = it.next().ok_or("missing nested macro")?;
                                    let body = macros.get(&arg).ok_or("undefined nested macro")?;
                                    if body.starts_with("@params(") {
                                        return Err("nested parameter macro".into());
                                    }
                                    let mut values = lex(body)?;
                                    let row = actual.last_mut().unwrap();
                                    if row.last().is_some_and(|v| needs_digits(v))
                                        && !values.is_empty()
                                    {
                                        row.last_mut().unwrap().push_str(&values.remove(0));
                                    }
                                    row.extend(values);
                                } else {
                                    actual.last_mut().unwrap().push(item);
                                }
                            }
                            let params: Vec<_> = args.split(',').map(str::trim).collect();
                            if actual.len() != params.len() {
                                return Err("macro argument count".into());
                            }
                            for t in lex(expr)? {
                                if let Some(j) = params.iter().position(|&p| p == t) {
                                    output.extend(actual[j].clone());
                                } else {
                                    output.push(t);
                                }
                            }
                        } else {
                            let mut replacement = lex(body)?;
                            for _ in 0..32 {
                                let Some(i) = replacement.iter().position(|w| w == "`") else {
                                    break;
                                };
                                let next = macros
                                    .get(replacement.get(i + 1).ok_or("incomplete nested macro")?)
                                    .ok_or("missing nested macro")?;
                                replacement.splice(i..=i + 1, lex(next)?);
                                if replacement.len() > 20000 {
                                    return Err("macro expansion limit".into());
                                }
                            }
                            if output.last().is_some_and(|s| needs_digits(s))
                                && !replacement.is_empty()
                            {
                                output.last_mut().unwrap().push_str(&replacement.remove(0));
                            }
                            if !suffix.is_empty() {
                                replacement
                                    .last_mut()
                                    .ok_or("empty sized macro")?
                                    .push_str(&suffix);
                            }
                            output.extend(replacement);
                        }
                    } else {
                        output.push(tok);
                    }
                }
            }
        }
        if output.len() > 600_000 {
            return Err("source token limit".into());
        }
    }
    if enabled.len() != 1 {
        return Err("unterminated conditional".into());
    }
    Ok(output)
}

// Only a full-word assignment shared by all case arms can supply the
// synthesis don't-care fallback. A partial write cannot waive other bits.
fn arm_targets(a: &Action) -> BTreeMap<String, bool> {
    match a {
        Action::Assign(Expr::Id(id), _, later) => BTreeMap::from([(id.clone(), *later)]),
        Action::List(actions) => actions.iter().flat_map(arm_targets).collect(),
        // Nested case arms still have to prove their own exhaustiveness.
        // This reports the written words for the enclosing full_case only.
        Action::Covered(_, body) => arm_targets(body),
        Action::Branch(_, yes, no) => {
            let mut targets = arm_targets(yes);
            let other = arm_targets(no);
            targets.retain(|key, v| other.get(key) == Some(v));
            targets
        }
        _ => BTreeMap::new(),
    }
}

// For combinational synthesis a final assignment on each control path
// cannot affect a later read in the same activation. Keep earlier NBAs
// intact so the evaluator rejects unsupported scheduling rather than
// silently exposing a value too soon.
fn final_writes(action: &mut Action) {
    match action {
        Action::Assign(_, _, deferred) => *deferred = false,
        Action::List(items) => {
            if let Some(last) = items.last_mut() {
                final_writes(last);
            }
        }
        Action::Branch(_, yes, no) => {
            final_writes(yes);
            final_writes(no);
        }
        Action::Covered(_, body) => final_writes(body),
        _ => {}
    }
}

// Respect reads after nonblocking writes in combinational processes.
fn write_only_nbas(action: &mut Action) -> Option<String> {
    use std::collections::BTreeSet;
    fn scan(e: &Expr, read: &mut BTreeSet<String>) {
        match e {
            Expr::Id(n) => {
                read.insert(n.clone());
            }
            Expr::Unary(_, a) | Expr::CaseKey(a, _) => scan(a, read),
            Expr::Choice(c, x, y) => {
                scan(c, read);
                scan(x, read);
                scan(y, read);
            }
            Expr::Binary(_, x, y) | Expr::Repeat(x, y) => {
                scan(x, read);
                scan(y, read);
            }
            Expr::Join(items) => {
                for x in items {
                    scan(x, read);
                }
            }
            Expr::Slice(x, i, r) => {
                scan(x, read);
                scan(i, read);
                if let Some((_, n)) = r {
                    scan(n, read);
                }
            }
            // A local function can read a free signal from its module.
            Expr::Call(..) => {
                read.insert(String::new());
            }
        }
    }
    // A blocking default followed by a deferred write under a test of
    // the same variable can re-enter an implicit sensitivity list forever.
    // Inspect the procedural order before lowering NBAs for synthesis.
    fn feedback(
        a: &Action,
        defaults: &mut BTreeSet<String>,
        tests: &BTreeSet<String>,
    ) -> Option<String> {
        match a {
            Action::List(items) => {
                for item in items {
                    if let Some(id) = feedback(item, defaults, tests) {
                        return Some(id);
                    }
                }
            }
            Action::Assign(Expr::Id(id), _, false) => {
                defaults.insert(id.clone());
            }
            Action::Assign(Expr::Id(id), _, true)
                if defaults.contains(id) && tests.contains(id) =>
            {
                return Some(id.clone());
            }
            Action::Branch(test, yes, no) => {
                let mut local = tests.clone();
                scan(test, &mut local);
                return feedback(yes, &mut defaults.clone(), &local)
                    .or_else(|| feedback(no, &mut defaults.clone(), &local));
            }
            Action::Loop(_, _, _, _, body, _) | Action::Covered(_, body) => {
                return feedback(body, defaults, tests)
            }
            _ => {}
        }
        None
    }
    // Work backwards through each path. An NBA can use the synthesis
    // assignment order only if no later operand observes that pending value.
    fn visit(a: &mut Action, live: &mut BTreeSet<String>) {
        match a {
            Action::List(xs) => {
                // As in synthesis, a later unconditional assignment to
                // the whole word replaces an earlier scheduled default.
                for i in (0..xs.len()).rev() {
                    if let Action::Assign(Expr::Id(n), _, true) = &xs[i] {
                        if let Some(Action::Assign(Expr::Id(dest), rhs, false)) = xs.get(i + 1) {
                            let mut seen = BTreeSet::new();
                            scan(rhs, &mut seen);
                            if n == dest && !seen.contains(n) && !seen.contains("") {
                                xs.remove(i);
                                continue;
                            }
                        }
                    }
                    visit(&mut xs[i], live);
                }
            }
            Action::Branch(c, yes, no) => {
                let mut other = live.clone();
                visit(yes, live);
                visit(no, &mut other);
                live.extend(other);
                scan(c, live);
            }
            Action::Covered(tests, a) => {
                visit(a, live);
                for c in tests {
                    scan(c, live);
                }
            }
            Action::Assign(lhs, rhs, later) => {
                if let Expr::Id(n) = lhs {
                    if !live.contains(n) && !live.contains("") {
                        *later = false;
                    }
                    if !*later {
                        live.remove(n);
                    }
                } else {
                    scan(lhs, live);
                }
                scan(rhs, live);
            }
            // Loop-carried dependencies need a fixed point. Leave them
            // scheduled unless they were already blocking.
            _ => {
                live.insert(String::new());
            }
        }
    }
    let risk = feedback(action, &mut BTreeSet::new(), &BTreeSet::new());
    visit(action, &mut BTreeSet::new());
    risk
}

struct Reader {
    ts: Vec<String>,
    i: usize,
    tasks: BTreeMap<String, (Vec<Decl>, Action)>,
    packed_stride: BTreeMap<String, Expr>,
    implicit: bool,
    functions: BTreeMap<String, (Range, Vec<Decl>, Action, bool)>,
}

impl Reader {
    fn peek(&self) -> &str {
        self.ts.get(self.i).map_or("", String::as_str)
    }
    fn pop(&mut self) -> Res<String> {
        let t = self.ts.get(self.i).ok_or("unexpected end of RTL")?.clone();
        self.i += 1;
        Ok(t)
    }
    fn eat(&mut self, t: &str) -> bool {
        if self.peek() != t {
            return false;
        }
        self.i += 1;
        true
    }
    fn expect(&mut self, t: &str) -> Res<()> {
        if self.eat(t) {
            Ok(())
        } else {
            Err(format!(
                "expected {t}, found {} near token {}",
                self.peek(),
                self.i
            ))
        }
    }
    fn name(&mut self) -> Res<String> {
        let t = self.pop()?;
        if t.starts_with(|c: char| c.is_ascii_alphabetic() || "_$\\".contains(c)) {
            Ok(t)
        } else {
            Err(format!("expected identifier, found {t}"))
        }
    }

    fn list(&mut self, end: &str) -> Res<Vec<Expr>> {
        let mut args = vec![];
        if self.eat(end) {
            return Ok(args);
        }
        loop {
            args.push(self.expr(0)?);
            if self.eat(end) {
                return Ok(args);
            }
            self.expect(",")?;
        }
    }

    fn atom(&mut self) -> Res<Expr> {
        let head = self.pop()?;
        let head_is_concat = head == "{";
        let mut e = match head.as_str() {
            "(" => {
                let v = self.expr(0)?;
                self.expect(")")?;
                v
            }
            "{" => {
                let x = self.expr(0)?;
                if self.eat("{") {
                    let items = self.list("}")?;
                    self.expect("}")?;
                    Expr::Repeat(Box::new(x), Box::new(Expr::Join(items)))
                } else {
                    let mut items = vec![x];
                    while self.eat(",") {
                        items.push(self.expr(0)?);
                    }
                    self.expect("}")?;
                    Expr::Join(items)
                }
            }
            "!" | "~" | "-" | "+" | "&" | "|" | "^" | "~&" | "~|" | "^~" | "~^" => {
                Expr::Unary(head, Box::new(self.atom()?))
            }
            "$pow" if self.eat("(") => {
                let mut args = self.list(")")?;
                if args.len() != 2 {
                    return Err("expected two power arguments".into());
                }
                let b = args.pop().unwrap();
                Expr::Binary("**".into(), Box::new(args.pop().unwrap()), Box::new(b))
            }
            _ if self.eat("(") => Expr::Call(head, self.list(")")?),
            _ => Expr::Id(head),
        };
        if let Expr::Id(name) = &mut e {
            if name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
                while self.eat(".") {
                    name.push('.');
                    name.push_str(&self.name()?);
                }
            }
        }
        if self.eat("'") {
            self.expect("(")?;
            let x = self.expr(0)?;
            self.expect(")")?;
            e = Expr::Call("$width_cast".into(), vec![e, x]);
        }
        if head_is_concat && self.peek() == "[" {
            return Err("unparenthesized concatenation select is not valid RTL".into());
        }
        while self.eat("[") {
            let x = self.expr(0)?;
            let range = if self.eat("]") {
                None
            } else {
                let kind = self.pop()?;
                if !matches!(&*kind, ":" | "+:" | "-:") {
                    return Err("slice operator".into());
                }
                let y = self.expr(0)?;
                self.expect("]")?;
                Some((kind, Box::new(y)))
            };
            if let Expr::Id(name) = &e {
                if let Some(stride) = self.packed_stride.get(name).cloned() {
                    if range.is_some() {
                        return Err("packed outer part select".into());
                    }
                    let offset = Expr::Binary("*".into(), Box::new(x), Box::new(stride.clone()));
                    if self.eat("[") {
                        let bit = self.expr(0)?;
                        self.expect("]")?;
                        let index = Expr::Binary("+".into(), Box::new(offset), Box::new(bit));
                        e = Expr::Slice(Box::new(e), Box::new(index), None);
                    } else {
                        e = Expr::Slice(
                            Box::new(e),
                            Box::new(offset),
                            Some(("+:".into(), Box::new(stride))),
                        );
                    }
                    continue;
                }
            }
            if range.is_none() && self.eat(".") {
                let Expr::Id(_) = &e else {
                    return Err("generate reference must name one indexed scope".into());
                };
                let mut member = self.name()?;
                while self.eat(".") {
                    member.push('.');
                    member.push_str(&self.name()?);
                }
                e = Expr::Call(format!("$generated:{member}"), vec![e, x]);
            } else {
                e = Expr::Slice(Box::new(e), Box::new(x), range);
            }
        }
        Ok(e)
    }

    fn expr(&mut self, min: u8) -> Res<Expr> {
        let mut a = self.atom()?;
        loop {
            let level = match self.peek() {
                "||" => 1,
                "&&" => 2,
                "|" => 3,
                "^" | "~^" | "^~" => 4,
                "&" => 5,
                "==" | "!=" | "===" | "!==" => 6,
                "<" | ">" | "<=" | ">=" => 7,
                "<<" | ">>" | "<<<" | ">>>" => 8,
                "+" | "-" => 9,
                "*" | "/" | "%" => 10,
                "**" => 11,
                _ => break,
            };
            if level < min {
                break;
            }
            let op = self.pop()?;
            let b = self.expr(level + 1)?;
            a = Expr::Binary(op, Box::new(a), Box::new(b));
        }
        if min == 0 && self.eat("?") {
            let yes = self.expr(0)?;
            self.expect(":")?;
            let no = self.expr(0)?;
            a = Expr::Choice(Box::new(a), Box::new(yes), Box::new(no));
        }
        Ok(a)
    }

    fn range(&mut self) -> Res<Range> {
        if !self.eat("[") {
            return Ok(None);
        }
        let a = self.expr(0)?;
        self.expect(":")?;
        let b = self.expr(0)?;
        self.expect("]")?;
        Ok(Some((a, b)))
    }

    // A dimension following an identifier may specify an element count.
    // A packed dimension preceding the identifier still requires a range.
    fn unpacked(&mut self) -> Res<Range> {
        if !self.eat("[") {
            return Ok(None);
        }
        let left = self.expr(0)?;
        if self.eat("]") {
            if left == Expr::Id("0".into()) {
                return Err("empty array".into());
            }
            return Ok(Some((
                Expr::Id("0".into()),
                Expr::Binary("-".into(), Box::new(left), Box::new(Expr::Id("1".into()))),
            )));
        }
        self.expect(":")?;
        let right = self.expr(0)?;
        self.expect("]")?;
        Ok(Some((left, right)))
    }

    fn declarations(&mut self, end: &str) -> Res<Vec<Decl>> {
        let mut all = vec![];
        let mut kind = String::new();
        let mut size = None;
        let mut stride = None;
        let mut signed = false;
        let mut inherit_sign = false;
        loop {
            if matches!(
                self.peek(),
                "input"
                    | "output"
                    | "inout"
                    | "wire"
                    | "reg"
                    | "logic"
                    | "bit"
                    | "parameter"
                    | "localparam"
                    | "genvar"
                    | "integer"
                    | "int"
            ) {
                kind = self.pop()?;
                if kind == "bit" {
                    kind = "logic".into();
                }
                let mut integer = matches!(kind.as_str(), "integer" | "int" | "genvar");
                let mut scalar = false;
                let mut unsigned = false;
                while matches!(
                    self.peek(),
                    "wire" | "reg" | "logic" | "bit" | "unsigned" | "integer" | "int"
                ) {
                    integer |= matches!(self.peek(), "int" | "integer");
                    scalar |= matches!(self.peek(), "bit" | "logic" | "reg" | "wire");
                    unsigned |= self.peek() == "unsigned";
                    self.i += 1;
                }
                signed = self.eat("signed") || integer && !unsigned;
                size = if integer {
                    Some((Expr::Id("31".into()), Expr::Id("0".into())))
                } else {
                    self.range()?
                };
                // A parameter with an explicit scalar type has width
                // one, not the natural width of its initializer.
                if scalar && size.is_none() && matches!(kind.as_str(), "parameter" | "localparam") {
                    size = Some((Expr::Id("0".into()), Expr::Id("0".into())));
                }
                inherit_sign = matches!(kind.as_str(), "parameter" | "localparam")
                    && !unsigned
                    && !signed
                    && size.is_none();
                stride = None;
                if self.peek() == "[" {
                    let Some((outer, Expr::Id(lo))) = size else {
                        return Err("outer packed range".into());
                    };
                    let Some((inner, Expr::Id(base))) = self.range()? else {
                        return Err("inner packed range".into());
                    };
                    if lo != "0" || base != "0" {
                        return Err("expected descending zero-based packed dimensions".into());
                    }
                    let count =
                        |hi| Expr::Binary("+".into(), Box::new(hi), Box::new(Expr::Id("1".into())));
                    let width = count(inner);
                    let bits =
                        Expr::Binary("*".into(), Box::new(count(outer)), Box::new(width.clone()));
                    size = Some((
                        Expr::Binary("-".into(), Box::new(bits), Box::new(Expr::Id("1".into()))),
                        Expr::Id("0".into()),
                    ));
                    stride = Some(width);
                }
            }
            if kind.is_empty() {
                return Err("expected ANSI declaration".into());
            }
            let name = self.name()?;
            if let Some(width) = &stride {
                self.packed_stride.insert(name.clone(), width.clone());
            }
            let rows = self.unpacked()?;
            if stride.is_some() && rows.is_some() {
                return Err("packed matrix with unpacked rows".into());
            }
            let inner = self.unpacked()?;
            let init = if self.eat("=") {
                Some(self.expr(0)?)
            } else {
                None
            };
            all.push(Decl {
                signed,
                inherit_sign,
                kind: kind.clone(),
                name,
                packed: size.clone(),
                rows,
                inner,
                init,
            });
            if self.eat(end) {
                return Ok(all);
            }
            self.expect(",")?;
            if end == ")" && self.eat(end) {
                return Ok(all);
            }
        }
    }

    fn group(&mut self, end: &str) -> Res<Action> {
        if self.eat(":") {
            self.name()?;
        }
        let mut body = vec![];
        while !self.eat(end) {
            body.push(self.statement()?);
        }
        if self.eat(":") {
            self.name()?;
        }
        Ok(Action::List(body))
    }

    // A named branch creates a lexical scope for its declarations.
    // The enclosing generator binds the numeric index separately.
    fn branch_body(&mut self) -> Res<Action> {
        let label = if self.peek() == "begin" && self.ts.get(self.i + 1).is_some_and(|v| v == ":") {
            self.ts.get(self.i + 2).cloned()
        } else {
            None
        };
        let Some(label) = label else { return self.statement() };
        // Functions declared here capture this block, even when an outer
        // declaration has the same name. Restore the outer table afterwards.
        let outer = std::mem::take(&mut self.functions);
        let mut body = self.statement()?;
        let functions = std::mem::replace(&mut self.functions, outer);
        {
            let mut names = BTreeMap::new();
            if let Action::List(parts) = &body {
                for part in parts {
                    if let Action::List(decls) = part {
                        for stmt in decls {
                            if let Action::Declare(d) = stmt {
                                names.insert(d.name.clone(), format!("{label}.{}", d.name));
                            }
                        }
                    }
                }
            }
            for id in functions.keys() {
                names.insert(id.clone(), format!("{label}.{id}"));
            }
            for (id, (mut width, mut vars, mut code, signed)) in functions {
                crate::hierarchy::bind_function(&mut width, &mut vars, &mut code, &names);
                if self.functions.insert(names[&id].clone(), (width, vars, code, signed)).is_some() {
                    return Err("duplicate scoped function".into());
                }
            }
            if !names.is_empty() {
                crate::hierarchy::statement(&mut body, &names);
            }
        }
        Ok(body)
    }

    fn sensitivity(&mut self) -> Res<Vec<(String, bool)>> {
        let style = self.pop()?;
        let mut events = vec![];
        if !matches!(style.as_str(), "always_comb" | "always_latch") {
            self.expect("@")?;
            if !self.eat("*") {
                self.expect("(")?;
                if !self.eat("*") {
                    loop {
                        let which = self.pop()?;
                        let pos = match which.as_str() {
                            "posedge" => true,
                            "negedge" => false,
                            _ if events.is_empty()
                                && which
                                    .chars()
                                    .next()
                                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_') =>
                            {
                                while self.eat("or") || self.eat(",") {
                                    if matches!(self.peek(), "posedge" | "negedge") {
                                        return Err("mixed sensitivity".into());
                                    }
                                    self.name()?;
                                }
                                break;
                            }
                            _ => return Err(format!("unsupported sensitivity {which}")),
                        };
                        events.push((self.name()?, pos));
                        if !self.eat("or") && !self.eat(",") {
                            break;
                        }
                    }
                }
                self.expect(")")?;
            }
        }
        Ok(events)
    }

    fn bindings(&mut self) -> Res<Vec<(String, Expr)>> {
        self.expect("(")?;
        let mut pairs = vec![];
        if self.eat(")") {
            return Ok(pairs);
        }
        loop {
            if self.eat(".") {
                let pin = self.name()?;
                self.expect("(")?;
                if !self.eat(")") {
                    let value = self.expr(0)?;
                    // Decimal parameters with an integral value, e.g. 200.0 MHz.
                    if self.eat(".") {
                        let fraction = self.pop()?;
                        if !matches!(&value,Expr::Id(t) if t.bytes().all(|c|c.is_ascii_digit()))
                            || !fraction.bytes().all(|c| c == b'0')
                        {
                            return Err("non-integral real port or parameter".into());
                        }
                    }
                    self.expect(")")?;
                    pairs.push((pin, value));
                }
            } else {
                pairs.push((format!("#{}", pairs.len()), self.expr(0)?));
            }
            if self.eat(")") {
                break;
            }
            self.expect(",")?;
        }
        Ok(pairs)
    }

    fn statement(&mut self) -> Res<Action> {
        // A statement label precedes the begin token. A named block
        // after begin follows the normal scoped-block parser.
        if self.ts.get(self.i + 1).map(String::as_str) == Some(":")
            && self.ts.get(self.i + 2).map(String::as_str) == Some("begin")
        {
            if self.ts.get(self.i + 3).is_some_and(|s| s == ":") {
                return Err("double block label".into());
            }
            self.ts.swap(self.i, self.i + 2);
            return self.branch_body();
        }
        match self.peek() {
            "function" => {
                self.pop()?;
                self.eat("automatic");
                let signed;
                let width = if self.eat("integer") || self.eat("int") {
                    signed = !self.eat("unsigned");
                    Some((Expr::Id("31".into()), Expr::Id("0".into())))
                } else {
                    if !self.eat("logic") && !self.eat("bit") {
                        self.eat("reg");
                    }
                    signed = self.eat("signed");
                    if !signed {
                        self.eat("unsigned");
                    }
                    self.range()?
                };
                let id = self.name()?;
                let mut defs = if self.eat("(") {
                    self.declarations(")")?
                } else {
                    vec![]
                };
                self.expect(";")?;
                while matches!(
                    self.peek(),
                    "input" | "reg" | "logic" | "integer" | "localparam"
                ) {
                    defs.extend(self.declarations(";")?);
                }
                let mut actions = Vec::new();
                while !self.eat("endfunction") {
                    // A terminal return has no continuation. Refuse early
                    // exits until control flow can be represented exactly.
                    if self.eat("return") {
                        let value = self.expr(0)?;
                        self.expect(";")?;
                        self.expect("endfunction")?;
                        actions.push(Action::Assign(Expr::Id(id.clone()), value, false));
                        break;
                    }
                    actions.push(self.statement()?);
                }
                if self.eat(":") {
                    self.expect(&id)?;
                }
                let body = Action::List(actions);
                if self
                    .functions
                    .insert(id, (width, defs, body, signed))
                    .is_some()
                {
                    return Err("ambiguous function name".into());
                }
                Ok(Action::List(vec![]))
            }
            ";" => {
                self.pop()?;
                Ok(Action::List(vec![]))
            }
            "begin" | "generate" => {
                let end = if self.pop()? == "begin" {
                    "end"
                } else {
                    "endgenerate"
                };
                self.group(end)
            }
            "automatic"
                if matches!(
                    self.ts.get(self.i + 1).map(String::as_str),
                    Some("int" | "logic" | "reg" | "integer")
                ) =>
            {
                self.pop()?;
                self.statement()
            }
            "reg" | "wire" | "logic" | "bit" | "localparam" | "integer" | "genvar" | "int" => {
                Ok(Action::List(
                    self.declarations(";")?
                        .into_iter()
                        .map(Action::Declare)
                        .collect(),
                ))
            }
            "if" => {
                self.pop()?;
                self.expect("(")?;
                let cond = self.expr(0)?;
                self.expect(")")?;
                let yes = self.branch_body()?;
                let no = if self.eat("else") {
                    self.branch_body()?
                } else {
                    Action::List(vec![])
                };
                if let (Action::Assign(x, a, l), Action::Assign(y, b, r)) = (&yes, &no) {
                    if x == y && a == b && l == r {
                        return Ok(yes);
                    }
                }
                Ok(Action::Branch(cond, Box::new(yes), Box::new(no)))
            }
            "always" | "always_comb" | "always_ff" | "always_latch" => {
                let combinational = self.peek() == "always_comb";
                let clocks = self.sensitivity()?;
                Ok(Action::Active(
                    clocks,
                    Box::new(self.statement()?),
                    combinational,
                ))
            }
            "initial" => {
                self.pop()?;
                Ok(Action::Start(Box::new(self.statement()?)))
            }
            "$error" | "$finish" | "$fatal" | "$display" | "$stop" => {
                let command = self.pop()?;
                while !self.eat(";") {
                    self.pop()?;
                }
                if command == "$display" {
                    Ok(Action::List(vec![]))
                } else {
                    Ok(Action::Reject(command))
                }
            }
            "unique" | "priority" => {
                self.pop()?;
                self.statement()
            }
            "case" | "casez" | "casex" | "$full_case" => {
                let complete = self.eat("$full_case");
                let kind = self.pop()?;
                if !matches!(kind.as_str(), "case" | "casez" | "casex") {
                    return Err("full_case outside a case statement".into());
                }
                self.expect("(")?;
                let key = self.expr(0)?;
                self.expect(")")?;
                let mut arms = vec![];
                let mut fallback = Action::List(vec![]);
                let mut explicit_default = false;
                while !self.eat("endcase") {
                    if self.eat("default") {
                        explicit_default = true;
                        self.eat(":");
                        fallback = self.statement()?;
                    } else {
                        let labels = self.list(":")?;
                        if labels.is_empty() {
                            return Err("empty case item".into());
                        }
                        arms.push((labels, self.statement()?));
                    }
                }
                // The comparison type is shared by the selector and *all* items.
                // Uniform sized literals already give the same type pairwise.
                let mut labels = arms.iter().flat_map(|(items, _)| items);
                let sized = |e: &Expr| match e {
                    Expr::Id(raw) if raw.parse::<u32>().is_ok() => Some((32, true)),
                    Expr::Id(raw) => raw.split_once('\'').and_then(|(w, digits)| {
                        Some((w.parse::<usize>().ok()?, digits.starts_with(['s', 'S'])))
                    }),
                    _ => None,
                };
                let key = if let Some(first) = labels.next() {
                    let ty = sized(first);
                    if labels.all(|item| ty.is_some() && sized(item) == ty) {
                        key
                    } else {
                        let items = arms.iter().flat_map(|(values, _)| values.iter().cloned()).collect();
                        Expr::CaseKey(Box::new(key), std::sync::Arc::new(items))
                    }
                } else {
                    key
                };
                let arms: Vec<_> = arms.into_iter().map(|(items, body)| {
                    let tests = items.into_iter().map(|v| {
                        Expr::Binary(kind.clone(), Box::new(key.clone()), Box::new(v))
                    });
                    let test = tests.reduce(|x, y| {
                        Expr::Binary("||".into(), Box::new(x), Box::new(y))
                    }).unwrap();
                    (test, body)
                }).collect();
                if !explicit_default && !arms.is_empty() {
                    let tests = arms.iter().map(|(test, _)| test.clone()).collect();
                    if complete {
                        let mut common = arm_targets(&arms[0].1);
                        for (_, arm) in &arms[1..] {
                            let driven = arm_targets(arm);
                            common.retain(|k, v| driven.get(k) == Some(v));
                        }
                        fallback = Action::List(
                            common
                                .into_iter()
                                .map(|(n, later)| {
                                    Action::Assign(Expr::Id(n), Expr::Id("'x".into()), later)
                                })
                                .collect(),
                        );
                    } else {
                        fallback = Action::Covered(tests, Box::new(arms.last().unwrap().1.clone()));
                    }
                }
                for (t, s) in arms.into_iter().rev() {
                    fallback = Action::Branch(t, Box::new(s), Box::new(fallback));
                }
                Ok(fallback)
            }
            "repeat" => {
                self.pop()?;
                self.expect("(")?;
                let count = self.expr(0)?;
                self.expect(")")?;
                // Evaluate the count once even if the body changes its inputs.
                let id = format!("$repeat#{}", self.i);
                let var = Box::new(Expr::Id(id.clone()));
                let test = Expr::Binary(">".into(), var.clone(), Box::new(Expr::Id("0".into())));
                let step = Expr::Binary("-".into(), var, Box::new(Expr::Id("1".into())));
                Ok(Action::Loop(
                    id,
                    count,
                    test,
                    step,
                    Box::new(self.statement()?),
                    None,
                ))
            }
            "while" => {
                // Reuse the static-loop evaluator. The condition is re-read
                // after the body's blocking assignments, with the same bound.
                self.pop()?;
                self.expect("(")?;
                let test = self.expr(0)?;
                self.expect(")")?;
                let key = format!("$while_{}", self.i);
                Ok(Action::Loop(
                    key,
                    Expr::Id("0".into()),
                    test,
                    Expr::Id("0".into()),
                    Box::new(self.statement()?),
                    None,
                ))
            }
            "for" => {
                self.pop()?;
                self.expect("(")?;
                if matches!(self.peek(), "genvar" | "int" | "integer") {
                    self.pop()?;
                }
                let id = self.name()?;
                self.expect("=")?;
                let start = self.expr(0)?;
                self.expect(";")?;
                let test = self.expr(0)?;
                self.expect(";")?;
                let prefix = if matches!(self.peek(), "++" | "--") {
                    Some(self.pop()?)
                } else {
                    None
                };
                self.expect(&id)?;
                let step = if prefix.is_none() && self.eat("=") {
                    self.expr(0)?
                } else {
                    let operator = if let Some(prefix) = prefix {
                        prefix
                    } else {
                        self.pop()?
                    };
                    let op = match operator.as_str() {
                        "++" => "+",
                        "--" => "-",
                        _ => return Err("loop step".into()),
                    };
                    Expr::Binary(
                        op.into(),
                        Box::new(Expr::Id(id.clone())),
                        Box::new(Expr::Id("1".into())),
                    )
                };
                self.expect(")")?;
                let label = if self.peek() == "begin"
                    && self.ts.get(self.i + 1).is_some_and(|s| s == ":")
                {
                    self.ts.get(self.i + 2).cloned()
                } else {
                    None
                };
                Ok(Action::Loop(
                    id,
                    start,
                    test,
                    step,
                    Box::new(self.statement()?),
                    label,
                ))
            }
            "xor" | "and" | "or" | "nand" | "nor" | "xnor" | "not" | "buf" => {
                let op = self.pop()?;
                if self.peek() != "(" {
                    self.name()?;
                }
                self.expect("(")?;
                let mut args = self.list(")")?.into_iter();
                self.expect(";")?;
                let dst = args.next().ok_or("missing primitive target")?;
                let first = args.next().ok_or("missing primitive input")?;
                let sym = match &*op {
                    "xor" | "xnor" => "^",
                    "or" | "nor" => "|",
                    _ => "&",
                };
                let mut rhs = args.fold(first, |a, b| {
                    Expr::Binary(sym.into(), Box::new(a), Box::new(b))
                });
                if matches!(&*op, "not" | "nand" | "nor" | "xnor") {
                    rhs = Expr::Unary("~".into(), Box::new(rhs));
                }
                Ok(Action::Assign(dst, rhs, false))
            }
            "assert" | "assume" => {
                let property = self.pop()? == "assert";
                // A combinational property expression uses the current frame.
                // Clocking events and temporal operators need separate lowering.
                self.eat("property");
                self.expect("(")?;
                let e = self.expr(0)?;
                self.expect(")")?;
                self.expect(";")?;
                Ok(Action::Property(property, e))
            }
            kind if self.tasks.contains_key(kind) => {
                let name = self.pop()?;
                let args = if self.eat("(") {
                    self.list(")")?
                } else {
                    vec![]
                };
                self.expect(";")?;
                let (decls, mut body) = self.tasks[&name].clone();
                if args.len() != decls.len() {
                    return Err("task input count".into());
                }
                let mut names = BTreeMap::new();
                let mut code = vec![];
                for (mut d, arg) in decls.into_iter().zip(args) {
                    let temp = format!("$task_{}_{}_{}", self.i, name, d.name);
                    names.insert(d.name, temp.clone());
                    d.name = temp;
                    d.kind = "reg".into();
                    d.init = Some(arg);
                    code.push(Action::Declare(d));
                }
                crate::hierarchy::statement(&mut body, &names);
                code.push(body);
                Ok(Action::List(code))
            }
            _ => {
                let continuous = self.eat("assign");
                if continuous && self.eat("#") {
                    let paren = self.eat("(");
                    self.pop()?
                        .parse::<u64>()
                        .map_err(|_| "constant integer delay required")?;
                    if paren {
                        self.expect(")")?;
                    }
                    eprintln!("> INFO: [rtl] continuous assignment delay omitted for synthesis");
                }
                let lhs = self.atom()?;
                let later = self.eat("<=");
                if !later && !self.eat("=") {
                    let Expr::Id(kind) = lhs else {
                        return Err(format!(
                            "unsupported lvalue at {:?}",
                            &self.ts[self.i.saturating_sub(5)..self.i]
                        ));
                    };
                    let params = if self.eat("#") {
                        self.bindings()?
                    } else {
                        vec![]
                    };
                    let label = self.name()?;
                    let range = self.range()?;
                    let ports = self.bindings()?;
                    self.expect(";")?;
                    let instance = Action::Instance(kind, label, params, ports);
                    return Ok(match range {
                        Some(bounds) => Action::InstanceArray(Box::new(instance), Box::new(bounds)),
                        None => instance,
                    });
                }
                let rhs = self.expr(0)?;
                let one = Action::Assign(lhs, rhs, later);
                if !continuous || !self.eat(",") {
                    self.expect(";")?;
                    return Ok(one);
                }
                let mut items = vec![one];
                loop {
                    let target = self.atom()?;
                    self.expect("=")?;
                    items.push(Action::Assign(target, self.expr(0)?, false));
                    if self.eat(";") {
                        break;
                    }
                    self.expect(",")?;
                }
                Ok(Action::List(items))
            }
        }
    }
    fn module(&mut self) -> Res<(String, Module)> {
        self.tasks.clear();
        self.packed_stride.clear();
        let opaque = self.eat("$blackbox_attr");
        self.expect("module")?;
        let name = self.name()?;
        let mut names = vec![];
        if self.eat("#") {
            self.expect("(")?;
            if self.ts.get(self.i + 1).is_some_and(|s| s == "=") {
                self.ts.insert(self.i, "parameter".into());
            }
            names.extend(self.declarations(")")?);
        }
        let mut ordered = vec![];
        let mut inferred = false;
        if self.eat("(") && !self.eat(")") {
            if self.eat(".") {
                self.expect(".")?;
                self.expect(".")?;
                self.expect(")")?;
                inferred = true;
            } else if matches!(self.peek(), "input" | "output" | "inout") {
                names.extend(self.declarations(")")?);
            } else {
                loop {
                    ordered.push(self.name()?);
                    if self.eat(")") {
                        break;
                    }
                    self.expect(",")?;
                }
            }
        }
        self.expect(";")?;
        if inferred {
            while matches!(
                self.peek(),
                "input" | "output" | "inout" | "parameter" | "localparam"
            ) {
                names.extend(self.declarations(";")?);
            }
        }
        let mut port_decls = BTreeMap::new();
        let mut m = Module {
            names,
            opaque,
            nba_feedback: None,
            body: vec![],
            start: vec![],
            synchronous: vec![],
            active_positions: BTreeMap::new(),
            functions: BTreeMap::new(),
        };
        // Body declarations cannot add an output to the ANSI header.
        let header_len = m.names.len();
        let mut types = BTreeMap::new();
        while !self.eat("endmodule") {
            match self.peek() {
                "typedef" => {
                    self.pop()?;
                    self.expect("enum")?;
                    if !self.eat("logic") {
                        self.expect("bit")?;
                    }
                    let signed = self.eat("signed");
                    let packed = self
                        .range()?
                        .or_else(|| Some((Expr::Id("0".into()), Expr::Id("0".into()))));
                    self.expect("{")?;
                    let mut next = Expr::Id("0".into());
                    loop {
                        let tag = self.name()?;
                        let value = if self.eat("=") { self.expr(0)? } else { next };
                        m.names.push(Decl {
                            kind: "localparam".into(),
                            inherit_sign: false,
                            name: tag.clone(),
                            packed: packed.clone(),
                            signed,
                            rows: None,
                            inner: None,
                            init: Some(value),
                        });
                        if self.eat("}") {
                            break;
                        }
                        self.expect(",")?;
                        next = Expr::Binary(
                            "+".into(),
                            Box::new(Expr::Id(tag)),
                            Box::new(Expr::Id("1".into())),
                        );
                    }
                    let alias = self.name()?;
                    self.expect(";")?;
                    if types.insert(alias, (signed, packed)).is_some() {
                        return Err("duplicate enum type".into());
                    }
                }
                ty if types.contains_key(ty) => {
                    let (signed, packed) = types[ty].clone();
                    self.ts[self.i] = "logic".into();
                    for mut d in self.declarations(";")? {
                        d.signed = signed;
                        d.packed = packed.clone();
                        m.names.push(d);
                    }
                }
                "input" | "output" | "inout" if !ordered.is_empty() => {
                    for decl in self.declarations(";")? {
                        if port_decls.insert(decl.name.clone(), decl).is_some() {
                            return Err("duplicate port".into());
                        }
                    }
                }
                "input" | "output" | "inout" => {
                    return Err("port declaration outside the ANSI module header".into());
                }
                "$anyconst_attr" | "$anyseq_attr" | "$anyinit_attr" => {
                    let flag = self.pop()?;
                    for mut decl in self.declarations(";")? {
                        if decl.init.is_some() || decl.rows.is_some() {
                            return Err("unsupported formal declaration".into());
                        }
                        decl.kind = flag[1..flag.len() - 5].into();
                        m.names.push(decl);
                    }
                }
                "$init_attr" | "reg" | "wire" | "logic" | "bit" | "parameter" | "localparam"
                | "genvar" | "integer" | "int" => {
                    let initial = if self.eat("$init_attr") {
                        self.expect("(")?;
                        let value = self.expr(0)?;
                        self.expect(")")?;
                        Some(value)
                    } else {
                        None
                    };
                    for mut d in self.declarations(";")? {
                        if initial.is_some() {
                            if d.init.is_some() || d.rows.is_some() {
                                return Err("conflicting init attribute".into());
                            }
                            d.init = initial.clone();
                        }
                        // A non-ANSI output may have a separate storage
                        // declaration. Keep its port identity and initializer.
                        if let Some(port) = m.names[..header_len]
                            .iter_mut()
                            .find(|v| v.name == d.name && v.kind == "output")
                        {
                            if !matches!(d.kind.as_str(), "reg" | "wire" | "logic")
                                || port.packed != d.packed
                                || port.signed != d.signed
                                || port.rows != d.rows
                                || port.inner != d.inner
                                || port.init.is_some()
                            {
                                return Err(format!("conflicting declaration for {}", d.name));
                            }
                            port.init = d.init;
                        } else {
                            m.names.push(d);
                        }
                    }
                }
                "initial" => {
                    self.pop()?;
                    m.start.push(self.statement()?);
                }
                "task" => {
                    self.pop()?;
                    self.eat("automatic");
                    let name = self.name()?;
                    self.expect(";")?;
                    let mut inputs = vec![];
                    while self.peek() == "input" {
                        inputs.extend(self.declarations(";")?);
                    }
                    let task = self.group("endtask")?;
                    if self.tasks.insert(name, (inputs, task)).is_some() {
                        return Err("duplicate task".into());
                    }
                }
                "always" | "always_ff" | "always_comb" | "always_latch" => {
                    let combinational = self.peek() == "always_comb";
                    let implicit = self.peek() == "always"
                        && (self.ts.get(self.i + 2).is_some_and(|s| s == "*")
                            || self.ts.get(self.i + 2).is_some_and(|s| s == "(")
                                && self.ts.get(self.i + 3).is_some_and(|s| s == "*"));
                    let events = self.sensitivity()?;
                    let mut code = self.statement()?;
                    if events.is_empty() {
                        let feedback = write_only_nbas(&mut code);
                        if implicit && m.nba_feedback.is_none() {
                            m.nba_feedback = feedback;
                        }
                        final_writes(&mut code);
                        m.active_positions.insert(m.body.len(), m.synchronous.len());
                        m.body
                            .push(Action::Active(vec![], Box::new(code), combinational));
                    } else {
                        m.synchronous.push(Process { events, code });
                    }
                }
                _ => m.body.push(self.statement()?),
            }
        }
        if self.eat(":") {
            self.expect(&name)?;
        }
        // Generated netlists freely interleave directions, nets and storage.
        // Preserve the header order for positional instance connections.
        if !ordered.is_empty() {
            let mut body = vec![];
            for d in std::mem::take(&mut m.names) {
                if let Some(port) = port_decls.get_mut(&d.name) {
                    if !matches!(d.kind.as_str(), "reg" | "wire" | "logic")
                        || (port.kind == "input" && d.kind != "wire")
                        || port.packed != d.packed
                        || port.signed != d.signed
                        || port.inner != d.inner
                        || port.rows != d.rows
                        || port.init.is_some()
                    {
                        return Err(format!("conflicting declaration for {}", d.name));
                    }
                    port.init = d.init;
                } else if matches!(d.kind.as_str(), "parameter" | "localparam") {
                    body.push(d);
                } else {
                    m.names.push(d);
                }
            }
            for name in ordered {
                body.push(
                    port_decls
                        .remove(&name)
                        .ok_or_else(|| format!("missing direction for {name}"))?,
                );
            }
            if !port_decls.is_empty() {
                return Err("port outside header".into());
            }
            body.append(&mut m.names);
            m.names = body;
        }
        if self.implicit {
            // A continuous assignment in a named generate block may
            // introduce a scalar local net used from a sibling process.
            fn generated(a: &mut Action, decls: &[Decl]) {
                match a {
                    Action::List(xs) => {
                        for child in xs {
                            generated(child, decls);
                        }
                    }
                    Action::Loop(i, _, _, _, body, Some(_))
                        if decls.iter().any(|d| d.name == *i && d.kind == "genvar") =>
                    {
                        if let Action::List(xs) = &mut **body {
                            let mut extra = std::collections::BTreeSet::new();
                            for child in xs.iter() {
                                if let Action::Assign(Expr::Id(key), _, false) = child {
                                    if !decls.iter().any(|d|d.name==*key)&&!xs.iter().any(|x|matches!(x,Action::List(v) if v.iter().any(|a|matches!(a,Action::Declare(d) if d.name==*key)))){
                                        extra.insert(key.clone());
                                    }
                                }
                            }
                            for key in extra {
                                eprintln!("> WARNING: [rtl] implicit generated net {key}");
                                xs.insert(
                                    0,
                                    Action::List(vec![Action::Declare(crate::cells::port(
                                        "wire", key, 1,
                                    ))]),
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
            for op in &mut m.body {
                generated(op, &m.names);
            }
            // Only direct pin nets, continuous targets and whole-word
            // deferred targets can introduce a net. No implicit reads.
            fn collect(
                a: &Action,
                ids: &mut std::collections::BTreeSet<String>,
                locals: &mut std::collections::BTreeSet<String>,
            ) {
                match a {
                    Action::Assign(Expr::Id(n), _, true) => {
                        ids.insert(n.clone());
                    }
                    Action::Declare(d) => {
                        locals.insert(d.name.clone());
                    }
                    Action::List(items) => {
                        for v in items {
                            collect(v, ids, locals);
                        }
                    }
                    Action::Branch(_, a, b) => {
                        collect(a, ids, locals);
                        collect(b, ids, locals);
                    }
                    Action::Covered(_, a) | Action::Loop(_, _, _, _, a, _) => {
                        collect(a, ids, locals)
                    }
                    _ => {}
                }
            }
            let mut ids = std::collections::BTreeSet::new();
            let mut locals = std::collections::BTreeSet::new();
            for op in &m.body {
                if let Action::Assign(Expr::Id(n), _, false) = op {
                    // An undeclared wire on the left of a continuous
                    // assignment is local. It never extends the port list.
                    if n.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
                        ids.insert(n.clone());
                    }
                }
                if let Action::Instance(_, _, _, pins) = op {
                    for (_, v) in pins {
                        if let Expr::Id(n) = v {
                            if n.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
                                ids.insert(n.clone());
                            }
                        }
                    }
                }
            }
            for p in &m.synchronous {
                collect(&p.code, &mut ids, &mut locals);
            }
            // Reuse the candidate set instead of scanning every declaration per net.
            for decl in &m.names {
                if ids.is_empty() { break; }
                ids.remove(&decl.name);
            }
            for n in ids {
                if !n.contains('.') && !locals.contains(&n) {
                    eprintln!("> WARNING: [rtl] implicit one-bit net {name}.{n}");
                    m.names.push(crate::cells::port("wire", n, 1));
                }
            }
        }
        m.functions = std::mem::take(&mut self.functions);
        Ok((name, m))
    }
}

pub fn cell_definition(text: &str) -> Res<Module> {
    let mut parser = Reader {
        ts: lex(text)?,
        i: 0,
        tasks: BTreeMap::new(),
        packed_stride: BTreeMap::new(),
        implicit: true,
        functions: BTreeMap::new(),
    };
    let (_, cell) = parser.module()?;
    if parser.i != parser.ts.len() {
        return Err("trailing cell tokens".into());
    }
    Ok(cell)
}

pub fn load(files: &[String], inline: Option<&str>) -> Res<BTreeMap<String, Module>> {
    Ok(load_ordered(files, inline)?.0)
}

pub fn load_ordered(
    files: &[String],
    inline: Option<&str>,
) -> Res<(BTreeMap<String, Module>, Vec<String>)> {
    let _span = crate::profile::start(crate::profile::Stage::Parse);
    let mut headers = BTreeMap::new();
    let mut sources = vec![];
    let mut macros = BTreeMap::new();
    for path in files {
        if let Some(spec) = path.strip_prefix("-I=") {
            let (name, file) = spec.split_once('=').ok_or("expected -I=name=file")?;
            if headers
                .insert(
                    name.to_string(),
                    fs::read_to_string(file).map_err(|e| e.to_string())?,
                )
                .is_some()
            {
                return Err("duplicate include".into());
            }
        } else if let Some(def) = path.strip_prefix("-D") {
            let (name, val) = def.split_once('=').unwrap_or((def, "1"));
            macros.insert(name.to_string(), val.to_string());
        } else {
            let (input, order) = if let Some(p) = path.strip_prefix("+sampledil:") {
                (Some(p), Some(true))
            } else if let Some(p) = path.strip_prefix("+mappedil:") {
                (Some(p), Some(false))
            } else {
                (path.strip_prefix("+rtlil:"), None)
            };
            let file = Path::new(input.unwrap_or(path));
            let s = {
                let _read = crate::profile::start(crate::profile::Stage::Read);
                fs::read_to_string(file).map_err(|e| format!("{path}: {e}"))?
            };
            if s.len() > 4_000_000 {
                return Err("source size limit".into());
            }
            sources.push(if input.is_some() {
                crate::rtlil::mapped(
                    &s,
                    order,
                    files.len() == 1
                        && s.lines()
                            .filter(|l| l.trim_start().starts_with("module "))
                            .count()
                            == 1,
                )?
            } else {
                s
            });
        }
    }
    if let Some(text) = inline {
        if text.len() > 4_000_000 {
            return Err("inline source size limit".into());
        }
        sources.push(text.to_owned());
    }
    let mut design = BTreeMap::new();
    let mut order = vec![];
    for s in sources {
        let mut r = Reader {
            ts: unit(&s, &headers, &mut macros, 0)?,
            i: 0,
            tasks: BTreeMap::new(),
            packed_stride: BTreeMap::new(),
            implicit: true,
            functions: BTreeMap::new(),
        };
        while r.i < r.ts.len() {
            if r.eat("`default_nettype_none") {
                r.implicit = false;
                continue;
            }
            if r.eat("`default_nettype_wire") {
                r.implicit = true;
                continue;
            }
            let (id, m) = r.module()?;
            order.push(id.clone());
            if design.insert(id, m).is_some() {
                return Err("duplicate module".into());
            }
        }
    }
    Ok((design, order))
}
