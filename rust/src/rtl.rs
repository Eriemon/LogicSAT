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

// Both boundaries are byte indices. End of input is the sentinel for
// a missing closing quote, and the normal end of an escaped identifier.
fn quote_end(bytes: &[u8]) -> usize {
    let mut i = 1;
    let mut escape = false;
    while i < bytes.len() && (escape || bytes[i] != b'"') {
        if escape {
            escape = false;
        } else if bytes[i] == b'\\' {
            escape = true;
        }
        i += 1;
    }
    i
}

fn identifier_end(bytes: &[u8]) -> usize {
    let mut i = 1;
    while i < bytes.len() && !matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r' | 12) {
        i += 1;
    }
    i
}

// Return a byte count instead of borrowing the remaining source across
// token construction. A missing closing quote never consumes the suffix.
fn protected_len(bytes: &[u8]) -> Option<usize> {
    if bytes.is_empty() {
        return None;
    }
    if bytes[0] == b'\\' {
        return Some(identifier_end(bytes));
    }
    if bytes[0] != b'"' {
        return None;
    }
    let i = quote_end(bytes);
    if i == bytes.len() {
        return None;
    }
    Some(i + 1)
}

// The two-byte comment opener has already been consumed. In a block
// comment the opening star cannot be reused as the closing star.
fn comment_len(body: &[u8], block: bool) -> Option<usize> {
    if block {
        let mut i = 1;
        while i < body.len() && (body[i - 1] != b'*' || body[i] != b'/') {
            i += 1;
        }
        if i < body.len() { Some(i + 1) } else { None }
    } else {
        let mut i = 0;
        while i < body.len() && body[i] != b'\n' {
            i += 1;
        }
        if i < body.len() { Some(i + 1) } else { Some(i) }
    }
}

// A comment inside an attribute has the same lexical priority as a
// comment between tokens. Its contents never form fields or delimiters.
fn attribute_fields(text: &str) -> Res<(Vec<String>, usize)> {
    let mut fields = Vec::new();
    let mut field = String::new();
    let mut closing = Vec::new();
    let (mut start, mut i) = (0, 0);
    let bytes = text.as_bytes();
    while i < bytes.len() {
        match bytes[i] {
            b'"' | b'\\' => i += protected_len(&bytes[i..]).ok_or("unterminated string")?,
            b'/' if matches!(bytes.get(i + 1), Some(b'/' | b'*')) => {
                field.push_str(&text[start..i]);
                field.push(' ');
                let block = bytes[i + 1] == b'*';
                let n = comment_len(&bytes[i + 2..], block).ok_or("unclosed comment")?;
                i += 2 + n;
                start = i;
            }
            b'(' | b'[' | b'{' => {
                closing.push(match bytes[i] {
                    b'(' => b')',
                    b'[' => b']',
                    _ => b'}',
                });
                i += 1;
            }
            b')' | b']' | b'}' => {
                if closing.pop() != Some(bytes[i]) {
                    return Err("unbalanced attribute expression".into());
                }
                i += 1;
            }
            b'*' if closing.is_empty() && bytes.get(i + 1) == Some(&b')') => {
                field.push_str(&text[start..i]);
                fields.push(field);
                return Ok((fields, i + 2));
            }
            b',' if closing.is_empty() => {
                field.push_str(&text[start..i]);
                fields.push(std::mem::take(&mut field));
                i += 1;
                start = i;
            }
            _ => i += 1,
        }
    }
    Err("unclosed attribute".into())
}

fn uncomment(text: &str) -> Res<String> {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while !rest.is_empty() {
        if matches!(rest.as_bytes()[0], b'"' | b'\\') {
            let end = protected_len(rest.as_bytes()).ok_or("unterminated string")?;
            out.push_str(&rest[..end]);
            rest = &rest[end..];
        } else if rest.starts_with("//") || rest.starts_with("/*") {
            let block = rest.as_bytes()[1] == b'*';
            let n = comment_len(&rest.as_bytes()[2..], block).ok_or("unclosed comment")?;
            rest = &rest[2 + n..];
            out.push(if block { ' ' } else { '\n' });
        } else if rest.starts_with("(*") && !rest[2..].trim_start().starts_with(')') {
            let (attr, used) = attribute_fields(&rest[2..])?;
            rest = &rest[2 + used..];
            if attr.iter().any(|part| part.trim() == "full_case") {
                out.push_str(" $full_case ");
            }
            for field in &attr {
                if let Some((key, value)) = field.split_once('=') {
                    if key.trim() == "init" {
                        out.push_str(&format!(" $init_attr ({value}) "));
                    }
                }
            }
            for symbol in ["anyconst", "anyseq", "anyinit", "blackbox"] {
                if attr.iter().any(|p| p.trim() == symbol) {
                    out.push_str(&format!(" ${symbol}_attr "));
                }
            }
            out.push(' ');
        } else {
            // Only ASCII can start a special token. Copy the whole UTF-8 span.
            let end = rest
                .as_bytes()
                .iter()
                .position(|&b| matches!(b, b'/' | b'(' | b'"' | b'\\'))
                .map_or(rest.len(), |i| i.max(1));
            out.push_str(&rest[..end]);
            rest = &rest[end..];
        }
    }
    Ok(out)
}

// A sized or unsized base token may be separated from the value
// by whitespace or a macro expansion. A sign precedes the size.
fn needs_digits(token: &str) -> bool {
    // A split based literal ends in its radix. Avoid searching ordinary
    // names, punctuation and operators for a quote on every token.
    if !matches!(token.as_bytes().last(), Some(b'd' | b'D' | b'h' | b'H' | b'b' | b'B' | b'o' | b'O')) {
        return false;
    }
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

fn operator_len(bytes: &[u8]) -> usize {
    if bytes.len() < 2 {
        return 1;
    }
    let a = bytes[0];
    let b = bytes[1];
    match (a, b) {
        (b'=' | b'!', b'=') | (b'<', b'<') | (b'>', b'>') => {
            if bytes.len() > 2 && bytes[2] == b { 3 } else { 2 }
        }
        (b'<' | b'>', b'=')
        | (b'&', b'&') | (b'|', b'|')
        | (b'+' | b'-', b':') | (b'~', b'&' | b'|' | b'^')
        | (b'^', b'~') | (b'+', b'+') | (b'-', b'-')
        | (b'*', b'*') => 2,
        _ => 1,
    }
}

fn atom_byte(c: u8) -> bool {
    (b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z')
        || (b'0' <= c && c <= b'9') || c == b'_'
}

#[inline]
fn digit_tail(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && (atom_byte(bytes[i]) || bytes[i] == b'?') {
        i += 1;
    }
    i
}

// A question mark continues a based literal, but not an ordinary name.
// Track the apostrophe while locating the first non-word byte.
#[inline]
fn atom_end(bytes: &[u8]) -> usize {
    let mut i = 0;
    let mut based = false;
    while i < bytes.len() {
        let c = bytes[i];
        if c == b'\'' {
            based = true;
        } else if !atom_byte(c) && c != b'$' {
            break;
        }
        i += 1;
    }
    if based { digit_tail(bytes, i) } else { i }
}

// The caller distinguishes a non-ASCII start from an unclosed quote.
fn token_end(bytes: &[u8]) -> Option<usize> {
    if bytes.len() == 0 { return None; }
    let first = bytes[0];
    if first > 127 { return None; }
    if first == b'"' || first == b'\\' {
        let n = match protected_len(bytes) {
            Some(n) => n,
            None => return None,
        };
        let mut i = 0;
        while i < n {
            if bytes[i] == b'\'' { return Some(digit_tail(bytes, n)); }
            i += 1;
        }
        Some(n)
    } else if atom_byte(first) || first == b'\'' || first == b'$' {
        Some(atom_end(bytes))
    } else {
        Some(operator_len(bytes))
    }
}

fn lex(text: &str) -> Res<Vec<String>> {
    let mut tokens = Vec::new();
    lex_into(text, &mut tokens)?;
    Ok(tokens)
}

fn lex_into(text: &str, tokens: &mut Vec<String>) -> Res<()> {
    // A sized literal may only consume digits from this call, never the preceding line.
    let start = tokens.len();
    let mut s = text.trim_start();
    while !s.is_empty() {
        let end = token_end(s.as_bytes()).ok_or_else(|| {
            if s.as_bytes()[0].is_ascii() { "unterminated string" } else { "non-ASCII token" }
        })?;
        let token = &s[..end];
        if tokens.len() > start && tokens.last().is_some_and(|v| needs_digits(v)) && token != "`" {
            if matches!(token, "-" | "+") {
                return Err("place the sign before the sized literal".into());
            }
            tokens.last_mut().unwrap().push_str(token);
        } else {
            tokens.push(token.to_owned());
        }
        s = &s[end..];
        if s.as_bytes().first().is_some_and(|b| b.is_ascii_whitespace() || *b == 11 || !b.is_ascii()) {
            s = s.trim_start();
        }
    }
    Ok(())
}

// Only the first matching arm of an enabled conditional is live.
fn select_arm(parent: bool, taken: bool, matches: bool) -> (bool, bool) {
    (parent && !taken && matches, taken || matches)
}

fn macro_word(bytes: &[u8]) -> usize {
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if !((b'a' <= c && c <= b'z') || (b'A' <= c && c <= b'Z')
            || (b'0' <= c && c <= b'9') || c == b'_' || c == b'$')
        {
            break;
        }
        i += 1;
    }
    i
}

// Return the byte boundary of the next ordinary span or conditional.
// Never copy a whole source unit to split an inline directive.
fn segment_end(line: &str) -> Res<usize> {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if matches!(bytes[i], b'"' | b'\\') {
            i += protected_len(&bytes[i..]).ok_or("unterminated string")?;
        } else if bytes[i] == b'`' {
            let from = i;
            i += 1;
            i += macro_word(&bytes[i..]);
            let directive = &line[from..i];
            if directive == "`define" {
                // A definition owns all remaining tokens on its logical line.
                return Ok(bytes.len());
            }
            if matches!(directive, "`ifdef" | "`ifndef" | "`elsif" | "`else" | "`endif") {
                if from != 0 {
                    return Ok(from);
                }
                if !matches!(directive, "`else" | "`endif") {
                    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    if i == bytes.len() || !(bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
                        return Err("expected macro identifier".into());
                    }
                    i += macro_word(&bytes[i..]);
                }
                return Ok(i);
            }
        } else {
            i += 1;
        }
    }
    Ok(i)
}

// Run after attribute expansion so quoted initializers follow the same
// continuation rule as ordinary strings. All boundaries are ASCII.
fn logical_lines(text: &str) -> Res<String> {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while !rest.is_empty() {
        if let Some(tail) = rest.strip_prefix("\\\n").or_else(|| rest.strip_prefix("\\\r\n")) {
            out.push(' ');
            rest = tail;
        } else if matches!(rest.as_bytes()[0], b'"' | b'\\') {
            let n = protected_len(rest.as_bytes()).ok_or("unterminated string")?;
            let token = &rest[..n];
            if token.starts_with('"') && token.contains('\n') {
                out.push_str(&token.replace("\\\r\n", "").replace("\\\n", ""));
            } else {
                out.push_str(token);
            }
            rest = &rest[n..];
        } else {
            let n = rest.as_bytes().iter().position(|c| matches!(*c, b'"' | b'\\')).unwrap_or(rest.len());
            out.push_str(&rest[..n]);
            rest = &rest[n..];
        }
    }
    Ok(out)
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
    let mut active = true;
    let mut branches = Vec::new();
    // Reuse the original UTF-8 span only when neither preprocessing
    // pass can rewrite it or reject an unterminated protected token.
    let owned;
    let text = if !src.as_bytes().iter().any(|&c| matches!(c, b'/' | b'"' | b'\\'))
        && !src.contains("(*")
    {
        src
    } else {
        let plain = uncomment(src)?;
        owned = if plain.contains('\\') { logical_lines(&plain)? } else { plain };
        owned.as_str()
    };
    output.reserve((text.len() / 5).min(4096));
    let mut lines = text.lines();
    let mut pending = "";
    loop {
        let line = if pending.is_empty() {
            let Some(next) = lines.next() else { break };
            next.trim()
        } else {
            pending
        };
        pending = "";
        if !line.contains('`') {
            if active {
                lex_into(line, &mut output)?;
                if output.len() > 600_000 {
                    return Err("source token limit".into());
                }
            }
            continue;
        }
        let end = segment_end(line)?;
        pending = line[end..].trim_start();
        let line = line[..end].trim_end();
        let mut fields = line.split_whitespace();
        let Some(key) = fields.next() else { continue };
        match key {
            "`ifdef" | "`ifndef" => {
                let present = macros.contains_key(fields.next().ok_or("missing macro name")?);
                let (live, taken) = select_arm(active, false, present == (key == "`ifdef"));
                branches.push((active, taken, false));
                active = live;
            }
            "`elsif" | "`else" => {
                let (parent, taken, closed) = branches.last_mut().ok_or("unmatched conditional")?;
                if *closed {
                    return Err("conditional arm after else".into());
                }
                *closed = key == "`else";
                let matches = *closed || macros.contains_key(fields.next().ok_or("missing macro name")?);
                let (live, seen) = select_arm(*parent, *taken, matches);
                *taken = seen;
                active = live;
            }
            "`endif" => {
                active = branches.pop().ok_or("unmatched endif")?.0;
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
                let arg = line[key.len()..].trim_start();
                let quoted = arg.strip_prefix('"').ok_or("expected quoted include name")?;
                let (path, tail) = quoted.split_once('"').ok_or("unterminated include name")?;
                if !tail.trim().is_empty() {
                    return Err("unexpected text after include name".into());
                }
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
                    // Preserve spaces inside quoted strings in the replacement text.
                    let tail = line[key.len()..].trim_start();
                    macros.insert(name.to_owned(), tail[name.len()..].trim_start().to_owned());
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
    if !branches.is_empty() {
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
                    Expr::Id(raw) if raw.parse::<i32>().is_ok() => Some((32, true)),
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
                let local = matches!(self.peek(), "int" | "integer");
                let scope = self.i;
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
                let mut action = Action::Loop(
                    id.clone(),
                    start,
                    test,
                    step,
                    Box::new(self.statement()?),
                    label,
                );
                // Bind the loop-local integer before outer scopes are renamed.
                // A nested local has already received its own distinct name.
                if local {
                    let bound = format!("{id}#loop{scope}");
                    crate::hierarchy::statement(&mut action, &BTreeMap::from([(id, bound)]));
                }
                Ok(action)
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
