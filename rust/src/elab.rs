//! Evaluate statements over a symbolic signal store. A clocked process
//! writes a separate pending store so every RHS observes the previous Q.
use crate::logic::*;
use crate::rtl::{Action, Decl, Expr, Module, Range, Res};
use crate::sat::Lit;
use std::collections::{BTreeMap, BTreeSet};

#[path = "drivers.rs"]
mod drivers;
pub type Signals = BTreeMap<String, Word>;
pub type Widths = BTreeMap<String, usize>;
pub type Library = BTreeMap<String, Module>;
#[path = "sharing.rs"]
pub mod sharing;

/// Materialize part-selects and concatenations at their original widths.
/// The copied reference module stays unchanged in the library.
pub fn splice(lib: &mut Library, id: &str, f: &Logic) -> Res<usize> {
    let design = Design::build(lib, id, f, 0)?;
    let ctx = Eval {
        circuit: f,
        design: &design,
        level: 0,
    };
    let mut module = design.module.clone();
    if !module.synchronous.is_empty() || !module.start.is_empty() {
        return Err("splice requires a combinational module".into());
    }
    let mut nets = vec![];
    let mut split = |e: &mut Expr| -> Res<()> {
        if !matches!(e, Expr::Join(_) | Expr::Slice(..)) {
            return Ok(());
        }
        let width = ctx.size(e, &design.template)?;
        if !(1..=8192).contains(&width) {
            return Err("invalid splice width".into());
        }
        let key = format!("$splice_{}", nets.len());
        let mut d = crate::cells::port("wire", key.clone(), width);
        d.init = Some(std::mem::replace(e, Expr::Id(key)));
        nets.push(d);
        Ok(())
    };
    for d in &mut module.names {
        if matches!(d.kind.as_str(), "wire" | "output" | "logic") {
            if let Some(value) = d.init.as_mut() {
                split(value)?;
            }
        }
    }
    for stmt in &mut module.body {
        if let Action::Assign(_, rhs, false) = stmt {
            split(rhs)?;
        } else {
            return Err("splice requires flat continuous assignments".into());
        }
    }
    let count = nets.len();
    module.names.extend(nets);
    lib.insert(id.into(), module);
    Ok(count)
}

/// For a declared floating net, compare the two circuits for every value
/// at that interface. Never override a driver or invent an input width.
pub fn expose_wire(module: &mut Module, name: &str) -> Res<()> {
    let mut targets = BTreeSet::new();
    for a in module
        .body
        .iter()
        .chain(&module.start)
        .chain(module.synchronous.iter().map(|p| &p.code))
    {
        writes(a, &mut targets)?;
    }
    let d = module
        .names
        .iter_mut()
        .find(|v| v.name == name)
        .ok_or("unknown boundary wire")?;
    if d.kind != "wire" || d.init.is_some() || d.rows.is_some() || targets.contains(name) {
        return Err(format!("not a floating wire: {name}"));
    }
    d.kind = "input".into();
    Ok(())
}

// The surrounding quotes have been consumed by the lexer.
fn escape_byte(c: u8) -> Option<u8> {
    match c {
        b'n' => Some(10),
        b't' => Some(9),
        b'v' => Some(11),
        b'f' => Some(12),
        b'a' => Some(7),
        b'\\' | b'"' => Some(c),
        _ => None,
    }
}

fn string_bytes(body: &[u8]) -> Res<Vec<u8>> {
    let mut out = Vec::with_capacity(body.len().min(128));
    let mut i = 0;
    while i < body.len() {
        let mut c = body[i];
        i += 1;
        if c == b'\\' {
            c = *body.get(i).ok_or("incomplete escape")?;
            i += 1;
            if c == b'x' || matches!(c, b'0'..=b'7') {
                let hex = c == b'x';
                let base = if hex { 16 } else { 8 };
                let mut value = if hex { 0 } else { u32::from(c - b'0') };
                let start = i;
                while i < body.len() && i - start < 2 {
                    if let Some(digit) = (body[i] as char).to_digit(base) {
                        value = value * base + digit;
                        i += 1;
                    } else {
                        break;
                    }
                }
                if hex && i == start {
                    return Err("empty hex escape".into());
                }
                c = u8::try_from(value).map_err(|_| "string escape overflow")?;
            } else {
                c = escape_byte(c).ok_or("unsupported string escape")?;
            }
        }
        if out.len() == 128 {
            return Err("unsupported string".into());
        }
        out.push(c);
    }
    Ok(out)
}

// Positive signed decimal constants also need a zero sign bit.
// An explicitly sized literal, by contrast, is truncated to its size.
fn natural_width(bits: usize, signed_decimal: bool) -> usize {
    if bits < 32 {
        32
    } else if signed_decimal {
        bits + 1
    } else {
        bits
    }
}

pub fn literal(raw: &str, min: usize, logic: &Logic) -> Res<Word> {
    if raw == "1'b0" || raw == "1'b1" {
        return Ok(number(u128::from(raw == "1'b1"), min.max(1)));
    }
    if !raw.is_empty() && raw.bytes().all(|b| b.is_ascii_digit()) {
        if let Ok(value) = raw.parse::<u32>() {
            let required = natural_width((32 - value.leading_zeros()) as usize, true);
            return Ok(number(value as u128, min.max(required)));
        }
    }
    if raw.starts_with('"') && raw.ends_with('"') {
        let bytes = raw[1..raw.len() - 1].as_bytes();
        if bytes.is_empty() {
            return Ok(vec![ZERO; min.max(8)]);
        }
        if !bytes.is_ascii() {
            return Err("unsupported string".into());
        }
        let decoded;
        let bytes = if bytes.contains(&b'\\') {
            decoded = string_bytes(bytes)?;
            decoded.as_slice()
        } else if bytes.len() <= 128 {
            bytes
        } else {
            return Err("unsupported string".into());
        };
        let v: Word = bytes
            .iter()
            .rev()
            .flat_map(|b| number(*b as u128, 8))
            .collect();
        return Ok(fit(v, min.max(bytes.len() * 8)));
    }
    let clean = raw.replace('_', "").to_ascii_lowercase();
    if let Some((width, number)) = clean.split_once("'s") {
        let mut bits = if width.is_empty() {
            if let Some(decimal) = number.strip_prefix('d') {
                if decimal.is_empty() || !decimal.bytes().all(|b| b.is_ascii_digit()) {
                    return Err("invalid signed decimal".into());
                }
                literal(decimal, 0, logic)?
            } else {
                let digit_bits = match number.as_bytes().first() {
                    Some(b'b') => 1,
                    Some(b'o') => 3,
                    Some(b'h') => 4,
                    _ => return Err("bad radix".into()),
                };
                let size = (number.len() - 1) * digit_bits;
                literal(&format!("{size}'{number}"), 0, logic)?
            }
        } else {
            literal(&format!("{width}'{number}"), 0, logic)?
        };
        let min = if width.is_empty() { min.max(32) } else { min };
        let sign = *bits.last().ok_or("empty signed literal")?;
        bits.resize(bits.len().max(min), sign);
        return Ok(bits);
    }
    if matches!(clean.as_str(), "'0" | "'1" | "'x" | "'z") {
        let b = match clean.as_str() {
            "'0" => ZERO,
            "'1" => ONE,
            _ => return Ok(logic.unknowns(min.max(1))),
        };
        return Ok(vec![b; min.max(1)]);
    }
    let (width, radix, digits) = if let Some((size, d)) = clean.split_once('\'') {
        let n = if size.is_empty() {
            // Unsized based X/Z literals fill the entire assignment context.
            32.max(min)
        } else {
            size.parse::<usize>().map_err(|_| "bad literal width")?
        };
        if n == 0 || n > 8192 || d.len() < 2 {
            return Err("literal width or digits".into());
        }
        let base = match d.as_bytes()[0] {
            b'h' => 16,
            b'o' => 8,
            b'b' => 2,
            b'd' => 10,
            _ => return Err("bad radix".into()),
        };
        (n, base, &d[1..])
    } else if let Some(v) = clean.strip_prefix("0x") {
        (128, 16, v)
    } else if let Some(v) = clean.strip_prefix("0b") {
        (128, 2, v)
    } else {
        (32, 10, clean.as_str())
    };
    if radix == 10 {
        let val = digits
            .parse::<u128>()
            .map_err(|_| format!("bad number {raw}"))?;
        let n = if clean.starts_with('\'') || !clean.contains('\'') {
            width.max(natural_width((128 - val.leading_zeros()) as usize, !clean.starts_with('\'')))
        } else {
            width
        };
        return Ok(fit(number(val, n), min.max(n)));
    }
    let count = match radix {
        2 => 1,
        8 => 3,
        _ => 4,
    };
    let width = if clean.starts_with('\'') {
        let n = width.max(natural_width(digits.len() * count, false));
        if n > 8192 {
            return Err("literal width or digits".into());
        }
        n
    } else {
        width
    };
    let mut word = vec![];
    for c in digits.chars().rev() {
        if matches!(c, 'x' | 'z' | '?') {
            word.extend(logic.unknowns(count));
        } else {
            word.extend(number(c.to_digit(radix).ok_or("bad digit")? as u128, count));
        }
    }
    word.resize_with(width, || {
        if digits.starts_with(['x', 'z', '?']) {
            logic.unknown()
        } else {
            ZERO
        }
    });
    Ok(fit(word, width.max(min)))
}

fn root(e: &Expr) -> Res<&str> {
    match e {
        Expr::Id(s) => Ok(s),
        Expr::Slice(x, ..) => root(x),
        _ => Err("non-scalar assignment target".into()),
    }
}

pub(crate) fn writes(a: &Action, out: &mut BTreeSet<String>) -> Res<()> {
    match a {
        Action::List(items) => {
            for s in items {
                writes(s, out)?;
            }
        }
        Action::Branch(_, t, f) => {
            writes(t, out)?;
            writes(f, out)?;
        }
        Action::Loop(_, _, _, _, s, _)
        | Action::Covered(_, s)
        | Action::Active(_, s, _)
        | Action::Start(s) => writes(s, out)?,
        Action::Assign(e, _, _) => match e {
            Expr::Join(parts) => {
                for v in parts {
                    out.insert(root(v)?.to_owned());
                }
            }
            _ => {
                out.insert(root(e)?.to_owned());
            }
        },
        _ => {}
    }
    Ok(())
}

// Branches and speculative scheduling share read-only signal tables.
// A process detaches only the table it actually mutates.
#[derive(Clone, Default)]
struct Shared<T>(std::rc::Rc<T>);
impl<T> std::ops::Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}
impl<T: Clone> std::ops::DerefMut for Shared<T> {
    fn deref_mut(&mut self) -> &mut T {
        std::rc::Rc::make_mut(&mut self.0)
    }
}
impl<T: Clone> Shared<T> {
    fn owned(self) -> T {
        std::rc::Rc::unwrap_or_clone(self.0)
    }
}
#[derive(Clone, Default)]
struct State {
    vars: Shared<Signals>,
    pending: Shared<Signals>,
    widths: Shared<Widths>,
    signed: Shared<BTreeSet<String>>,
    arrays: Shared<BTreeMap<String, (isize, isize)>>,
    offsets: Shared<BTreeMap<String, (isize, isize)>>,
    assertions: Vec<Lit>,
    assumptions: Vec<Lit>,
    writes: Vec<(String, Word, Word, Lit)>,
    track_writes: bool,
    immediate: BTreeSet<String>,
    unresolved: BTreeSet<String>,
    path: Vec<Lit>,
}

impl State {
    // Expand up to the two accepted unpacked dimensions consistently
    // for ports, stored state and asynchronous reset coverage.
    fn words(&self, name: String) -> Vec<String> {
        let Some(&(lo, hi)) = self.arrays.get(&name) else {
            return vec![name];
        };
        let mut words = Vec::new();
        for i in lo..=hi {
            let row = varname(&name, i);
            if let Some(&(a, b)) = self.arrays.get(&row) {
                words.extend((a..=b).map(|col| varname(&row, col)));
            } else {
                words.push(row);
            }
        }
        words
    }
}

pub struct Design<'a> {
    module: &'a Module,
    lib: &'a Library,
    template: State,
    prefixes: std::cell::RefCell<BTreeMap<String, (State, usize)>>,
    setup: Vec<Action>,
    pub inputs: Widths,
    pub outputs: Widths,
    pub regs: Widths,
    pub initial: Signals,
    pub separate_events: bool,
    pub is_gate: bool,
    sample_properties: bool,
    visible_reset: Option<(String, bool, Signals)>,
    pub edge: Option<(String, bool)>,
    pub asynchronous: Option<(String, bool)>,
    nesting: usize,
}

pub struct Frame {
    pub signals: Signals,
    pub offsets: BTreeMap<String, (isize, isize)>,
    pub next: Signals,
    pub checks: Vec<Lit>,
    pub assumes: Vec<Lit>,
    pub domain: Vec<Lit>,
    pub writes: Vec<(String, Word, Word, Lit)>,
}

struct Eval<'a, 'b> {
    circuit: &'a Logic,
    design: &'a Design<'b>,
    level: usize,
}

// Generate indices are plain decimal tokens. During execution a bound
// counter can also supply a concrete 32-bit value. Never fold an unknown
// bit, a narrower word or an intermediate outside nonnegative signed int.
fn decimal_index(e: &Expr, predicate: bool, state: Option<&State>) -> Option<u32> {
    match e {
        Expr::Id(raw) if raw.as_bytes().first()?.is_ascii_digit() => {
            raw.parse::<u32>().ok().filter(|&v| v <= i32::MAX as u32)
        }
        Expr::Id(id) if !id.starts_with('$') => {
            let s = state?;
            let word = s.vars.get(id)?;
            if word.len() != 32 || s.widths.get(id) != Some(&32) { return None; }
            let value = integer(word)?;
            (value <= i32::MAX as u128).then_some(value as u32)
        }
        Expr::Binary(op, a, b) => {
            // Comparisons are one bit. Never treat their result as a
            // 32-bit addend, even when both sides happen to be constants.
            if !predicate && !matches!(op.as_str(), "+"|"-"|"*") { return None; }
            let boolean = matches!(op.as_str(), "&&"|"||");
            let x = decimal_index(a, boolean, state)?;
            let y = decimal_index(b, boolean, state)?;
            let v = match op.as_str() {
                "+" => x.checked_add(y)?,
                "-" => x.checked_sub(y)?,
                "*" => x.checked_mul(y)?,
                "<" => (x < y) as u32,
                "<=" => (x <= y) as u32,
                ">" => (x > y) as u32,
                ">=" => (x >= y) as u32,
                "==" => (x == y) as u32,
                "!=" => (x != y) as u32,
                "&&" => (x != 0 && y != 0) as u32,
                "||" => (x != 0 || y != 0) as u32,
                _ => return None,
            };
            (v <= i32::MAX as u32).then_some(v)
        }
        _ => None,
    }
}

pub fn static_value(lib: &Library, module: &Module, f: &Logic, e: &Expr) -> Res<usize> {
    // A parameter-free literal bound needs neither an empty Design nor
    // a second signal table. Keep parameter declaration checks otherwise.
    if let Some(value) = decimal_index(e, true, None) {
        if !module.names.iter().any(|d| matches!(d.kind.as_str(), "parameter" | "localparam")) {
            return Ok(value as usize);
        }
    }
    let empty = Design {
        lib,
        module,
        prefixes: Default::default(),
        template: State::default(),
        setup: vec![],
        inputs: Widths::new(),
        outputs: Widths::new(),
        regs: Widths::new(),
        initial: Signals::new(),
        edge: None,
        separate_events: false,
        is_gate: false,
        sample_properties: false,
        asynchronous: None,
        visible_reset: None,
        nesting: 0,
    };
    let eval = Eval {
        design: &empty,
        circuit: f,
        level: 0,
    };
    let mut s = State::default();
    for d in &module.names {
        if matches!(d.kind.as_str(), "parameter" | "localparam") {
            eval.declare(d, &mut s, true)?;
        }
    }
    eval.index(e, &s)
}

pub(crate) fn static_width(lib: &Library, module: &Module, f: &Logic, d: &Decl) -> Res<usize> {
    if let Some((left, right)) = &d.packed {
        static_value(lib, module, f, left)?
            .abs_diff(static_value(lib, module, f, right)?)
            .checked_add(1)
            .ok_or_else(|| "width overflow".to_string())
    } else {
        Ok(1)
    }
}

fn varname(name: &str, i: isize) -> String {
    format!("{name}[{i}]")
}

// Avoid materializing an address word for an ordinary decimal index or a
// fully defined integer counter. Other widths and expressions need context.
fn plain_index(e: &Expr, s: &State) -> Option<usize> {
    decimal_index(e, false, Some(s)).map(|v| v as usize)
}

impl<'a, 'b> Eval<'a, 'b> {
    fn index(&self, e: &Expr, s: &State) -> Res<usize> {
        if let Some(i) = decimal_index(e, true, Some(s)) { return Ok(i as usize); }
        let v = self.eval(e, s, 0)?;
        integer(&v)
            .and_then(|v| v.try_into().ok())
            .ok_or("non-constant range or index".into())
    }

    fn bound(&self, e: &Expr, s: &State) -> Res<isize> {
        if let Some(i) = decimal_index(e, true, Some(s)) { return Ok(i as isize); }
        let w = self.eval(e, s, 0)?;
        let v = integer(&w).ok_or("non-constant bound")?;
        if w.len() == 32 {
            Ok((v as i32) as isize)
        } else {
            isize::try_from(v).map_err(|_| "bound overflow".into())
        }
    }

    fn range(&self, r: &Range, s: &State) -> Res<(isize, isize)> {
        if let Some((l, h)) = r {
            let a = self.bound(l, s)?;
            let b = self.bound(h, s)?;
            if a.abs_diff(b) >= 8192 || a.max(b) > 1_000_000 {
                return Err("range too wide".into());
            }
            Ok((a, b))
        } else {
            Ok((0, 0))
        }
    }

    fn declare(&self, d: &Decl, s: &mut State, init: bool) -> Res<()> {
        let param = matches!(d.kind.as_str(), "parameter" | "localparam");
        // An untyped parameter inherits its value's sign. Declared
        // vectors without a signed qualifier remain unsigned.
        let signed =
            d.signed || d.inherit_sign && d.init.as_ref().is_some_and(|v| self.is_signed(v, s));
        if signed {
            s.signed.insert(d.name.clone());
        } else {
            s.signed.remove(&d.name);
        }
        let (hi, lo) = self.range(&d.packed, s)?;
        if d.rows.is_none() && (hi < lo || lo != 0) {
            s.offsets.insert(d.name.clone(), (hi, lo));
        }
        let mut width = if matches!(&*d.kind, "integer" | "int" | "genvar") {
            32
        } else {
            hi.abs_diff(lo) + 1
        };
        let value = if let Some(expr) = &d.init {
            if init || param {
                Some(self.eval(
                    expr,
                    s,
                    if param && d.packed.is_none() {
                        0
                    } else {
                        width
                    },
                )?)
            } else {
                None
            }
        } else {
            None
        };
        if param && d.packed.is_none() {
            width = value.as_ref().ok_or("parameter without value")?.len();
        }
        if d.rows.is_some() {
            if value.is_some() {
                return Err("array initializer".into());
            }
            let (a, b) = self.range(&d.rows, s)?;
            if (a.abs_diff(b) + 1) * width > 262144 {
                return Err("array limit".into());
            }
            s.arrays.insert(d.name.clone(), (a.min(b), a.max(b)));
            for i in a.min(b)..=a.max(b) {
                let row = varname(&d.name, i);
                if d.inner.is_none() && (hi < lo || lo != 0) {
                    s.offsets.insert(row.clone(), (hi, lo));
                }
                if d.inner.is_some() {
                    if signed {
                        s.signed.insert(row.clone());
                    }
                    let (c, e) = self.range(&d.inner, s)?;
                    if (a.abs_diff(b) + 1) * (c.abs_diff(e) + 1) * width > 262144 {
                        return Err("array limit".into());
                    }
                    s.arrays.insert(row.clone(), (c.min(e), c.max(e)));
                    for j in c.min(e)..=c.max(e) {
                        let cell = varname(&row, j);
                        if hi < lo || lo != 0 {
                            s.offsets.insert(cell.clone(), (hi, lo));
                        }
                        s.widths.insert(cell, width);
                    }
                } else {
                    s.widths.insert(row, width);
                }
            }
        } else {
            s.widths.insert(d.name.clone(), width);
            if let Some(bits) = value {
                s.vars
                    .insert(d.name.clone(), self.circuit.resize(bits, width));
            }
        }
        Ok(())
    }

    fn nested(&self, e: &Expr, s: &State) -> Res<Option<Expr>> {
        if let Expr::Call(tag, args) = e {
            if let (Some(member), [Expr::Id(scope), idx]) =
                (tag.strip_prefix("$generated:"), &args[..])
            {
                let k = self.index(idx, s)?;
                return Ok(Some(Expr::Id(format!("{scope}[{k}].{member}"))));
            }
        }
        if let Expr::Slice(parent, sub, range) = e {
            if let Expr::Slice(base, row, None) = &**parent {
                if let Expr::Id(name) = &**base {
                    if s.arrays.contains_key(name) && integer(&self.eval(row, s, 0)?).is_some() {
                        let id = varname(name, self.index(row, s)? as isize);
                        if let Some((lo, hi)) = s.arrays.get(name) {
                            if let Some(&(first, last)) = s.arrays.get(&varname(name, *lo)) {
                                // An intermediate row alone cannot determine the
                                // address when column arithmetic crosses a row.
                                let r = self.index(row, s)? as isize;
                                if r < *lo
                                    || r > *hi
                                    || !self
                                        .index(sub, s)
                                        .is_ok_and(|col| (first..=last).contains(&(col as isize)))
                                {
                                    return Ok(None);
                                }
                            }
                        }
                        return Ok(Some(Expr::Slice(
                            Box::new(Expr::Id(id)),
                            sub.clone(),
                            range.clone(),
                        )));
                    }
                }
            }
        }
        Ok(None)
    }

    // Array queries use declaration order, not the sorted address intervals
    // used for memory access. Querying a shape never reads an undriven net.
    fn dimensions(&self, e: &Expr, s: &State) -> Res<Vec<(isize, isize)>> {
        if let Expr::Slice(base, _, None) = e {
            let mut dims = self.dimensions(base, s)?;
            if dims.len() > 1 {
                dims.remove(0);
                return Ok(dims);
            }
            return Ok(vec![(0, 0)]);
        }
        if let Expr::Id(id) = e {
            if s.arrays.contains_key(id) {
                let decl = self
                    .design
                    .module
                    .names
                    .iter()
                    .find(|d| &d.name == id)
                    .ok_or("array shape not available")?;
                let mut dims = vec![self.range(&decl.rows, s)?];
                if decl.inner.is_some() {
                    dims.push(self.range(&decl.inner, s)?);
                }
                dims.push(self.range(&decl.packed, s)?);
                return Ok(dims);
            }
            if let Some(&bounds) = s.offsets.get(id) {
                return Ok(vec![bounds]);
            }
        }
        let width = self.size(e, s)?;
        if !(1..=262144).contains(&width) {
            return Err("invalid dimension width".into());
        }
        Ok(vec![(width as isize - 1, 0)])
    }

    // Yosys first linearizes all unpacked dimensions. Compute in
    // the expression's arithmetic width before testing the final bound.
    // Each dimension starts at its declared left endpoint.
    fn matrix(&self, base: &Expr, row: &Expr, col: &Expr, s: &State) -> Res<(Word, Vec<String>)> {
        let Expr::Id(name) = base else {
            return Err("matrix requires a name".into());
        };
        let dims = self.dimensions(base, s)?;
        let [outer, inner, _] = dims.as_slice() else {
            return Err("two unpacked dimensions required".into());
        };
        let width = 32.max(self.size(row, s)?).max(self.size(col, s)?);
        let f = self.circuit;
        let index = |e: &Expr, bounds: &(isize, isize)| -> Res<Word> {
            let a = self.eval(e, s, width)?;
            let first = number(bounds.0 as u128, width);
            Ok(if bounds.0 <= bounds.1 {
                f.binary("-", a, first)
            } else {
                f.binary("-", first, a)
            })
        };
        let stride = inner.0.abs_diff(inner.1) + 1;
        let high = f.binary("*", index(row, outer)?, number(stride as u128, width));
        let addr = f.binary("+", high, index(col, inner)?);
        let sub = |b: &(isize, isize), i: usize| {
            if b.0 <= b.1 {
                b.0 + i as isize
            } else {
                b.0 - i as isize
            }
        };
        let mut names = Vec::with_capacity(stride * (outer.0.abs_diff(outer.1) + 1));
        for i in 0..=outer.0.abs_diff(outer.1) {
            let row = varname(name, sub(outer, i));
            names.extend((0..stride).map(|j| varname(&row, sub(inner, j))));
        }
        Ok((addr, names))
    }

    fn is_signed(&self, e: &Expr, s: &State) -> bool {
        match e {
            Expr::Id(id) => {
                s.signed.contains(id)
                    || (id.as_bytes().first().is_some_and(|b| b.is_ascii_digit() || *b == b'\'')
                        && (id.contains("'s") || id.contains("'S")
                            || (!id.contains('\'') && !id.starts_with("0x") && !id.starts_with("0b"))))
            }
            // Selecting an entire unpacked element keeps the signed
            // type of the word. Selecting packed bits does not.
            Expr::Slice(base, _, None) => match &**base {
                Expr::Id(n) => s.arrays.contains_key(n) && s.signed.contains(n),
                Expr::Slice(parent, _, None) => {
                    matches!(&**parent,Expr::Id(n) if s.signed.contains(n)&&s.arrays.get(n).is_some_and(|(lo,_)|s.arrays.contains_key(&varname(n,*lo))))
                }
                _ => false,
            },
            Expr::Call(k, args) if k.ends_with('\'') && args.len() == 1 => {
                k == "int'" || self.is_signed(&args[0], s)
            }
            Expr::Call(k, args) if k == "$width_cast" && args.len() == 2 => {
                self.is_signed(&args[1], s)
            }
            Expr::Call(k, _) => {
                k == "$signed" || self.design.module.functions.get(k).is_some_and(|def| def.3)
            }
            Expr::Unary(op, x) if matches!(op.as_str(), "+" | "-" | "~") => self.is_signed(x, s),
            Expr::Binary(op, x, _) if matches!(op.as_str(), "<<" | ">>" | "<<<" | ">>>") => {
                self.is_signed(x, s)
            }
            Expr::Binary(op, x, y)
                if matches!(
                    op.as_str(),
                    "+" | "-" | "*" | "/" | "%" | "&" | "|" | "^" | "~^" | "^~"
                ) =>
            {
                self.is_signed(x, s) && self.is_signed(y, s)
            }
            Expr::CaseKey(key, items) => {
                self.is_signed(key, s) && items.iter().all(|item| self.is_signed(item, s))
            }
            Expr::Choice(_, x, y) => self.is_signed(x, s) && self.is_signed(y, s),
            _ => false,
        }
    }

    fn size(&self, e: &Expr, s: &State) -> Res<usize> {
        if let Some(flat) = self.nested(e, s)? {
            return self.size(&flat, s);
        }
        match e {
            Expr::Id(id) if id == "$initstate" => Ok(1),
            Expr::Id(id) => {
                if let Some(&w) = s.widths.get(id) {
                    Ok(w)
                } else if id.starts_with(|c: char| c.is_ascii_digit() || c == '\'' || c == '"') {
                    if id == "1'b0" || id == "1'b1" {
                        return Ok(1);
                    }
                    if id.as_bytes()[0].is_ascii_digit() && id.parse::<i32>().is_ok() {
                        return Ok(32);
                    }
                    Ok(literal(id, 0, self.circuit)?.len())
                } else {
                    Err(format!("undeclared signal {id}"))
                }
            }
            Expr::Slice(base, idx, r) => {
                if let Expr::Id(n) = &**base {
                    if let Some((lo, _)) = s.arrays.get(n) {
                        return s
                            .widths
                            .get(&varname(n, *lo))
                            .copied()
                            .ok_or("missing dimension".into());
                    }
                }
                if let Expr::Slice(array, _, None) = &**base {
                    if let Expr::Id(id) = &**array {
                        if let Some(&(lo, _)) = s.arrays.get(id) {
                            let first = varname(id, lo);
                            if let Some(&(col, _)) = s.arrays.get(&first) {
                                if r.is_some() {
                                    return Err("unpacked column slice".into());
                                }
                                return s
                                    .widths
                                    .get(&varname(&first, col))
                                    .copied()
                                    .ok_or("missing column width".into());
                            }
                        }
                    }
                }
                let width = match r {
                    None => 1,
                    Some((k, y)) if k == ":" => self
                        .bound(idx, s)?
                        .abs_diff(self.bound(y, s)?)
                        .checked_add(1)
                        .ok_or("slice width overflow")?,
                    Some((_, y)) => self.index(y, s)?,
                };
                if !(1..=8192).contains(&width) {
                    return Err("bad slice width".into());
                }
                Ok(width)
            }
            Expr::Join(list) => list.iter().try_fold(0, |v, k| Ok(v + self.size(k, s)?)),
            Expr::Repeat(count, val) => self
                .index(count, s)?
                .checked_mul(self.size(val, s)?)
                .ok_or("width overflow".into()),
            Expr::Unary(op, v) => {
                if matches!(&**op, "+" | "-" | "~") {
                    self.size(v, s)
                } else {
                    Ok(1)
                }
            }
            Expr::CaseKey(key, items) => items.iter().try_fold(self.size(key, s)?, |w, item| {
                Ok(w.max(self.size(item, s)?))
            }),
            Expr::Choice(_, a, b) => Ok(self.size(a, s)?.max(self.size(b, s)?)),
            Expr::Binary(op, a, b) => match &**op {
                "==" | "!=" | "===" | "!==" | "case" | "casez" | "casex" | "<" | ">" | "<="
                | ">=" | "&&" | "||" => Ok(1),
                "<<" | ">>" | "<<<" | ">>>" | "**" => self.size(a, s),
                _ => Ok(self.size(a, s)?.max(self.size(b, s)?)),
            },
            Expr::Call(id, args) if id == "$width_cast" && args.len() == 2 => {
                let n = self.index(&args[0], s)?;
                if !(1..=8192).contains(&n) {
                    return Err("invalid expression cast width".into());
                }
                Ok(n)
            }
            Expr::Call(id, _) if id == "$initstate" => Ok(1),
            Expr::Call(id, _)
                if matches!(
                    id.as_str(),
                    "$clog2"
                        | "$countones"
                        | "$bits"
                        | "$dimensions"
                        | "$unpacked_dimensions"
                        | "$size"
                        | "$left"
                        | "$right"
                        | "$high"
                        | "$low"
                        | "$increment"
                ) =>
            {
                Ok(32)
            }
            Expr::Call(id, args)
                if matches!(id.as_str(), "$unsigned" | "$signed") && args.len() == 1 =>
            {
                self.size(&args[0], s)
            }
            Expr::Call(k, args) if k.ends_with('\'') && args.len() == 1 => {
                let id = k.trim_end_matches('\'');
                let n = if id == "int" {
                    32
                } else {
                    self.index(&Expr::Id(id.to_string()), s)?
                };
                if !(1..=8192).contains(&n) {
                    return Err("invalid sized cast".into());
                }
                Ok(n)
            }
            Expr::Call(id, _) => {
                let (range, _, _, _) = self
                    .design
                    .module
                    .functions
                    .get(id)
                    .ok_or_else(|| format!("unknown function {id}"))?;
                let (a, b) = self.range(range, s)?;
                Ok(a.abs_diff(b) + 1)
            }
        }
    }

    fn slice(&self, idx: &Expr, r: &Option<(String, Box<Expr>)>, s: &State, w: usize) -> Res<Word> {
        match r {
            Some((kind, e)) if kind == ":" => Ok(number(
                self.index(idx, s)?.min(self.index(e, s)?) as u128,
                64,
            )),
            Some((kind, _)) if kind == "-:" => {
                let mut x = self.eval(idx, s, 0)?;
                x.resize(x.len().max(32), ZERO);
                let rhs = number((w - 1) as u128, x.len());
                Ok(self.circuit.binary("-", x, rhs))
            }
            _ => self.eval(idx, s, 0),
        }
    }

    // The second result counts low bits lying below the declared
    // range. Preserve those holes on read and discard them on write.
    fn position(
        &self,
        base: &Expr,
        idx: &Expr,
        span: &Option<(String, Box<Expr>)>,
        s: &State,
        len: usize,
    ) -> Res<(Word, usize)> {
        if let Expr::Id(id) = base {
            if s.arrays.contains_key(id) || (!s.offsets.contains_key(id) && span.is_none()) {
                return Ok((self.slice(idx, span, s, len)?, 0));
            }
        }
        let (msb, lsb) = match base {
            Expr::Id(id) => s.offsets.get(id).copied().unwrap_or((0, 0)),
            _ => (0, 0),
        };
        let (low, high) = if let Some((_, end)) = span.as_ref().filter(|(k, _)| k == ":") {
            let a = self.bound(idx, s)?;
            let b = self.bound(end, s)?;
            (a.min(b), a.max(b))
        } else {
            let bits = self.eval(idx, s, 0)?;
            let Some(v) = integer(&bits) else {
                if (msb, lsb) != (0, 0) {
                    return Err("dynamic selection on offset range".into());
                }
                return if matches!(span,Some((k,_))if k=="-:") {
                    Ok((self.slice(idx, span, s, len)?, 0))
                } else {
                    Ok((bits, 0))
                };
            };
            let a = if bits.len() == 32 {
                (v as i32) as isize
            } else {
                isize::try_from(v).map_err(|_| "offset index")?
            };
            let last = len.saturating_sub(1) as isize;
            if matches!(span,Some((k,_))if k=="-:") {
                (a.saturating_sub(last), a)
            } else {
                (a, a.saturating_add(last))
            }
        };
        let offset = if msb >= lsb {
            low.saturating_sub(lsb)
        } else {
            lsb.saturating_sub(high)
        };
        Ok((
            number(offset.max(0) as u128, 64),
            if offset < 0 {
                offset.unsigned_abs().min(len)
            } else {
                0
            },
        ))
    }

    fn eval(&self, e: &Expr, s: &State, min: usize) -> Res<Word> {
        self.context(e, s, min, false)
    }

    // A mixed expression propagates its unsigned context down to
    // arithmetic subexpressions before computing them, without changing
    // self-determined operands such as indices, conditions or cast inputs.
    fn context(&self, e: &Expr, s: &State, min: usize, unsigned: bool) -> Res<Word> {
        let f = self.circuit;
        if let Some(flat) = self.nested(e, s)? {
            return self.context(&flat, s, min, unsigned);
        }
        let natural = self.size(e, s)?;
        if natural == 0 && matches!(e, Expr::Repeat(..)) {
            return Ok(vec![]);
        }
        let width = natural.max(min);
        if width == 0 || width > 8192 {
            return Err("expression width limit".into());
        }
        let extend = |mut bits: Word| -> Res<Word> {
            if bits.iter().any(|b| b.one == 0 || b.zero == 0) {
                // A narrow destination can discard an undriven high
                // lane of a wider source word. Never allow missing bits
                // into an operator, a full-width read, or a dynamic mux.
                if min > 0 && min < natural && matches!(e, Expr::Id(_) | Expr::Slice(_, _, None)) {
                    bits.truncate(min);
                    if bits.iter().all(|b| b.one != 0 && b.zero != 0) {
                        return Ok(bits);
                    }
                }
                return Err("undriven bit".into());
            }
            if bits.len() < width && !unsigned && !bits.is_empty() && self.is_signed(e, s) {
                bits.resize(width, *bits.last().unwrap());
            }
            Ok(fit(bits, width))
        };
        let val = match e {
            Expr::CaseKey(key, _) => {
                return self.context(key, s, width, unsigned || !self.is_signed(e, s));
            }
            Expr::Id(n) | Expr::Call(n, _) if n == "$initstate" => {
                vec![f.initial_bit()]
            }
            Expr::Id(name)
                if name.starts_with(|c: char| c.is_ascii_digit() || c == '\'' || c == '"') =>
            {
                literal(
                    name,
                    if unsigned && self.is_signed(e, s) {
                        0
                    } else {
                        min
                    },
                    f,
                )?
            }
            Expr::Id(name) => s
                .vars
                .get(name)
                .ok_or_else(|| format!("undriven {name}"))?
                .clone(),
            Expr::Join(items) => {
                let mut parts = vec![];
                for a in items.iter().rev() {
                    parts.push(self.eval(a, s, 0)?);
                }
                f.concatenate(parts)
            }
            Expr::Repeat(n, x) => self.eval(x, s, 0)?.repeat(self.index(n, s)?),
            Expr::Slice(base, index, r) => {
                if let Expr::Slice(array, row, None) = &**base {
                    if let Expr::Id(name) = &**array {
                        if let Some(&(lo, _)) = s.arrays.get(name) {
                            if s.arrays.contains_key(&varname(name, lo)) {
                                let (addr, names) = self.matrix(array, row, index, s)?;
                                let read = |name: &String| {
                                    s.vars
                                        .get(name)
                                        .cloned()
                                        .ok_or_else(|| format!("undriven {name}"))
                                };
                                if let Some(k) = integer(&addr) {
                                    return extend(if k < names.len() as u128 {
                                        read(&names[k as usize])?
                                    } else {
                                        f.unknowns(natural)
                                    });
                                }
                                let mut level = names.iter().map(read).collect::<Res<Vec<_>>>()?;
                                let unknown = f.unknowns(natural);
                                let mut used = 0;
                                while level.len() > 1 {
                                    level = level
                                        .chunks(2)
                                        .map(|pair| {
                                            f.mux(
                                                addr[used],
                                                pair.get(1).unwrap_or(&unknown),
                                                &pair[0],
                                            )
                                        })
                                        .collect();
                                    used += 1;
                                }
                                return extend(f.mux(f.truth(&addr[used..]), &unknown, &level[0]));
                            }
                        }
                    }
                }
                if let (Expr::Id(id), None) = (&**base, r) {
                    if !s.arrays.contains_key(id) && !s.offsets.contains_key(id) {
                        if let (Some(k), Some(word)) = (plain_index(index, s), s.vars.get(id)) {
                            if let Some(&bit) = word.get(k) {
                                return extend(if k == 0 && word.len() > 1 {
                                    f.low(word, 1)
                                } else {
                                    vec![bit]
                                });
                            }
                        }
                    }
                }
                let (addr, below) = self.position(base, index, r, s, natural)?;
                if let Expr::Id(id) = &**base {
                    if let Some(&(lo, hi)) = s.arrays.get(id) {
                        if r.is_some() {
                            return Err("unpacked slice".into());
                        }
                        let read = |k| {
                            s.vars
                                .get(&varname(id, k))
                                .cloned()
                                .ok_or_else(|| format!("undriven {id}[{k}]"))
                        };
                        if let Some(k) = integer(&addr) {
                            if k > isize::MAX as u128 || (k as isize) < lo || (k as isize) > hi {
                                return extend(f.unknowns(natural));
                            }
                            return extend(read(k as isize)?);
                        }
                        // A wide index must not wrap. Decode the low bits in
                        // a balanced tree and check all discarded high bits.
                        if lo == 0
                            && hi >= 0
                            && ((f.undef && !f.gold_x)
                                || (addr.len() < isize::BITS as usize - 1
                                    && hi + 1 >= 1isize << addr.len()
                                    && addr.iter().all(|b| b.known())))
                        {
                            let limit = (hi as usize + 1)
                                .min(1usize.checked_shl(addr.len() as u32).unwrap_or(usize::MAX));
                            let mut rows = (0..limit)
                                .map(|i| read(i as isize))
                                .collect::<Res<Vec<_>>>()?;
                            // A full address space has no unused rows. In
                            // wildcard mode a padding bit is a free variable;
                            // allocating even unused ones perturbs alignment.
                            if limit.is_power_of_two()
                                && addr.len() == limit.trailing_zeros() as usize
                                && addr.iter().all(|b| b.known())
                            {
                                for bit in addr {
                                    rows = rows
                                        .chunks_exact(2)
                                        .map(|pair| f.mux(bit, &pair[1], &pair[0]))
                                        .collect();
                                }
                                return extend(rows.pop().unwrap());
                            }
                            let pad = f.unknowns(natural);
                            let mut used = 0;
                            while rows.len() > 1 {
                                let sel = Bit::bool(addr[used].one);
                                rows = rows
                                    .chunks(2)
                                    .map(|pair| f.mux(sel, pair.get(1).unwrap_or(&pad), &pair[0]))
                                    .collect();
                                used += 1;
                            }
                            let valid = f.all(
                                addr.iter()
                                    .take(used)
                                    .map(|&b| f.defined(b))
                                    .chain(addr[used..].iter().map(|x| x.zero)),
                            );
                            return extend(f.mux(Bit::bool(valid), &rows[0], &pad));
                        }
                        let mut acc = f.unknowns(natural);
                        for i in lo..=hi {
                            if i >= 0
                                && (addr.len() >= usize::BITS as usize
                                    || (i as usize) < (1usize << addr.len()))
                            {
                                let eq =
                                    f.binary("==", addr.clone(), number(i as u128, addr.len()))[0];
                                acc = f.mux(eq, &read(i)?, &acc);
                            }
                        }
                        return extend(acc);
                    }
                }
                // Static slices need only the selected lanes. A dynamic
                // shift takes ownership below, after the index is classified.
                let bits = match &**base {
                    Expr::Id(name) => match s.vars.get(name) {
                        Some(word) => std::borrow::Cow::Borrowed(word),
                        None => std::borrow::Cow::Owned(self.eval(base, s, 0)?),
                    },
                    _ => std::borrow::Cow::Owned(self.eval(base, s, 0)?),
                };
                if let Some(n) = integer(&addr) {
                    let i = usize::try_from(n).map_err(|_| "index overflow")?;
                    if below > 0 {
                        let mut word = f.unknowns(below);
                        word.extend(bits.iter().take(natural - below).copied());
                        word.resize_with(natural, || f.unknown());
                        word
                    } else if natural > bits.len().saturating_sub(i) {
                        let mut result = bits.get(i..).unwrap_or(&[]).to_vec();
                        result.resize_with(natural, || f.unknown());
                        result
                    } else if i == 0 && natural < bits.len() {
                        f.low(&bits, natural)
                    } else {
                        bits[i..i + natural].to_vec()
                    }
                } else {
                    if bits.iter().any(|b| b.one == 0) {
                        return Err("undriven slice".into());
                    }
                    let mut bits = bits.into_owned();
                    let take = (usize::BITS - bits.len().leading_zeros()) as usize;
                    for (j, &c) in addr.iter().take(take).enumerate() {
                        let mut shifted = bits.clone();
                        shifted.drain(..(1 << j).min(bits.len()));
                        shifted.resize_with(bits.len(), || f.unknown());
                        bits = f.mux(c, &shifted, &bits);
                    }
                    if addr.len() > take {
                        bits = f.mux(f.truth(&addr[take..]), &f.unknowns(bits.len()), &bits);
                    }
                    bits.resize_with(natural, || f.unknown());
                    bits
                }
            }
            Expr::Unary(op, x) => {
                let full = matches!(op.as_str(), "+" | "-" | "~");
                let a = self.context(x, s, if full { width } else { 0 }, full && unsigned)?;
                match op.as_str() {
                    "+" => a,
                    "-" => f.binary("-", vec![ZERO; width], a),
                    "~" => a.into_iter().map(Bit::flip).collect(),
                    "!" => vec![f.truth(&a).flip()],
                    _ => {
                        let op1 = op.trim_matches('~');
                        let bit = a
                            .into_iter()
                            .reduce(|x, y| f.bit(op1, x, y))
                            .ok_or("empty reduction")?;
                        vec![if op.contains('~') { bit.flip() } else { bit }]
                    }
                }
            }
            Expr::Choice(c, x, y) => {
                let selector = f.truth(&self.eval(c, s, 0)?);
                let mixed = unsigned || !self.is_signed(e, s);
                let arm = |a: &Expr| self.context(a, s, width, mixed);
                if selector == ONE {
                    return arm(x);
                }
                if selector == ZERO {
                    return arm(y);
                }
                let yes = arm(x)?;
                let no = arm(y)?;
                f.mux(selector, &yes, &no)
            }
            Expr::Binary(op, x, y) if matches!(op.as_str(), "case" | "casez" | "casex") => {
                let w = self.size(x, s)?.max(self.size(y, s)?);
                let mixed = !(self.is_signed(x, s) && self.is_signed(y, s));
                let mut left = self.context(x, s, w, mixed)?;
                let mut right = self.context(y, s, w, mixed)?;
                let mut care = vec![true; w];
                if let Expr::Id(raw) = &**y {
                    let clean = raw.to_ascii_lowercase().replace('_', "");
                    if let Some((_, digits)) = clean.split_once('\'').filter(|_| op != "case") {
                        let radix = match digits.as_bytes().first() {
                            Some(b'b') => 1,
                            Some(b'o') => 3,
                            Some(b'h') => 4,
                            _ => 0,
                        };
                        if radix == 0 && digits.contains(['x', 'z', '?']) {
                            return Err("unsupported decimal wildcard".into());
                        }
                        for (i, c) in digits[1..].chars().rev().enumerate() {
                            if c == 'z' || c == '?' || (op == "casex" && c == 'x') {
                                for k in i * radix..((i + 1) * radix).min(w) {
                                    care[k] = false;
                                }
                            }
                        }
                    }
                }
                for i in 0..w {
                    if !care[i] {
                        left[i] = ZERO;
                        right[i] = ZERO;
                    }
                }
                // On a reference-side synthesis mux, an unknown cared-for
                // selector cannot prove the default branch is selected.
                if f.gold_x && !f.gate.get() && op != "casex" && right.iter().all(|b| b.known()) {
                    f.binary("==", left, right)
                } else {
                    if f.gold_x && !f.gate.get() {
                        f.x_sensitive.set(true);
                    }
                    vec![Bit::bool(f.same(&left, &right, op == "casex"))]
                }
            }
            Expr::Binary(op, x, y) => {
                if f.gold_x && !f.gate.get() && matches!(&**op, "===" | "!==") {
                    f.x_sensitive.set(true);
                }
                let wc = match &**op {
                    "==" | "!=" | "===" | "!==" | "<" | ">" | "<=" | ">=" => {
                        self.size(x, s)?.max(self.size(y, s)?)
                    }
                    "&&" | "||" => 0,
                    _ => width,
                };
                if op == "**" {
                    let a = self.index(x, s)?;
                    let b = self.index(y, s)?;
                    number(
                        (a as u128)
                            .checked_pow(b.try_into().map_err(|_| "exponent")?)
                            .ok_or("power overflow")?,
                        width,
                    )
                } else {
                    let shift = matches!(&**op, "<<" | ">>" | "<<<" | ">>>");
                    let comparison =
                        matches!(&**op, "==" | "!=" | "===" | "!==" | "<" | ">" | "<=" | ">=");
                    let signed = (comparison || !unsigned)
                        && self.is_signed(x, s)
                        && (shift || self.is_signed(y, s));
                    let mut a = self.context(x, s, wc, wc != 0 && !signed)?;
                    let mut b = if shift {
                        self.eval(y, s, 0)?
                    } else {
                        self.context(y, s, wc, wc != 0 && !signed)?
                    };
                    if wc > 0 {
                        a = fit(a, wc);
                        if !shift {
                            b = fit(b, wc);
                        }
                    }
                    if signed && matches!(&**op, "<" | ">" | "<=" | ">=") {
                        a[wc - 1] = a[wc - 1].flip();
                        b[wc - 1] = b[wc - 1].flip();
                    }
                    if signed && op == ">>>" {
                        let sign = *a.last().ok_or("zero width arithmetic shift")?;
                        for (i, control) in b.iter().enumerate() {
                            let shift =
                                1usize.checked_shl(i as u32).unwrap_or(a.len()).min(a.len());
                            let mut shifted = a[shift..].to_vec();
                            shifted.resize(a.len(), sign);
                            a = f.mux(*control, &shifted, &a);
                        }
                        a
                    } else {
                        if signed && matches!(&**op, "/" | "%") {
                            f.signed_divide(op, a, b)
                        } else {
                            f.binary(op, a, b)
                        }
                    }
                }
            }
            Expr::Call(name, args) => {
                match (name.as_str(), &args[..]) {
                    (k, [arg]) | (k, [_, arg]) if k.ends_with('\'') || k == "$width_cast" => {
                        let mut x = self.eval(arg, s, 0)?;
                        let sign = if self.is_signed(arg, s) {
                            x.last().copied().unwrap_or(ZERO)
                        } else {
                            ZERO
                        };
                        x.resize(natural, sign);
                        // The outer context extends the cast result.
                        x
                    }
                    ("$clog2", [arg]) => {
                        let n = self.index(arg, s)?;
                        number(
                            (usize::BITS - n.saturating_sub(1).leading_zeros()) as u128,
                            32,
                        )
                    }
                    ("$bits" | "$dimensions" | "$unpacked_dimensions", [arg]) => {
                        let dims = self.dimensions(arg, s)?;
                        let n = match name.as_str() {
                            "$bits" => dims.iter().map(|(a, b)| a.abs_diff(*b) + 1).product(),
                            "$dimensions" => dims.len(),
                            _ => dims.len() - 1,
                        };
                        number(n as u128, 32)
                    }
                    (
                        "$size" | "$left" | "$right" | "$high" | "$low" | "$increment",
                        [arg, rest @ ..],
                    ) if rest.len() <= 1 => {
                        let dims = self.dimensions(arg, s)?;
                        let index = if let Some(n) = rest.first() {
                            self.index(n, s)?
                        } else {
                            1
                        };
                        let &(a, b) = index
                            .checked_sub(1)
                            .and_then(|i| dims.get(i))
                            .ok_or("array dimension out of range")?;
                        let val = match name.as_str() {
                            "$size" => (a.abs_diff(b) + 1) as isize,
                            "$left" => a,
                            "$right" => b,
                            "$high" => a.max(b),
                            "$low" => a.min(b),
                            _ => {
                                if a >= b {
                                    1
                                } else {
                                    -1
                                }
                            }
                        };
                        number(val as u128, 32)
                    }
                    ("$countones", [arg]) => {
                        let mut count = number(0, 32);
                        for bit in self.eval(arg, s, 0)? {
                            count = f.binary("+", count, fit(vec![Bit::bool(bit.one)], 32));
                        }
                        count
                    }
                    ("$unsigned", [arg]) => self.eval(arg, s, 0)?,
                    ("$signed", [arg]) => self.eval(arg, s, 0)?,
                    _ => {
                        if self.level >= 16 {
                            return Err("function recursion".into());
                        }
                        let (_, decls, body, signed) = self
                            .design
                            .module
                            .functions
                            .get(name)
                            .ok_or("function missing")?;
                        let inner = Eval {
                            level: self.level + 1,
                            ..*self
                        };
                        let mut code = body;
                        while let Action::List(list) = code {
                            if list.len() != 1 {
                                break;
                            }
                            code = &list[0];
                        }
                        let steps = match code {
                            Action::List(list) => list.as_slice(),
                            other => std::slice::from_ref(other),
                        };
                        // Pre-evaluate only statements that can run without any
                        // argument or external net in scope. Commit whole steps.
                        let cached = self.design.prefixes.borrow().get(name).cloned();
                        let (mut local, first) = if let Some(pair) = cached {
                            pair
                        } else {
                            let mut scratch = State::default();
                            for d in self
                                .design
                                .module
                                .names
                                .iter()
                                .filter(|d| matches!(&*d.kind, "parameter" | "localparam"))
                            {
                                if let Some(value) = s.vars.get(&d.name) {
                                    scratch.vars.insert(d.name.clone(), value.clone());
                                    scratch.widths.insert(d.name.clone(), value.len());
                                    if s.signed.contains(&d.name) {
                                        scratch.signed.insert(d.name.clone());
                                    }
                                }
                            }
                            scratch.widths.insert(name.clone(), natural);
                            if *signed {
                                scratch.signed.insert(name.clone());
                            }
                            // A synthesis function does not provide implicit
                            // register storage for uncovered return paths.
                            let mut assigned = BTreeSet::new();
                            writes(body, &mut assigned)?;
                            if !assigned.contains(name) {
                                return Err(format!("function {name} has no result assignment"));
                            }
                            scratch.vars.insert(name.clone(), f.unknowns(natural));
                            for d in decls {
                                scratch.vars.remove(&d.name);
                                inner.declare(d, &mut scratch, true)?;
                            }
                            let mut i = 0;
                            for step in steps {
                                let mut trial = scratch.clone();
                                if inner.execute(step, &mut trial, false).is_err() {
                                    break;
                                }
                                scratch = trial;
                                i += 1;
                            }
                            if self.level == 0 && i > 0 {
                                self.design
                                    .prefixes
                                    .borrow_mut()
                                    .insert(name.clone(), (scratch.clone(), i));
                            }
                            (scratch, i)
                        };
                        // Only the prefix above may be reused across calls. Read
                        // free module signals in the current frame after the prefix.
                        for (key, value) in s.vars.iter() {
                            if !local.widths.contains_key(key) {
                                local.widths.insert(key.clone(), value.len());
                                local.vars.insert(key.clone(), value.clone());
                                if s.signed.contains(key) {
                                    local.signed.insert(key.clone());
                                }
                                if let Some(bounds) = s.offsets.get(key) {
                                    local.offsets.insert(key.clone(), *bounds);
                                }
                            }
                        }
                        for (id, bounds) in s.arrays.iter() {
                            if !local.widths.contains_key(id) && !local.arrays.contains_key(id) {
                                local.arrays.insert(id.clone(), *bounds);
                                if s.signed.contains(id) {
                                    local.signed.insert(id.clone());
                                }
                            }
                        }
                        let mut actual = args.iter();
                        for d in decls.iter().filter(|d| d.kind == "input") {
                            let w = local.widths[&d.name];
                            let v = self.eval(actual.next().ok_or("missing argument")?, s, w)?;
                            local.vars.insert(d.name.clone(), fit(v, w));
                        }
                        if actual.next().is_some() {
                            return Err("extra arguments".into());
                        }
                        for step in &steps[first..] {
                            inner.execute(step, &mut local, false)?;
                        }
                        local
                            .vars
                            .remove(name)
                            .ok_or_else(|| format!("function {name} did not assign result"))?
                    }
                }
            }
        };
        extend(val)
    }

    fn driven_lanes(
        &self,
        a: &Action,
        s: &State,
        lanes: &mut BTreeSet<(String, usize)>,
        locals: &BTreeSet<String>,
    ) -> Res<()> {
        match a {
            Action::List(body) => {
                for child in body {
                    self.driven_lanes(child, s, lanes, locals)?;
                }
            }
            Action::Loop(_, _, _, _, body, _) => self.driven_lanes(body, s, lanes, locals)?,
            Action::Branch(_, a, b) => {
                self.driven_lanes(a, s, lanes, locals)?;
                self.driven_lanes(b, s, lanes, locals)?;
            }
            Action::Assign(e, ..) => {
                let parts = if let Expr::Join(list) = e {
                    list.as_slice()
                } else {
                    std::slice::from_ref(e)
                };
                for part in parts {
                    let id = root(part)?;
                    if locals.contains(id) || s.arrays.contains_key(id) {
                        continue;
                    }
                    let w = *s
                        .widths
                        .get(id)
                        .ok_or_else(|| format!("undeclared register {id}"))?;
                    let mut range = 0..w;
                    if let Expr::Slice(base, index, slice) = part {
                        if let Ok(width) = self.size(part, s) {
                            if let Ok((addr, below)) = self.position(base, index, slice, s, width) {
                                if let Some(first) =
                                    integer(&addr).and_then(|v| usize::try_from(v).ok())
                                {
                                    range =
                                        first.min(w)..first.saturating_add(width - below).min(w);
                                }
                            }
                        }
                    }
                    for bit in range {
                        lanes.insert((id.into(), bit));
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn write(&self, lhs: &Expr, mut bits: Word, s: &mut State, later: bool) -> Res<()> {
        let f = self.circuit;
        if let Some(flat) = self.nested(lhs, s)? {
            return self.write(&flat, bits, s, later);
        }
        if let Expr::Join(items) = lhs {
            let mut pos = 0;
            for item in items.iter().rev() {
                let w = self.size(item, s)?;
                self.write(item, bits[pos..pos + w].to_vec(), s, later)?;
                pos += w;
            }
            return Ok(());
        }
        let id = root(lhs)?;
        s.unresolved.remove(id);
        let mut target = id.to_owned();
        let mut offset = 0;
        if let Expr::Slice(base, idx, r) = lhs {
            if let Expr::Slice(_, row, None) = &**base {
                let &(lo, hi) = s.arrays.get(id).ok_or("nested lvalue")?;
                if s.arrays.contains_key(&varname(id, lo)) {
                    if r.is_some() {
                        return Err("unpacked column slice".into());
                    }
                    let (addr, names) = self.matrix(&Expr::Id(id.to_owned()), row, idx, s)?;
                    if later && (self.design.separate_events || s.track_writes) {
                        let valid =
                            f.binary("<", addr.clone(), number(names.len() as u128, addr.len()))[0];
                        s.writes.push((id.to_string(), addr, bits, valid.one));
                        return Ok(());
                    }
                    let map = if later { &mut s.pending } else { &mut s.vars };
                    for (i, key) in names.into_iter().enumerate() {
                        let hit = f.binary("==", addr.clone(), number(i as u128, addr.len()))[0];
                        let prior = map.get(&key).ok_or("uninitialized array column")?;
                        let result = f.mux(hit, &bits, prior);
                        map.insert(key, result);
                    }
                    return Ok(());
                }
                let address = self.eval(row, s, 0)?;
                let width = *s
                    .widths
                    .get(&varname(id, lo))
                    .ok_or("unsupported second dynamic array dimension")?;
                // Use the original high index for -:. Subtracting in the
                // index's finite width would wrap writes below bit zero.
                let desc = matches!(r,Some((mode,_)) if mode=="-:");
                let index = if desc {
                    self.eval(idx, s, 0)?
                } else {
                    self.slice(idx, r, s, bits.len())?
                };
                let constant = integer(&index);
                let mut lanes = vec![];
                let span = if desc { width + bits.len() - 1 } else { width };
                for sel in 0..span {
                    if desc && sel + 1 < bits.len() {
                        continue;
                    }
                    if constant.is_some_and(|n| n != sel as u128)
                        || index.len() < usize::BITS as usize && sel >= 1usize << index.len()
                    {
                        continue;
                    }
                    let active = if constant.is_some() {
                        ONE
                    } else {
                        f.binary("==", index.clone(), number(sel as u128, index.len()))[0]
                    };
                    for (bit, &value) in bits.iter().enumerate() {
                        let Some(dst) =
                            (sel + bit).checked_sub(if desc { bits.len() - 1 } else { 0 })
                        else {
                            continue;
                        };
                        if dst < width {
                            lanes.push((dst, value, active));
                        }
                    }
                }
                if later && (self.design.separate_events || s.track_writes) {
                    for (dst, value, active) in lanes {
                        if !active.known() {
                            return Err("unknown event lane enable".into());
                        }
                        s.writes.push((
                            format!("{id}[lane{dst}]"),
                            address.clone(),
                            vec![value],
                            active.one,
                        ));
                    }
                    return Ok(());
                }
                let fixed_row = integer(&address);
                for row in lo..=hi {
                    if row < 0
                        || address.len() < usize::BITS as usize
                            && row as usize >= 1usize << address.len()
                    {
                        continue;
                    }
                    let map = if later { &mut s.pending } else { &mut s.vars };
                    let data = map.get_mut(&varname(id, row)).ok_or("undriven array row")?;
                    // Even a constant select must validate the other rows.
                    let hit = match fixed_row {
                        Some(k) if k != row as u128 => continue,
                        Some(_) => ONE,
                        None => f.binary("==", address.clone(), number(row as u128, address.len()))[0],
                    };
                    for &(dst, value, enabled) in &lanes {
                        let mask = f.mux_bit(hit, enabled, ZERO);
                        data[dst] = f.mux_bit(mask, value, data[dst]);
                    }
                }
                return Ok(());
            }
            if !matches!(&**base, Expr::Id(_)) {
                return Err("nested lvalue".into());
            }
            let (addr, below) = self.position(base, idx, r, s, bits.len())?;
            if below > 0 {
                if below == bits.len() {
                    return Ok(());
                }
                bits.drain(..below);
            }
            if let Some(&(lo, hi)) = s.arrays.get(id) {
                if later && (self.design.separate_events || s.track_writes) {
                    // Keep the write intent. Simultaneous writes must agree
                    // even if either port happens to rewrite the old data.
                    s.writes.push((id.to_string(), addr, bits, T));
                    return Ok(());
                }
                if let Some(i) = integer(&addr) {
                    target = varname(id, i as isize);
                } else {
                    for i in lo..=hi {
                        if i < 0
                            || addr.len() < usize::BITS as usize
                                && i as usize >= 1usize << addr.len()
                        {
                            continue;
                        }
                        let key = varname(id, i);
                        let eq = f.binary("==", addr.clone(), number(i as u128, addr.len()))[0];
                        let map = if later { &mut s.pending } else { &mut s.vars };
                        let prev = map.get(&key).ok_or("uninitialized indexed write")?;
                        let next = f.mux(eq, &bits, prev);
                        map.insert(key, next);
                    }
                    return Ok(());
                }
            } else {
                if let Some(k) = integer(&addr) {
                    offset = k.try_into().map_err(|_| "address overflow")?;
                } else {
                    let map = if later { &mut s.pending } else { &mut s.vars };
                    let word = map.get_mut(&target).ok_or("undriven packed write")?;
                    let bound = word.len();
                    for i in 0..bound {
                        if addr.len() < usize::BITS as usize && i >= (1usize << addr.len()) {
                            break;
                        }
                        let hit = f.binary("==", addr.clone(), number(i as u128, addr.len()))[0];
                        for (j, bit) in bits.iter().take(bound - i).enumerate() {
                            word[i + j] = f.mux_bit(hit, *bit, word[i + j]);
                        }
                    }
                    return Ok(());
                }
            }
        }
        let w = *s
            .widths
            .get(&target)
            .ok_or_else(|| format!("unknown target {target}"))?;
        // Out-of-range destination bits have no storage.
        if offset >= w {
            return Ok(());
        }
        bits.truncate(w - offset);
        let map = if later { &mut s.pending } else { &mut s.vars };
        if bits.len() == w {
            f.observe(&bits);
            map.insert(target, bits);
        } else {
            let old = map
                .entry(target)
                .or_insert_with(|| vec![Bit { one: 0, zero: 0 }; w]);
            old[offset..offset + bits.len()].copy_from_slice(&bits);
        }
        Ok(())
    }

    // Lowered LUTs consist of scalar choices with repeated pin references.
    // Both arms must really be one bit. Defer signed/offset, array, X and
    // unresolved operands to normal width propagation and driver checks.
    fn scalar_tree(&self, e: &Expr, s: &State) -> Option<Bit> {
        let bit = match e {
            Expr::Id(n) if n == "1'b0" => ZERO,
            Expr::Id(n) if n == "1'b1" => ONE,
            Expr::Id(n) if n != "$initstate" => {
                let bits = s.vars.get(n)?;
                if bits.len() != 1 || s.widths.get(n) != Some(&1) {
                    return None;
                }
                bits[0]
            }
            Expr::Slice(base, index, None) => {
                let (Expr::Id(n), Expr::Id(pos)) = (&**base, &**index) else {
                    return None;
                };
                let bits = s.vars.get(n)?;
                if s.arrays.contains_key(n)
                    || s.offsets
                        .get(n)
                        .is_some_and(|&(msb, lsb)| lsb != 0 || msb < 0)
                    || !pos.bytes().all(|x| x.is_ascii_digit())
                {
                    return None;
                }
                *bits.get(pos.parse::<usize>().ok()?)?
            }
            Expr::Choice(test, a, b) => {
                let select = self.scalar_tree(test, s)?;
                let x = self.scalar_tree(a, s)?;
                let y = self.scalar_tree(b, s)?;
                Bit::bool(self.circuit.select(select, x.one, y.one))
            }
            _ => return None,
        };
        (bit.one != 0 && bit.known()).then_some(bit)
    }

    fn execute(&self, a: &Action, s: &mut State, clocked: bool) -> Res<()> {
        let f = self.circuit;
        match a {
            Action::List(list) => {
                for action in list {
                    self.execute(action, s, clocked)?;
                }
            }
            Action::Declare(d) => self.declare(d, s, true)?,
            Action::Assign(lhs, rhs, later) => {
                if *later && !clocked {
                    return Err("mixed assignment scheduling".into());
                }
                let w = self.size(lhs, s)?;
                let scalar =
                    if self.design.is_gate && !clocked && w == 1 && matches!(rhs, Expr::Choice(..))
                    {
                        self.scalar_tree(rhs, s)
                    } else {
                        None
                    };
                let bits = if let Some(bit) = scalar {
                    vec![bit]
                } else {
                    f.resize(self.eval(rhs, s, w)?, w)
                };
                if clocked
                    && !self.design.template.widths.is_empty()
                    && !matches!(lhs, Expr::Join(_))
                    && !self.design.template.widths.contains_key(root(lhs)?)
                    && !self.design.template.arrays.contains_key(root(lhs)?)
                {
                    let local = root(lhs)?;
                    if *later || !s.widths.contains_key(local) {
                        return Err("invalid procedural temporary write".into());
                    }
                    self.write(lhs, bits, s, false)?;
                    s.immediate.insert(local.to_owned());
                    return Ok(());
                }
                if clocked && !later {
                    let Expr::Id(id) = lhs else {
                        return Err("partial blocking storage write".into());
                    };
                    s.vars.insert(id.clone(), bits.clone());
                    s.immediate.insert(id.clone());
                }
                self.write(lhs, bits, s, clocked)?;
            }
            Action::Branch(cond, yes, no) => {
                let test = f.truth(&self.eval(cond, s, 0)?);
                if test.one.abs() == 1 && (!f.gold_x || test.known()) {
                    self.execute(if test.one == T { yes } else { no }, s, clocked)?;
                    return Ok(());
                }
                // Discharge an unreachable fallthrough of a complete if/else
                // cascade before treating the missing arm as a possible latch.
                if !clocked
                    && !s.path.is_empty()
                    && matches!(&**no,Action::List(items) if items.is_empty())
                {
                    let mut path = s.path.clone();
                    path.push(-test.one);
                    let (n, db) = f.formula(&path);
                    if matches!(
                        crate::sat::checked(
                            n,
                            &db,
                            Some(std::time::Instant::now() + std::time::Duration::from_millis(50))
                        )?,
                        crate::sat::Verdict::Refuted(_)
                    ) {
                        return self.execute(yes, s, false);
                    }
                }
                let mut high = s.clone();
                high.assertions.clear();
                high.assumptions.clear();
                high.writes.clear();
                let mut low = high.clone();
                high.path.push(if f.gold_x { -test.zero } else { test.one });
                low.path.push(-test.one);
                self.execute(yes, &mut high, clocked)?;
                self.execute(no, &mut low, clocked)?;
                s.unresolved
                    .retain(|id| high.unresolved.contains(id) && low.unresolved.contains(id));
                let mask = if f.gold_x { test } else { Bit::bool(test.one) };
                let (dst, left, right) = if clocked {
                    (&mut s.pending, &high.pending, &low.pending)
                } else {
                    (&mut s.vars, &high.vars, &low.vars)
                };
                for (k, v) in left.iter() {
                    if let Some(other) = right.get(k) {
                        if v != other {
                            let mut joined = Vec::with_capacity(v.len());
                            for (&l, &r) in v.iter().zip(other) {
                                joined.push(if l == r {
                                    l
                                } else if l.one == 0 || r.one == 0 {
                                    Bit { one: 0, zero: 0 }
                                } else {
                                    f.mux_bit(mask, l, r)
                                });
                            }
                            f.observe(&joined);
                            dst.insert(k.clone(), joined);
                        } else if dst.get(k) != Some(v) {
                            // Both branches may have overwritten an earlier
                            // value identically, including just a part-select.
                            dst.insert(k.clone(), v.clone());
                        }
                    } else {
                        dst.remove(k);
                    }
                }
                for k in right.keys() {
                    if !left.contains_key(k) {
                        dst.remove(k);
                    }
                }
                if clocked {
                    for id in high.immediate.union(&low.immediate) {
                        if !s.widths.contains_key(id) {
                            continue;
                        }
                        let (Some(a), Some(b)) = (high.vars.get(id), low.vars.get(id)) else {
                            // A block-local value defined on only one path must
                            // not escape its branch.
                            s.vars.remove(id);
                            continue;
                        };
                        s.vars.insert(id.clone(), f.mux(mask, a, b));
                        s.immediate.insert(id.clone());
                    }
                }
                for (guard, branch) in [(-test.one, high), (test.one, low)] {
                    for (id, addr, data, en) in branch.writes {
                        s.writes.push((id, addr, data, f.and(-guard, en)));
                    }
                    s.assertions.extend(
                        branch
                            .assertions
                            .into_iter()
                            .filter(|x| *x != T)
                            .map(|l| f.or(guard, l)),
                    );
                    s.assumptions.extend(
                        branch
                            .assumptions
                            .into_iter()
                            .filter(|x| *x != T)
                            .map(|l| f.or(guard, l)),
                    );
                }
            }
            Action::Loop(id, init, test, step, body, _) => {
                if self
                    .design
                    .module
                    .names
                    .iter()
                    .any(|d| d.kind == "genvar" && d.name == *id)
                {
                    return Err(format!(
                        "procedural for requires a variable, found genvar {id}"
                    ));
                }
                // Unsigned repeated subtraction by a positive constant
                // terminates with exactly the remainder. Only recognize
                // the single blocking update, with an identical bound.
                if id.starts_with("$while_") {
                    if let (
                        Expr::Binary(op, lhs, rhs),
                        Action::Assign(dst, Expr::Binary(step, src, delta), false),
                    ) = (test, &**body)
                    {
                        if op == ">="
                            && step == "-"
                            && dst == &**lhs
                            && lhs == src
                            && rhs == delta
                            && matches!(dst, Expr::Id(_))
                            && !self.is_signed(dst, s)
                            && matches!(&**rhs,Expr::Id(k) if k.starts_with(|x:char|x.is_ascii_digit()))
                            && self.index(rhs, s).is_ok_and(|k| k > 0)
                            && !clocked
                        {
                            let rem = Expr::Binary("%".into(), lhs.clone(), rhs.clone());
                            return self.execute(
                                &Action::Assign(dst.clone(), rem, false),
                                s,
                                false,
                            );
                        }
                    }
                }
                // An inline int/integer loop variable has a signed 32-bit type.
                // A declared vector retains its original width and signedness.
                if !s.widths.contains_key(id) && !id.starts_with("$while_") {
                    s.signed.insert(id.clone());
                }
                let size = s.widths.get(id).copied().unwrap_or(32);
                let value = self.eval(init, s, size)?;
                s.widths.insert(id.clone(), size);
                s.vars.insert(id.clone(), fit(value, size));
                for _ in 0..=8192 {
                    // decimal_index handles nonnegative small counters. Other
                    // conditions need full expression sizing before comparison.
                    if self.index(test, s)? == 0 {
                        return Ok(());
                    }
                    self.execute(body, s, clocked)?;
                    if let (32, Expr::Binary(op, left, right)) = (size, step) {
                        if op == "+" {
                            if let (Some(x), Some(y)) = (plain_index(left, s), plain_index(right, s)) {
                                if let Some(v) = x.checked_add(y).filter(|&i| i <= i32::MAX as usize) {
                                    s.vars.insert(id.clone(), number(v as u128, size));
                                    continue;
                                }
                            }
                        }
                    }
                    let value = self.eval(step, s, size)?;
                    s.vars.insert(id.clone(), fit(value, size));
                }
                return Err("loop unrolling budget".into());
            }
            Action::Property(assert, e) => {
                let value = f.truth(&self.eval(e, s, 0)?).one;
                if *assert {
                    s.assertions.push(value);
                } else {
                    s.assumptions.push(value);
                }
            }
            Action::Active(events, body, _) if events.is_empty() => self.execute(body, s, false)?,
            Action::Active(..) | Action::Start(..) => {
                return Err("clocked generate region requires static expansion".into())
            }
            Action::Covered(tests, body) => {
                // A missing default retains old state unless every selector
                // valuation matches an arm. An X-valued selector can make
                // all hit predicates unknown even for a complete binary case.
                if !clocked && tests.len() <= 512 {
                    let mut hit = F;
                    let mut constants = BTreeSet::new();
                    let mut selector = None;
                    for e in tests {
                        hit = f.or(hit, f.truth(&self.eval(e, s, 0)?).one);
                        if f.gold_x && !f.gate.get() {
                            if let Expr::Binary(kind, key, pattern) = e {
                                // Extending an unsigned signal for comparison does not
                                // increase the number of possible selector values.
                                let domain = match key.as_ref() {
                                    Expr::CaseKey(raw, _) if matches!(raw.as_ref(), Expr::Id(_))
                                        && !self.is_signed(raw, s) => raw.as_ref(),
                                    other => other,
                                };
                                if kind == "case" && selector.is_none_or(|first| first == domain) {
                                    selector = Some(domain);
                                    let width = self.size(domain, s)?;
                                    if width <= 9 {
                                        let w = self.size(key, s)?.max(self.size(pattern, s)?);
                                        let mixed = !(self.is_signed(key, s) && self.is_signed(pattern, s));
                                        if let Some(n) = integer(&self.context(pattern, s, w, mixed)?)
                                            .filter(|n| *n < 1 << width)
                                        {
                                            constants.insert(n);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let enumerated = if let Some(key) = selector {
                        let width = self.size(key, s)?;
                        width <= 9 && constants.len() == 1 << width
                    } else {
                        false
                    };
                    let complete = if enumerated || hit == T {
                        true
                    } else if hit == F {
                        false
                    } else {
                        let (n, db) = f.formula(&[-hit]);
                        let until =
                            std::time::Instant::now() + std::time::Duration::from_millis(150);
                        matches!(
                            crate::sat::checked(n, &db, Some(until))?,
                            crate::sat::Verdict::Refuted(_)
                        )
                    };
                    if complete {
                        self.execute(body, s, clocked)?;
                    }
                }
            }
            Action::Reject(kind) => return Err(format!("reached {kind}")),
            Action::InstanceArray(..) => return Err("unexpanded instance array".into()),
            Action::Instance(module, label, params, actual) => {
                if !params.is_empty() {
                    return Err("unexpanded instance parameters".into());
                }
                let child = Design::build(self.design.lib, module, f, self.design.nesting + 1)?;
                if !child.regs.is_empty() {
                    return Err(format!("sequential instance {label}"));
                }
                let mut args = Signals::new();
                let mut outputs = BTreeMap::new();
                for (binding, e) in actual {
                    let pin = if let Some(index) = binding.strip_prefix('#') {
                        let i = index.parse::<usize>().map_err(|_| "invalid pin")?;
                        &child
                            .module
                            .names
                            .iter()
                            .filter(|d| matches!(d.kind.as_str(), "input" | "output"))
                            .nth(i)
                            .ok_or("excess ports")?
                            .name
                    } else {
                        binding
                    };
                    if let Some(&w) = child.inputs.get(pin) {
                        let a = fit(self.eval(e, s, w)?, w);
                        if args.insert(pin.clone(), a).is_some() {
                            return Err("duplicate binding".into());
                        }
                    } else if child.outputs.get(pin) == Some(&self.size(e, s)?) {
                        if outputs.insert(pin, e).is_some() {
                            return Err("duplicate output binding".into());
                        }
                    } else {
                        return Err(format!("unresolved pin {label}.{pin}"));
                    }
                }
                let frame = child.frame(f, &args, &Signals::new())?;
                for (pin, e) in outputs {
                    self.write(e, frame.signals[pin].clone(), s, false)?;
                }
                s.assertions.extend(frame.checks);
                s.assumptions.extend(frame.assumes);
            }
        }
        Ok(())
    }
}

impl<'a> Design<'a> {
    // Pure stimulus generators can intentionally omit a driver. Only the
    // simulator can observe such outputs as unknown.
    pub fn seed_undriven_outputs(&mut self) -> Res<()> {
        let mut assigned = BTreeSet::new();
        for a in self.setup.iter().chain(&self.module.body) {
            writes(a, &mut assigned)?;
        }
        for (name, &width) in &self.outputs {
            if !assigned.contains(name) && !self.regs.contains_key(name) {
                self.template.vars.insert(name.clone(), vec![X; width]);
            }
        }
        Ok(())
    }
    // Selection counts are exact only before optimizer rewrites on this
    // flat subset. Reject mixed structural selections instead of guessing.
    pub fn flat_equalities(&self, f: &Logic) -> Res<Vec<usize>> {
        let eval = Eval {
            circuit: f,
            design: self,
            level: 0,
        };
        let mut widths = vec![];
        if !self.module.synchronous.is_empty() {
            return Err("sequential equality selection".into());
        }
        for action in self.setup.iter().chain(&self.module.body) {
            match action {
                Action::Assign(_, Expr::Id(_), false) => {}
                Action::Assign(_, Expr::Binary(op, x, y), false)
                    if op == "==" && matches!((&**x, &**y), (Expr::Id(_), Expr::Id(_))) =>
                {
                    widths.push(
                        eval.size(x, &self.template)?
                            .max(eval.size(y, &self.template)?),
                    );
                }
                _ => return Err("non-flat equality selection".into()),
            }
        }
        Ok(widths)
    }
    pub(crate) fn offsets(&self) -> &BTreeMap<String, (isize, isize)> {
        &self.template.offsets
    }

    pub fn uniform_events(&self) -> bool {
        self.module.synchronous.first().is_some_and(|first| {
            self.module
                .synchronous
                .iter()
                .all(|p| p.events == first.events)
        })
    }

    pub fn names(&self) -> BTreeSet<String> {
        self.template.widths.keys().cloned().collect()
    }

    /// Match Yosys physical word numbers in declaration order, including
    /// nonzero and descending dimensions. The proof still checks the map.
    pub(crate) fn flat_words(&self, f: &Logic) -> Res<BTreeMap<String, String>> {
        let ctx = Eval {
            circuit: f,
            design: self,
            level: 0,
        };
        let mut flat = BTreeMap::new();
        for decl in &self.module.names {
            if decl.inner.is_none() || !self.template.arrays.contains_key(&decl.name) {
                continue;
            }
            let indices = |(lo, hi): (isize, isize)| {
                (0..=lo.abs_diff(hi)).map(move |j| {
                    if lo <= hi {
                        lo + j as isize
                    } else {
                        lo - j as isize
                    }
                })
            };
            let rows = ctx.range(&decl.rows, &self.template)?;
            let cols = ctx.range(&decl.inner, &self.template)?;
            let mut n = 0;
            for i in indices(rows) {
                for j in indices(cols) {
                    let key = varname(&varname(&decl.name, i), j);
                    if self.regs.contains_key(&key) {
                        flat.insert(varname(&decl.name, n), key);
                    }
                    n += 1;
                }
            }
        }
        Ok(flat)
    }
    pub fn build(lib: &'a Library, top: &str, f: &Logic, nesting: usize) -> Res<Self> {
        let _span = crate::profile::start(crate::profile::Stage::Model);
        if nesting > 24 {
            return Err("instance depth".into());
        }
        let module = lib.get(top).ok_or_else(|| format!("missing top {top}"))?;
        let mut design = Design {
            module,
            lib,
            prefixes: Default::default(),
            template: State::default(),
            setup: vec![],
            inputs: Widths::new(),
            outputs: Widths::new(),
            regs: Widths::new(),
            initial: Signals::new(),
            edge: None,
            asynchronous: None,
            visible_reset: None,
            separate_events: false,
            is_gate: f.gate.get(),
            sample_properties: false,
            nesting,
        };
        let mut s = State::default();
        // Header dimensions may refer to body localparams.
        let params = |d: &&Decl| matches!(d.kind.as_str(), "parameter" | "localparam");
        for d in module
            .names
            .iter()
            .filter(params)
            .chain(module.names.iter().filter(|d| !params(d)))
        {
            if s.widths.contains_key(&d.name) || s.arrays.contains_key(&d.name) {
                return Err(format!("duplicate name {}", d.name));
            }
            Eval {
                circuit: f,
                design: &design,
                level: 0,
            }
            .declare(d, &mut s, false)?;
            match d.kind.as_str() {
                "input" | "output" => {
                    // Keep the unpacked index in every public pin. Rows in
                    // ascending and descending declarations must retain
                    // their original subscripts, even with non-zero bases.
                    let pins = s.words(d.name.clone());
                    let group = if d.kind == "input" {
                        &mut design.inputs
                    } else {
                        &mut design.outputs
                    };
                    for key in pins {
                        let w = *s.widths.get(&key).ok_or("invalid array element width")?;
                        if group.insert(key, w).is_some() {
                            return Err("ambiguous array port name".into());
                        }
                    }
                }
                _ => {}
            }
            if !matches!(&*d.kind, "parameter" | "localparam") {
                if let Some(v) = &d.init {
                    design
                        .setup
                        .push(Action::Assign(Expr::Id(d.name.clone()), v.clone(), false));
                }
            }
        }
        // Procedural temporaries are scoped to their block. Their packed
        // slices participate in data flow, not in the state correspondence.
        fn local_targets(code: &Action, names: &mut BTreeSet<String>) {
            match code {
                Action::List(xs) => {
                    for x in xs {
                        local_targets(x, names);
                    }
                }
                Action::Branch(_, a, b) => {
                    local_targets(a, names);
                    local_targets(b, names);
                }
                Action::Loop(_, _, _, _, x, _) | Action::Covered(_, x) => local_targets(x, names),
                Action::Declare(d) => {
                    names.insert(d.name.clone());
                }
                _ => {}
            }
        }
        let mut used = BTreeSet::new();
        for p in &module.synchronous {
            let mut locals = BTreeSet::new();
            local_targets(&p.code, &mut locals);
            if locals.iter().any(|id| s.widths.contains_key(id)) {
                return Err("shadowed process variable".into());
            }
            let mut lanes = BTreeSet::new();
            Eval {
                circuit: f,
                design: &design,
                level: 0,
            }
            .driven_lanes(&p.code, &s, &mut lanes, &locals)?;
            if let Some((name, k)) = used.intersection(&lanes).next() {
                return Err(format!("multiple state drivers {name}[{k}]"));
            }
            used.extend(lanes);
            if p.events.len() > 2 {
                design.separate_events = true;
            }
            let edge = p.events[0].clone();
            let global = edge.0 == "$global_clock" && !s.widths.contains_key(&edge.0);
            if (!global && design.inputs.get(&edge.0) != Some(&1))
                || design.edge.as_ref().is_some_and(|old| *old != edge)
            {
                design.separate_events = true;
            }
            design.edge = Some(edge);
            if let Some(other) = p.events.get(1) {
                if design.asynchronous.as_ref().is_some_and(|r| r != other)
                    || design.inputs.get(&other.0) != Some(&1)
                {
                    design.separate_events = true;
                }
                design.asynchronous = Some(other.clone());
            }
            let mut written = BTreeSet::new();
            writes(&p.code, &mut written)?;
            for n in written {
                if locals.contains(&n) {
                    continue;
                }
                let keys = s.words(n);
                let array = keys.len() > 1;
                for key in keys {
                    let w = *s
                        .widths
                        .get(&key)
                        .ok_or_else(|| format!("unknown state {key}"))?;
                    if design.inputs.contains_key(&key) {
                        return Err(format!("clocked write to input {key}"));
                    }
                    if design.regs.insert(key.clone(), w).is_some() {
                        if array {
                            design.separate_events = true;
                        }
                    }
                }
            }
        }
        let mut continuous = vec![];
        for init in std::mem::take(&mut design.setup) {
            if let Action::Assign(Expr::Id(id), expr, _) = &init {
                if let Some(&width) = design.regs.get(id) {
                    let value = Eval {
                        circuit: f,
                        design: &design,
                        level: 0,
                    }
                    .eval(expr, &s, width)?;
                    design.initial.insert(id.clone(), fit(value, width));
                    continue;
                }
            }
            continuous.push(init);
        }
        design.setup = continuous;
        if !module.start.is_empty() {
            let mut st = s.clone();
            let ctx = Eval {
                circuit: f,
                design: &design,
                level: 0,
            };
            for a in &module.start {
                ctx.execute(a, &mut st, false).or_else(|error| {
                    if error == "mixed assignment scheduling" {
                        ctx.execute(a, &mut st, true)
                    } else {
                        Err(error)
                    }
                })?;
            }
            if !st.writes.is_empty() {
                return Err("multi-port memory initialization".into());
            }
            st.vars.extend(st.pending.owned());
            // An initialized alias of an equal-width register denotes
            // the same storage bits. Reject contradictory initial values.
            for op in &module.body {
                if let Action::Assign(Expr::Id(to), Expr::Id(from), false) = op {
                    if !design.regs.contains_key(from) || design.regs.get(from) != s.widths.get(to)
                    {
                        continue;
                    }
                    if let Some(bits) = st.vars.get(to).cloned() {
                        if st
                            .vars
                            .get(from)
                            .or_else(|| design.initial.get(from))
                            .is_some_and(|v| *v != bits)
                        {
                            return Err(format!("conflicting initialization of {to} and {from}"));
                        }
                        st.vars.insert(from.clone(), bits);
                    }
                }
            }
            // A read-only initialized array is part of the frame template.
            // Keep writable rows exclusively in the state/driver machinery.
            if !s.arrays.is_empty() {
                let mut driven = BTreeSet::new();
                for op in module.body.iter().chain(&design.setup) {
                    writes(op, &mut driven)?;
                }
                for (name, &(lo, hi)) in s.arrays.iter() {
                    if driven.contains(name) {
                        continue;
                    }
                    for row in lo..=hi {
                        let key = varname(name, row);
                        if !design.regs.contains_key(&key) {
                            if let Some(value) = st.vars.remove(&key) {
                                s.vars.insert(key, value);
                            }
                        }
                    }
                }
            }
            for key in design.regs.keys() {
                if let Some(v) = st.vars.remove(key) {
                    design.initial.insert(key.clone(), v);
                }
            }
        }
        for d in &module.names {
            if d.kind == "anyconst" || d.kind == "anyinit" {
                let word = f.formal_word(s.widths[&d.name]);
                if d.kind == "anyconst" {
                    s.vars.insert(d.name.clone(), word);
                } else if design.regs.contains_key(&d.name) {
                    design.initial.insert(d.name.clone(), word);
                } else {
                    return Err("anyinit requires a register".into());
                }
            }
        }
        design.template = s;
        Ok(design)
    }

    fn combinational(&self, f: &Logic, input: &Signals, state: &Signals) -> Res<State> {
        f.gate.set(self.is_gate);
        let mut s = self.template.clone();
        if self.inputs.len() != input.len() || self.regs.len() != state.len() {
            return Err("incomplete frame binding".into());
        }
        s.vars.extend(input.clone());
        s.vars.extend(state.clone());
        // async2sync keeps the sampled storage separate from the visible
        // reset mux. All combinational consumers see reset immediately.
        if let Some((pin, high, values)) = &self.visible_reset {
            let control = input[pin][0];
            let enabled = if *high { control } else { control.flip() };
            for (name, value) in values {
                s.vars
                    .insert(name.clone(), f.mux(enabled, value, &state[name]));
            }
        }
        for d in &self.module.names {
            match d.kind.as_str() {
                "anyseq" | "free_cell" => {
                    s.vars
                        .insert(d.name.clone(), f.formal_word(s.widths[&d.name]));
                }
                _ => {}
            }
        }
        s.pending = Shared(std::rc::Rc::new(state.clone()));
        let ctx = Eval {
            circuit: f,
            design: self,
            level: 0,
        };
        let mut deferred = Signals::new();
        let mut todo: Vec<_> = self.setup.iter().chain(&self.module.body).collect();
        // Defer only reads of unresolved nets. Roll back a deferred process
        // completely, so a partial write cannot satisfy its own dependencies.
        while !todo.is_empty() {
            let before = todo.len();
            let mut retry = vec![];
            let mut last = String::new();
            for a in todo {
                if matches!(a, Action::Assign(Expr::Id(_) | Expr::Slice(..), _, false)) {
                    match ctx.execute(a, &mut s, false) {
                        Ok(()) => {}
                        Err(e) if e.starts_with("undriven ") => {
                            last = e;
                            retry.push(a);
                        }
                        Err(e) => return Err(e),
                    }
                    continue;
                }
                let mut tmp = s.clone();
                match ctx.execute(a, &mut tmp, false) {
                    Ok(()) => s = tmp,
                    Err(e) if e.starts_with("undriven ") => {
                        last = e;
                        retry.push(a);
                    }
                    Err(e) => return Err(e),
                }
            }
            if retry.len() == before {
                let id = last.strip_prefix("undriven ").ok_or("deferred read")?;
                if deferred.len() >= 256 || deferred.contains_key(id) || s.vars.contains_key(id) {
                    return Err(format!("{last} ({} deferred processes)", retry.len()));
                }
                let width = s.widths.get(id).ok_or(last.clone())?;
                // A binary placeholder would discard X on a transparent
                // path. Independent rails allow exact simultaneous substitution.
                let place = if f.undef && !f.gold_x {
                    f.inputs(2 * width)
                        .chunks_exact(2)
                        .map(|x| Bit {
                            one: x[0].one,
                            zero: x[1].one,
                        })
                        .collect()
                } else {
                    f.inputs(*width)
                };
                s.vars.insert(id.to_owned(), place.clone());
                s.unresolved.insert(id.to_owned());
                deferred.insert(id.to_owned(), place);
            }
            todo = retry;
        }
        if !deferred.is_empty() {
            let mut links = std::collections::HashMap::new();
            let mut rails = vec![];
            for (id, symbols) in &deferred {
                if f.inspect
                    && s.unresolved.contains(id)
                    && self
                        .module
                        .names
                        .iter()
                        .any(|d| d.name == *id && d.kind == "wire" && d.init.is_none())
                {
                    f.floating.borrow_mut().insert(id.clone());
                    continue;
                }
                let bits = s.vars.get(id).ok_or("missing deferred output")?;
                if bits.len() != symbols.len() {
                    return Err("unresolved width".into());
                }
                for (&bit, placeholder) in bits.iter().zip(symbols) {
                    if bit.one == 0 || bit.zero == 0 || (placeholder.known() && !bit.known()) {
                        return Err(format!("unresolved 4-state net at {id}"));
                    }
                    links.insert(placeholder.one, bit.one);
                    if !placeholder.known() {
                        links.insert(placeholder.zero, bit.zero);
                        rails.push((placeholder.one, placeholder.zero));
                    }
                }
            }
            let remap = f.resolve_feedback(&links, &rails).map_err(|e| {
                format!(
                    "{e} at {}",
                    deferred.keys().cloned().collect::<Vec<_>>().join(",")
                )
            })?;
            let at = |l: Lit| remap[l.unsigned_abs() as usize] * l.signum();
            for word in s.vars.values_mut() {
                for bit in word {
                    bit.one = at(bit.one);
                    bit.zero = at(bit.zero);
                }
            }
            for val in s
                .assertions
                .iter_mut()
                .chain(s.assumptions.iter_mut())
                .chain(f.domains.borrow_mut().iter_mut())
            {
                *val = at(*val);
            }
        }
        for name in self.outputs.keys() {
            if s.vars
                .get(name)
                .is_none_or(|w| w.iter().any(|b| b.one == 0))
            {
                return Err(format!("undriven output {name}"));
            }
        }
        Ok(s)
    }

    pub fn sample_clocked_properties(&mut self, f: &Logic) -> Res<()> {
        if self.separate_events {
            return Err("async2sync requires a single sampling clock".into());
        }
        if let Some((pin, high)) = self.asynchronous.clone() {
            let mut reset = Signals::new();
            let ctx = Eval {
                design: self,
                circuit: f,
                level: 0,
            };
            for proc in self
                .module
                .synchronous
                .iter()
                .filter(|p| p.events.len() == 2)
            {
                let code = crate::clocking::unwrap_block(&proc.code);
                let Action::Branch(cond, yes, _) = code else {
                    return Err("expected outer asynchronous reset branch".into());
                };
                // Resolve only direct one-bit aliases of the event pin.
                // Evaluating both levels after linking also validates
                // named polarity parameters and rejects unrelated data.
                let level = |bit| -> Res<Bit> {
                    let mut state = self.template.clone();
                    state.vars.insert(pin.clone(), vec![bit]);
                    for a in &self.setup {
                        if let Action::Assign(Expr::Id(to), Expr::Id(from), false) = a {
                            if state.widths.get(to) == Some(&1)
                                && state.vars.get(from).is_some_and(|w| w.len() == 1)
                            {
                                let value = state.vars[from].clone();
                                state.vars.insert(to.clone(), value);
                            }
                        }
                    }
                    Ok(f.truth(&ctx.eval(cond, &state, 0)?))
                };
                let positive = match (level(ZERO)?, level(ONE)?) {
                    (ZERO, ONE) => true,
                    (ONE, ZERO) => false,
                    _ => return Err("reset condition does not track its asynchronous event".into()),
                };
                if positive != high {
                    return Err("control and sensitivity mismatch".into());
                }
                let mut assigned = BTreeSet::new();
                writes(code, &mut assigned)?;
                let mut temp = self.template.clone();
                ctx.execute(yes, &mut temp, true)?;
                for name in assigned {
                    for name in self.template.words(name) {
                        let word = temp
                            .pending
                            .get(&name)
                            .ok_or("incomplete asynchronous reset")?;
                        if word.iter().any(|b| *b != ZERO && *b != ONE)
                            || reset.insert(name, word.clone()).is_some()
                        {
                            return Err("ambiguous asynchronous reset value".into());
                        }
                    }
                }
            }
            self.visible_reset = Some((pin, high, reset));
            self.asynchronous = None;
        }
        if self.edge.is_some() {
            for id in ["$sampled_assert", "$sampled_assume"] {
                if self.template.widths.contains_key(id) {
                    return Err(format!("reserved property state {id}"));
                }
                self.regs.insert(id.into(), 1);
                self.initial.insert(id.into(), vec![ONE]);
            }
            self.sample_properties = true;
        }
        Ok(())
    }

    pub fn frame(&self, f: &Logic, input: &Signals, state: &Signals) -> Res<Frame> {
        self.transition(f, input, state, false)
    }

    pub fn transition(
        &self,
        f: &Logic,
        input: &Signals,
        state: &Signals,
        track_writes: bool,
    ) -> Res<Frame> {
        let _span = crate::profile::start(crate::profile::Stage::Frame);
        f.domains.borrow_mut().clear();
        let mut s = self.combinational(f, input, state)?;
        s.track_writes = track_writes;
        let direct_checks = s.assertions.len();
        let direct_assumes = s.assumptions.len();
        let ctx = Eval {
            circuit: f,
            design: self,
            level: 0,
        };
        if !self.separate_events {
            for p in &self.module.synchronous {
                ctx.execute(&p.code, &mut s, true)?;
                for id in std::mem::take(&mut s.immediate) {
                    if let Some(prev) = state.get(&id) {
                        s.vars.insert(id, prev.clone());
                    } else {
                        s.vars.remove(&id);
                    }
                }
            }
        }
        if self.sample_properties {
            // A sampled predicate is visible after its clock edge. Preserve
            // combinational properties at the current frame, including t=1.
            for (id, values, first) in [
                ("$sampled_assert", &mut s.assertions, direct_checks),
                ("$sampled_assume", &mut s.assumptions, direct_assumes),
            ] {
                if values.len() > first {
                    let sampled = f.all(values.drain(first..));
                    s.pending.insert(id.into(), vec![Bit::bool(sampled)]);
                    values.push(state[id][0].one);
                }
            }
        }
        Ok(Frame {
            writes: s.writes,
            signals: s.vars.owned(),
            offsets: s.offsets.owned(),
            next: s.pending.owned(),
            checks: s.assertions,
            assumes: s.assumptions,
            domain: std::mem::take(&mut *f.domains.borrow_mut()),
        })
    }

    // Every process observes the same pre-event state. Compare its response
    // separately to avoid assigning a priority to unrelated clocks.
    pub fn reactions(&self, f: &Logic, input: &Signals, state: &Signals) -> Res<Vec<Signals>> {
        let _span = crate::profile::start(crate::profile::Stage::Frame);
        let s = self.combinational(f, input, state)?;
        let ctx = Eval {
            circuit: f,
            design: self,
            level: 0,
        };
        let mut result = vec![];
        for process in &self.module.synchronous {
            let mut one = s.clone();
            let mut fields = Signals::new();
            for (i, (name, edge)) in process.events.iter().enumerate() {
                if name == "$global_clock" && !s.widths.contains_key(name) {
                    fields.insert(format!("global:{i}:{edge}"), vec![ONE]);
                    continue;
                }
                let control = s.vars.get(name).ok_or("missing edge signal")?;
                if control.len() != 1 {
                    return Err("non-scalar control".into());
                }
                fields.insert(format!("event:{i}:{edge}"), control.clone());
            }
            ctx.execute(&process.code, &mut one, true)?;
            if !one.assertions.is_empty() || !one.assumptions.is_empty() {
                return Err("event properties".into());
            }
            for (name, next) in one.pending.iter() {
                if &state[name] != next {
                    fields.insert(format!("next:{name}"), next.clone());
                }
            }
            for (i, (name, addr, data, en)) in one.writes.into_iter().enumerate() {
                let key = format!("write:{name}:{i}");
                fields.insert(format!("{key}:enable"), vec![Bit::bool(en)]);
                fields.insert(
                    format!("{key}:addr"),
                    f.mux(Bit::bool(en), &addr, &vec![ZERO; addr.len()]),
                );
                fields.insert(
                    format!("{key}:data"),
                    f.mux(Bit::bool(en), &data, &vec![ZERO; data.len()]),
                );
            }
            result.push(fields);
        }
        Ok(result)
    }
}
