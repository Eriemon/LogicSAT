//! Compare the full state update relation of a flattened Yosys JSON module
//! to an elaborated RTL design. A reference register is never a free cut.
use crate::decompose::{identity, Groups};
use crate::logic::{Bit, Logic, Word, F, ONE, T, X, ZERO};
use crate::rtl::Res;
use crate::sat::{Answer, Lit};
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::time::{Duration, Instant};
type Pins = BTreeMap<String, Lit>;
type Object = serde_json::Map<String, Value>;

fn map(v: &Value) -> Res<&Object> {
    v.as_object().ok_or_else(|| "expected JSON object".into())
}
fn bits(v: &Value) -> Res<&[Value]> {
    v.as_array()
        .filter(|a| !a.is_empty() && a.len() <= 1_048_576)
        .map(Vec::as_slice)
        .ok_or_else(|| "missing or invalid vector".into())
}
fn wire(v: &Value) -> Res<u64> {
    v.as_u64()
        .filter(|x| *x >= 2)
        .ok_or_else(|| "invalid net number".into())
}
fn param(c: &Value, k: &str) -> Res<usize> {
    let s = c["parameters"][k]
        .as_str()
        .ok_or_else(|| format!("missing {k}"))?;
    if s.is_empty() || !s.bytes().all(|x| x == b'0' || x == b'1') {
        return Err(format!("invalid {k}"));
    }
    usize::from_str_radix(s, 2).map_err(|_| format!("invalid {k}"))
}
fn flag(c: &Value, k: &str) -> Res<bool> {
    match param(c, k)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(format!("non-binary {k}")),
    }
}
fn scalar(a: &[Bit]) -> Res<Bit> {
    if let [x] = a {
        Ok(*x)
    } else {
        Err("control must be scalar".into())
    }
}
fn fit(mut word: Word, n: usize, sign: bool) -> Word {
    let pad = if sign { *word.last().unwrap() } else { ZERO };
    word.resize(n, pad);
    word
}
fn level(bit: Bit, active: bool) -> Bit {
    if active {
        bit
    } else {
        bit.flip()
    }
}
fn constant(c: char) -> Res<Bit> {
    match c {
        '0' => Ok(ZERO),
        '1' => Ok(ONE),
        'x' => Ok(X),
        _ => Err("unsupported constant or high impedance".into()),
    }
}

// Each count refers to an identity established on the actual multiplier
// or adder cone. An exhausted budget leaves the circuit intact for SAT.
#[derive(Default)]
struct Network {
    nets: HashMap<u64, Bit>,
    masked: HashMap<u64, (Bit, Bit)>,
    decode_keys: HashMap<u64, (Word, usize)>,
    exclusions: HashMap<u64, (Word, usize)>,
    operands: Vec<(Word, Option<u128>, Lit)>,
    matched: HashMap<(Word, Option<u128>), (Word, Lit)>,
    attempts: usize,
    split_word: Vec<Lit>,
    decoders: usize,
    products: usize,
    sums: usize,
    skipped: usize,
}
impl Network {
    // A guarded dividend needs equality on the entire valid domain.
    // For a variable operand prove unconditional equality of every
    // replaced bit. Neither sampling nor a state invariant is assumed.
    fn shared_operand(&mut self, f: &Logic, a: &Word, d: Option<u128>) -> Res<Option<(Word, Lit)>> {
        if self.operands.is_empty() || d.is_some_and(|n| n <= 1 || n.is_power_of_two()) {
            return Ok(None);
        }
        let key = (a.clone(), d);
        if let Some(pair) = self.matched.get(&key) {
            return Ok(Some(pair.clone()));
        }
        if self.operands.iter().any(|(v, k, _)| *k == d && v == a) {
            return Ok(None);
        }
        let valid = f.all(a.iter().map(|x| f.defined(*x)));
        if valid == F {
            return Ok(None);
        }
        if d.is_none() && valid != T {
            return Ok(None);
        }
        let mut best = None;
        let mut longest = 0;
        for (other, k, defined) in &self.operands {
            if d != *k || a.len() != other.len() || self.attempts >= 32 {
                continue;
            }
            self.attempts += 1;
            let stop = Instant::now() + Duration::from_millis(700);
            // Splitting the disjunction of differing bits keeps mux
            // proofs small. All slices share one absolute deadline.
            let mut prefix = 0;
            for (part, candidate) in a.chunks(4).zip(other.chunks(4)) {
                let equal = f.all(
                    part.iter()
                        .zip(candidate)
                        .map(|(p, q)| -f.xor(p.one, q.one)),
                );
                let bad = f.and(valid, -f.and(equal, *defined));
                if !matches!(crate::decompose::query(f, &[bad], stop)?, Answer::Unsat) {
                    break;
                }
                prefix += part.len();
            }
            // Never discard a differing or unproved bit. On two-state
            // inputs a checked low prefix can still share partial products.
            // A guarded dividend must close as a whole.
            if prefix > longest && (d.is_none() || prefix == a.len()) {
                longest = prefix;
                best = Some(other);
                if prefix == a.len() {
                    break;
                }
            }
        }
        let Some(other) = best else { return Ok(None) };
        let mut result = a.clone();
        result[..longest].copy_from_slice(&other[..longest]);
        let pair = (result, valid);
        self.matched.insert(key, pair.clone());
        Ok(Some(pair))
    }

    fn read(&self, v: &Value) -> Res<Word> {
        bits(v)?
            .iter()
            .map(|x| {
                if let Some(s) = x.as_str().filter(|s| s.len() == 1) {
                    return constant(s.as_bytes()[0] as char);
                }
                let id = wire(x)?;
                self.nets
                    .get(&id)
                    .copied()
                    .ok_or_else(|| format!("unconnected net {id}"))
            })
            .collect()
    }
    fn bind(&mut self, p: &Value, x: &[Bit]) -> Res<()> {
        let names = bits(p)?;
        if names.len() != x.len() {
            return Err("pin width mismatch".into());
        }
        for (name, &val) in names.iter().zip(x) {
            let k = wire(name)?;
            if self.nets.insert(k, val).is_some() {
                return Err(format!("multiple drivers for {k}"));
            }
        }
        Ok(())
    }
    // A selector is a search hint, never a free cut. Include its driver
    // when rebuilding each branch even if synthesis factored the decoder.
    fn partition_word(f: &Logic, address: &[Bit], data: &[Bit]) -> Vec<Lit> {
        if !(2..=4).contains(&address.len())
            || !address.iter().all(|v| v.known() && v.one.abs() > 1)
            || f.operations().len() <= 8192
            || !data
                .iter()
                .any(|x| x.one.abs() > 1 && !matches!(f.node(x.one.abs()), crate::logic::Op::Input))
            || f.replay_cone(data.iter().map(|x| x.one)).len() <= 8192
        {
            return Vec::new();
        }
        let mut bits: Vec<_> = address.iter().map(|x| x.one.abs()).collect();
        bits.sort_unstable();
        bits.dedup();
        bits
    }

    // A parallel case generated from a memory often has one comparator
    // per word. Prove uniqueness from a common binary address and distinct
    // constants, then build a balanced mux with explicit default leaves.
    fn decode(&mut self, f: &Logic, select: &Value, b: &Word, default: &Word) -> Option<Word> {
        let indices = select.as_array()?;
        if indices.len() < 4 {
            return None;
        }
        let (address, _) = self.decode_keys.get(&indices[0].as_u64()?)?;
        let n = 1usize.checked_shl(address.len() as u32)?;
        if n > indices.len() * 2 {
            return None;
        }
        let mut seen = HashSet::new();
        let mut words = vec![default.clone(); n];
        for (s, arm) in indices.iter().zip(b.chunks(default.len())) {
            let (bus, number) = self.decode_keys.get(&s.as_u64()?)?;
            if bus != address || *number >= n || !seen.insert(*number) {
                return None;
            }
            words[*number] = arm.to_vec();
        }
        if self.split_word.is_empty() && indices.len() == n && default.len() >= 16 {
            self.split_word = Self::partition_word(f, address, b);
        }
        for &bit in address {
            words = words
                .chunks_exact(2)
                .map(|pair| f.mux(bit, &pair[1], &pair[0]))
                .collect();
        }
        let result = words.pop()?;
        let ok = Bit::bool(f.all(address.iter().map(|x| f.or(x.one, x.zero))));
        Some(f.mux(ok, &result, &vec![X; default.len()]))
    }
    // Keep an arbitrary payload behind each invalid word. An enabled
    // consumer must prove the validity bit too. Inactive arithmetic need
    // not replicate a control mux at every bit of every iteration.
    fn raw(&self, p: &Value) -> Res<(Word, Word)> {
        let mut data = vec![];
        let mut valid = vec![];
        for x in bits(p)? {
            if let Some(s) = x.as_str().filter(|s| s.len() == 1) {
                let b = constant(s.as_bytes()[0] as char)?;
                data.push(if b == X { ZERO } else { b });
                valid.push(if b == X { ZERO } else { ONE });
            } else {
                let k = wire(x)?;
                let b = *self.nets.get(&k).ok_or("unknown operand")?;
                if let Some(&(raw, en)) = self.masked.get(&k) {
                    data.push(raw);
                    valid.push(en);
                } else {
                    data.push(b);
                    valid.push(ONE);
                }
            }
        }
        Ok((data, valid))
    }
    fn guarded(&mut self, f: &Logic, p: &Value, word: &[Bit], en: &[Bit]) -> Res<()> {
        if word.len() != en.len() {
            return Err("invalid mask dimension".into());
        }
        let mut restored = Vec::new();
        for ((x, &b), &valid) in bits(p)?.iter().zip(word).zip(en) {
            if valid != ONE {
                self.masked.insert(wire(x)?, (b, valid));
                restored.push(f.mux(valid, &[b], &[X])[0]);
            } else {
                restored.push(b);
            }
        }
        self.bind(p, &restored)
    }
    // An OR of every address comparison except one is the complement
    // of the missing equality on binary addresses. Reject any duplicate,
    // different address or missing code. Preserve X for an unknown index.
    fn missing_code(&self, v: &Value) -> Option<(Word, usize)> {
        let ids = v.as_array()?;
        let (bus, _) = self.decode_keys.get(&ids.first()?.as_u64()?)?;
        let n = 1usize.checked_shl(bus.len() as u32)?;
        if ids.len() + 1 != n {
            return None;
        }
        let mut present = vec![false; n];
        for id in ids {
            let (key, x) = self.decode_keys.get(&id.as_u64()?)?;
            if key != bus || *x >= n || std::mem::replace(&mut present[*x], true) {
                return None;
            }
        }
        Some((bus.clone(), present.iter().position(|v| !*v)?))
    }
    fn complement(&self, f: &Logic, select: &Value, b: &Word, w: usize) -> Option<Word> {
        let [a, z] = select.as_array()?.as_slice() else {
            return None;
        };
        let (a, z) = (a.as_u64()?, z.as_u64()?);
        let (direct, other, offset) = if self.decode_keys.contains_key(&a) {
            (a, z, 0)
        } else {
            (z, a, w)
        };
        let (address, k) = self.decode_keys.get(&direct)?;
        if self.exclusions.get(&other)? != self.decode_keys.get(&direct)? {
            return None;
        }
        let data: Word = address.iter().map(|b| Bit::bool(b.one)).collect();
        let hit = Bit::bool(f.same(&data, &crate::logic::number(*k as u128, data.len()), false));
        let input = f.mux(hit, &b[offset..offset + w], &b[w - offset..w - offset + w]);
        let valid = Bit::bool(f.all(address.iter().map(|v| f.defined(*v))));
        Some(f.mux(valid, &input, &vec![X; w]))
    }
    fn lower(&mut self, f: &Logic, c: &Value) -> Res<()> {
        let kind = c["type"].as_str().ok_or("cell type")?;
        let p = &c["connections"];
        let w = bits(&p["Y"])?.len();
        // A case comparison between a definite binary bit and Z is
        // false. Never conflate X with Z on an unspecified operand.
        if matches!(kind, "$eqx" | "$nex") && w == 1 {
            for (x, y) in [("A", "B"), ("B", "A")] {
                let lhs = bits(&p[x])?;
                let rhs = bits(&p[y])?;
                if lhs.len() == rhs.len()
                    && lhs.iter().any(|v| v == "z")
                    && self.read(&p[y])?.iter().all(|b| b.known())
                {
                    if param(c, "A_WIDTH")? != lhs.len()
                        || param(c, "B_WIDTH")? != rhs.len()
                        || param(c, "Y_WIDTH")? != 1
                    {
                        return Err("case equality width".into());
                    }
                    return self.bind(&p["Y"], &[if kind == "$eqx" { ZERO } else { ONE }]);
                }
            }
        }
        let a = self.read(&p["A"])?;
        let b = if p.get("B").is_some() {
            self.read(&p["B"])?
        } else {
            vec![]
        };
        for (name, length) in [
            ("A_WIDTH", a.len()),
            ("B_WIDTH", b.len()),
            ("Y_WIDTH", w),
            ("WIDTH", w),
        ] {
            if c["parameters"].get(name).is_some() && param(c, name)? != length {
                return Err(format!("{name} conflict"));
            }
        }
        let sa = c["parameters"].get("A_SIGNED").is_some() && flag(c, "A_SIGNED")?;
        let sb = c["parameters"].get("B_SIGNED").is_some() && flag(c, "B_SIGNED")?;
        let signed = sa && sb;
        if a.len() < usize::BITS as usize && w == 1 {
            let literal = match kind {
                "$logic_not" => Some(0),
                "$eq" if b.len() == a.len() => crate::logic::integer(&b),
                _ => None,
            };
            if let Some(k) = literal {
                self.decode_keys
                    .insert(wire(&bits(&p["Y"])?[0])?, (a.clone(), k as usize));
            }
        }
        if kind == "$reduce_or" && w == 1 {
            if let Some(key) = self.missing_code(&p["A"]) {
                self.exclusions.insert(wire(&bits(&p["Y"])?[0])?, key);
            }
        }
        let mut mask = None;
        let (a, b) = if matches!(
            kind,
            "$mul" | "$div" | "$mod" | "$add" | "$sub" | "$ge" | "$lt" | "$gt" | "$le"
        ) && !a.iter().chain(&b).all(|x| x.known())
        {
            let (lhs, vl) = self.raw(&p["A"])?;
            let (rhs, vr) = self.raw(&p["B"])?;
            let enable = f.all(vl.iter().chain(&vr).map(|x| x.one));
            mask = Some(vec![Bit::bool(enable); w]);
            (lhs, rhs)
        } else {
            (a, b)
        };
        let y = match kind {
            "$mux" | "$pmux" => {
                let s = self.read(&p["S"])?;
                if a.len() != w
                    || b.len() != w * s.len()
                    || (kind == "$mux" && s.len() != 1)
                    || (kind == "$pmux" && param(c, "S_WIDTH")? != s.len())
                {
                    return Err("mux widths".into());
                }
                // Comparator-controlled binary muxes may survive after
                // parallel mux lowering. Never infer one-hot behavior.
                if kind == "$mux"
                    && w >= 16
                    && self.split_word.is_empty()
                    && f.operations().len() > 8192
                {
                    if let Some((bus, _)) =
                        p["S"][0].as_u64().and_then(|id| self.decode_keys.get(&id))
                    {
                        if bus.iter().all(|x| {
                            x.one.abs() > 1
                                && !matches!(f.node(x.one.abs()), crate::logic::Op::Input)
                        }) {
                            for data in [&a, &b] {
                                self.split_word = Self::partition_word(f, bus, data);
                                if !self.split_word.is_empty() {
                                    break;
                                }
                            }
                        }
                    }
                }
                if kind == "$mux" && (!s[0].known() || !a.iter().chain(&b).all(|x| x.known())) {
                    let (mut x, u) = self.raw(&p["A"])?;
                    let (mut y, v) = self.raw(&p["B"])?;
                    let (sel, valid) = self.raw(&p["S"])?;
                    if sel[0].known() {
                        for j in 0..w {
                            if u[j] == ZERO {
                                x[j] = y[j];
                            }
                            if v[j] == ZERO {
                                y[j] = x[j];
                            }
                        }
                        let z = f.mux(sel[0], &y, &x);
                        let mut m = f.mux(sel[0], &v, &u);
                        for bit in &mut m {
                            *bit = f.bit("&", *bit, valid[0]);
                        }
                        return self.guarded(f, &p["Y"], &z, &m);
                    }
                }
                if kind == "$pmux" {
                    if a.iter().all(|x| *x == X) {
                        if let Some(word) = self.complement(f, &p["S"], &b, w) {
                            self.decoders += 1;
                            return self.bind(&p["Y"], &word);
                        }
                    }
                    if let Some(word) = self.decode(f, &p["S"], &b, &a) {
                        self.decoders += 1;
                        return self.bind(&p["Y"], &word);
                    }
                }
                let distinct = if kind == "$pmux" && s.iter().all(|x| x.known()) {
                    let mut unique = HashSet::new();
                    let mut address = None;
                    bits(&p["S"])?.iter().all(|wire| {
                        let Some((bus, index)) =
                            wire.as_u64().and_then(|n| self.decode_keys.get(&n))
                        else {
                            return false;
                        };
                        let shared = address.get_or_insert(bus);
                        *shared == bus && unique.insert(*index)
                    })
                } else {
                    false
                };
                let mut r = a;
                let mut any = ZERO;
                let mut clash = ZERO;
                for (&sel, arm) in s.iter().zip(b.chunks(w)) {
                    r = f.mux(sel, arm, &r);
                    if !distinct {
                        clash = f.bit("|", clash, f.bit("&", any, sel));
                        any = f.bit("|", any, sel);
                    }
                }
                if kind == "$pmux" && clash != ZERO {
                    f.mux(clash, &vec![X; w], &r)
                } else {
                    r
                }
            }
            "$not" => fit(a, w, sa).into_iter().map(Bit::flip).collect(),
            "$neg" => f.binary("-", vec![ZERO; w], fit(a, w, sa)),
            "$logic_not" => vec![f.truth(&a).flip()],
            "$reduce_or" | "$reduce_bool" => vec![f.truth(&a)],
            "$reduce_and" => vec![a.iter().fold(ONE, |x, &y| f.bit("&", x, y))],
            "$reduce_xor" => vec![a.iter().fold(ZERO, |x, &y| f.bit("^", x, y))],
            "$logic_and" | "$logic_or" => {
                if b.is_empty() {
                    return Err("missing operand".into());
                }
                vec![f.bit(
                    if kind == "$logic_and" { "&" } else { "|" },
                    f.truth(&a),
                    f.truth(&b),
                )]
            }
            "$shl" | "$shr" | "$sshl" | "$sshr" | "$shift" | "$shiftx" => {
                if b.is_empty() {
                    return Err("shift amount".into());
                }
                let n = w.max(a.len());
                let mut x = fit(a, n, sa);
                let fill = if kind == "$shiftx" {
                    X
                } else if kind == "$sshr" && sa {
                    x[n - 1]
                } else {
                    ZERO
                };
                let left = matches!(kind, "$shl" | "$sshl");
                let arithmetic = matches!(kind, "$shift" | "$shiftx") && sb;
                let sign = if arithmetic { b[b.len() - 1] } else { ZERO };
                let amount = if arithmetic {
                    f.mux(sign, &f.binary("-", vec![ZERO; b.len()], b.clone()), &b)
                } else {
                    b
                };
                let shifted = |v: &Word, to_left: bool, k: usize| -> Word {
                    (0..n)
                        .map(|i| {
                            if to_left {
                                i.checked_sub(k)
                            } else {
                                i.checked_add(k)
                            }
                            .and_then(|i| v.get(i))
                            .copied()
                            .unwrap_or(fill)
                        })
                        .collect()
                };
                for (j, sel) in amount.into_iter().enumerate() {
                    if sel == ZERO {
                        continue;
                    }
                    let k = 1usize.checked_shl(j as u32).unwrap_or(n).min(n);
                    let mut alt = shifted(&x, left, k);
                    if arithmetic {
                        alt = f.mux(sign, &shifted(&x, true, k), &alt);
                    }
                    x = f.mux(sel, &alt, &x);
                }
                x.truncate(w);
                x
            }
            _ => {
                let op = match kind {
                    "$add" => "+",
                    "$sub" => "-",
                    "$mul" => "*",
                    "$div" => "/",
                    "$mod" => "%",
                    "$eq" => "==",
                    "$ne" => "!=",
                    "$eqx" => "===",
                    "$nex" => "!==",
                    "$lt" => "<",
                    "$le" => "<=",
                    "$gt" => ">",
                    "$ge" => ">=",
                    "$and" => "&",
                    "$or" => "|",
                    "$xor" => "^",
                    "$xnor" => "~^",
                    _ => return Err(format!("unsupported cell {kind}")),
                };
                if b.is_empty() {
                    return Err("missing B".into());
                }
                let n = w.max(a.len()).max(b.len());
                let mut a = fit(a, n, signed);
                let mut b = fit(b, n, signed);
                if signed && matches!(op, "<" | "<=" | ">" | ">=") {
                    a[n - 1] = a[n - 1].flip();
                    b[n - 1] = b[n - 1].flip();
                }
                if matches!(op, "/" | "%") && (16..=64).contains(&n) && !signed {
                    if let Some(divisor) = crate::logic::integer(&b) {
                        if let Some((replacement, valid)) =
                            self.shared_operand(f, &a, Some(divisor))?
                        {
                            a = replacement;
                            let mut bits = mask.unwrap_or_else(|| vec![ONE; w]);
                            for m in &mut bits {
                                *m = f.bit("&", *m, Bit::bool(valid));
                            }
                            mask = Some(bits);
                        }
                    }
                }
                // Synthesis can turn an indexed read into a tree of
                // comparator-driven muxes. Share only a proved equal input.
                if (matches!(op, "*" | "/" | "%") || (op == "+" && n >= 32))
                    && (16..=64).contains(&n)
                    && crate::logic::integer(&b).is_none()
                    && crate::logic::integer(&a).is_none()
                {
                    for input in [&mut a, &mut b] {
                        if let Some((word, T)) = self.shared_operand(f, input, None)? {
                            *input = word;
                            println!("c checked arithmetic operand width={n}");
                        }
                    }
                }
                let mut y = if signed && matches!(op, "/" | "%") {
                    f.signed_divide(op, a.clone(), b.clone())
                } else {
                    f.binary(op, a.clone(), b.clone())
                };
                if matches!(op, "/" | "%") {
                    y = f.mux(f.truth(&b), &y, &vec![X; y.len()]);
                }
                if y.len() < w {
                    y.resize(w, ZERO);
                }
                y.truncate(w);
                if matches!(op, "*" | "+" | "-") && w >= 4 {
                    if identity(f, op, &a[..w], &b[..w], &y) {
                        if op == "*" {
                            self.products += 1;
                        } else {
                            self.sums += 1;
                        }
                    } else {
                        self.skipped += 1;
                    }
                }
                y
            }
        };
        if let Some(m) = mask {
            self.guarded(f, &p["Y"], &y, &m)
        } else {
            self.bind(&p["Y"], &y)
        }
    }
}

fn state_names(
    nets: &Object,
    inputs: &Pins,
    aliases: &BTreeMap<String, String>,
) -> Res<HashMap<u64, String>> {
    let mut names = HashMap::new();
    let mut ambiguous = HashSet::new();
    // Net names are only proposals. Q and D and every observed output
    // must still be checked symbolically, independently of naming.
    // A two-dimensional unpacked memory may be emitted as one flat bank.
    // This proposes an injective correspondence, not a verified equality.
    for (name, info) in nets {
        let n = name.replace('\\', "");
        let n = aliases.get(&n).map(String::as_str).unwrap_or(&n);
        let short = n.replace('.', "$");
        for (i, id) in bits(&info["bits"])?.iter().enumerate() {
            let Some(k) = id.as_u64() else { continue };
            let latch = format!("$storage_q_{n}");
            for prefix in [n, short.as_str(), latch.as_str()] {
                let suffix = format!("{prefix}_{i}");
                if inputs.contains_key(&format!("q_{suffix}")) {
                    if names.insert(k, suffix.clone()).is_some_and(|x| x != suffix) {
                        ambiguous.insert(k);
                    }
                    break;
                }
            }
        }
    }
    // Synthesis may insert a generate label or rename an anonymous block.
    // Only propose a name when exactly one old word can match it.
    let mut endings = HashMap::<String, Vec<&str>>::new();
    for word in inputs
        .keys()
        .filter_map(|q| q.strip_prefix("q_").and_then(|q| q.strip_suffix("_0")))
    {
        if let Some((_, tail)) = word.rsplit_once('.') {
            endings.entry(tail.to_owned()).or_default().push(word);
        }
    }
    let mut flattened = HashMap::new();
    for (name, info) in nets {
        if name.starts_with('$') || !name.contains('.') {
            continue;
        }
        let parts: Vec<_> = name.split('.').collect();
        let mut candidates = Vec::new();
        for skip in 0..parts.len() - 1 {
            let key = parts
                .iter()
                .enumerate()
                .filter_map(|(j, s)| (j != skip).then_some(*s))
                .collect::<Vec<_>>()
                .join(".");
            if inputs.contains_key(&format!("q_{key}_0")) {
                candidates.push(key);
            }
        }
        if candidates.is_empty() && parts[0].starts_with("genblk") {
            if let Some([key]) = endings.get(*parts.last().unwrap()).map(Vec::as_slice) {
                candidates.push((*key).into());
            }
        }
        if let [key] = candidates.as_slice() {
            for (i, bit) in bits(&info["bits"])?.iter().enumerate() {
                if let Some(id) = bit.as_u64() {
                    let k = format!("{key}_{i}");
                    if inputs.contains_key(&format!("q_{k}"))
                        && flattened
                            .insert(id, k.clone())
                            .is_some_and(|prev| prev != k)
                    {
                        ambiguous.insert(id);
                    }
                }
            }
        }
    }
    for (id, k) in flattened {
        names.entry(id).or_insert(k);
    }
    for n in ambiguous {
        names.remove(&n);
    }
    Ok(names)
}

fn vector(pins: &Pins, name: &str, len: usize) -> Res<Word> {
    (0..len)
        .map(|j| {
            pins.get(&format!("{name}_{j}"))
                .copied()
                .map(Bit::bool)
                .ok_or_else(|| format!("missing pin {name}_{j}"))
        })
        .collect()
}

// A split-clock memory exposes ordered write intents. Expand an enabled
// write only into the addressed physical word, using the old state for
// all right hand sides. Different processes never acquire a priority.
fn expand_writes(
    f: &Logic,
    outputs: &Pins,
    inputs: &Pins,
    writes: &mut HashMap<String, Vec<(String, Lit)>>,
) -> Res<()> {
    let mut requests = BTreeMap::new();
    for name in outputs.keys() {
        let Some((process, rest)) = name.split_once("_write:") else {
            continue;
        };
        let (id, field) = rest.rsplit_once(':').ok_or("write field")?;
        let (memory, index) = id.rsplit_once(':').ok_or("write index")?;
        let (kind, bit) = field.rsplit_once('_').ok_or("write bit")?;
        let entry = requests
            .entry((
                process,
                index.parse::<usize>().map_err(|_| "write order")?,
                memory,
            ))
            .or_insert([0usize; 3]);
        let idx = match kind {
            "enable" => 0,
            "addr" => 1,
            "data" => 2,
            _ => return Err("write signal".into()),
        };
        if bit.parse::<usize>().is_err() {
            return Err("write index".into());
        }
        entry[idx] += 1;
    }
    let mut touched = HashSet::new();
    for ((process, id, memory), [e, a, b]) in requests {
        if e != 1 || a == 0 || b == 0 || memory.contains("[lane") {
            return Err("unsupported partial write intent".into());
        }
        let base = format!("{process}_write:{memory}:{id}");
        let enable = outputs[&format!("{base}:enable_0")];
        let addr = vector(outputs, &format!("{base}:addr"), a)?;
        let data = vector(outputs, &format!("{base}:data"), b)?;
        let prefix = format!("q_{memory}[");
        let mut rows = 0;
        for (pin, &q) in inputs
            .range(prefix.clone()..)
            .take_while(|(name, _)| name.starts_with(&prefix))
        {
            let (row, j) = pin[prefix.len()..]
                .split_once("]_")
                .ok_or("nested write index")?;
            let row = row.parse::<usize>().map_err(|_| "memory base")?;
            let j = j.parse::<usize>().map_err(|_| "memory lane")?;
            let bit = data.get(j).ok_or("write width")?.one;
            rows += 1;
            if a < usize::BITS as usize && row >= (1usize << a) {
                continue;
            }
            let hit = f.and(
                enable,
                f.same(&addr, &crate::logic::number(row as u128, a), false),
            );
            let key = pin[2..].to_string();
            let port = writes.entry(key.clone()).or_default();
            if touched.insert((process, key.clone())) {
                if port.iter().any(|(owner, v)| owner == process && *v != q) {
                    return Err(format!("mixed direct and dynamic write {key}"));
                }
                port.retain(|(owner, _)| owner != process);
                port.push((process.into(), q));
            }
            let (_, old) = port
                .iter_mut()
                .find(|(owner, _)| owner == process)
                .ok_or("memory owner")?;
            *old = f.mux(Bit::bool(hit), &[Bit::bool(bit)], &[Bit::bool(*old)])[0].one;
        }
        if rows == 0 || rows % b != 0 {
            return Err(format!("unbound write {memory}"));
        }
    }
    Ok(())
}

fn controls(
    outputs: &Pins,
) -> Res<(
    HashMap<String, Vec<(usize, Bit)>>,
    HashMap<String, Vec<(String, Lit)>>,
)> {
    let mut events: HashMap<String, Vec<(usize, Bit)>> = HashMap::new();
    let mut writes: HashMap<String, Vec<(String, Lit)>> = HashMap::new();
    for (name, &lit) in outputs {
        if !name.starts_with('e') {
            continue;
        }
        let (prefix, kind) = name.split_once('_').ok_or("event key")?;
        if let Some(target) = kind.strip_prefix("next:") {
            writes
                .entry(target.into())
                .or_default()
                .push((prefix.into(), lit));
        } else if let Some(meta) = kind.strip_prefix("event:") {
            let (idx, edge) = meta.split_once(':').ok_or("event metadata")?;
            let rising = match edge {
                "true_0" => true,
                "false_0" => false,
                _ => return Err("invalid edge".into()),
            };
            events.entry(prefix.into()).or_default().push((
                idx.parse().map_err(|_| "event index")?,
                level(Bit::bool(lit), rising),
            ));
        } else if kind != "global:0:true_0" && !kind.starts_with("write:") {
            return Err(format!("unsupported event {name}"));
        }
    }
    for pins in events.values_mut() {
        pins.sort_by_key(|p| p.0);
    }
    Ok((events, writes))
}

// Derive invariants from zero only under an explicit zero initialization
// contract. Each projection has a single event signature. Other state bits
// and all inputs remain arbitrary, even if they share the same clock.
fn reachable(
    f: &Logic,
    inputs: &Pins,
    outputs: &Pins,
    events: &HashMap<String, Vec<(usize, Bit)>>,
    writes: &HashMap<String, Vec<(String, Lit)>>,
    reset: Option<Lit>,
    deadline: Instant,
) -> Res<Lit> {
    // A single active reset sample may fix some, but not all, words.
    // Unreset memory and data-dependent bits remain universally quantified.
    let mut seed_value = HashMap::new();
    let image = if let Some(pin) = reset {
        let edge = events
            .values()
            .next()
            .and_then(|x| x.first())
            .ok_or("missing clock")?
            .1;
        if !edge.known()
            || edge.one.abs() == pin.abs()
            || !inputs
                .iter()
                .any(|(name, &x)| name.starts_with("i_") && x == edge.one.abs())
            || events.values().any(|e| {
                e.is_empty()
                    || e[0].1 != edge
                    || e.len() > 2
                    || e.get(1).is_some_and(|x| x.1 != Bit::bool(pin))
            })
            || outputs.keys().any(|k| k.contains("_global:"))
        {
            return Err("reset prefix needs a common primary clock and compatible reset".into());
        }
        Some(f.resolve(&HashMap::from([(pin.abs(), pin.signum())]))?)
    } else {
        None
    };
    let mut next = BTreeMap::new();
    let mut guards = vec![];
    let mut clocks = HashMap::new();
    let mut words: BTreeMap<&str, Vec<(usize, Lit)>> = BTreeMap::new();
    for (pin, &q) in inputs {
        let Some(k) = pin.strip_prefix("q_") else {
            continue;
        };
        let Some((base, pos)) = k.rsplit_once('_') else {
            continue;
        };
        if base.contains('[') {
            continue;
        }
        // A structural self-loop never changes. This applies to partial
        // vectors as well, even if no reaction mentions the unchanged bit.
        if reset.is_none()
            && outputs.get(&format!("d_{k}")) == Some(&q)
            && writes.get(k).is_none_or(|w| w.iter().all(|(_, v)| *v == q))
        {
            guards.push(-q);
            continue;
        }
        let Some(items) = writes.get(k) else {
            continue;
        };
        let active: Vec<_> = items.iter().filter(|(_, x)| *x != q).collect();
        let [item] = active.as_slice() else {
            continue;
        };
        let Some(clock) = events.get(&item.0) else {
            continue;
        };
        if clock.is_empty() || clock.len() > 2 || outputs.get(&format!("d_{k}")) != Some(&item.1) {
            continue;
        }
        let initial = if let Some(ref map) = image {
            let lit = map[item.1.unsigned_abs() as usize] * item.1.signum();
            if lit.abs() != 1 {
                continue;
            }
            lit == 1
        } else {
            false
        };
        seed_value.insert(q, initial);
        words
            .entry(base)
            .or_default()
            .push((pos.parse().map_err(|_| "register bit")?, q));
        next.insert(q, item.1);
        clocks.insert(q, clock);
    }
    if reset.is_some() && seed_value.is_empty() {
        return Err("reset did not determine a control register".into());
    }
    let initial = |x: &Lit| (*x, vec![if seed_value[x] { u64::MAX } else { 0 }]);
    let mut seen = HashSet::new();
    let limit = deadline.min(Instant::now() + Duration::from_secs(2));
    for word in words.values_mut() {
        if word.len() > 8 || Instant::now() >= limit {
            continue;
        }
        word.sort_unstable();
        let high = word.last().unwrap().1;
        let d = next[&high];
        // An initial high-bit value can constrain a later frame only
        // if its complement is impossible after every transition.
        let sign = if seed_value[&high] { -1 } else { 1 };
        let stop = limit.min(Instant::now() + Duration::from_millis(60));
        if matches!(
            crate::decompose::query(f, &[-high * sign, d * sign], stop)?,
            Answer::Unsat
        ) {
            guards.push(-high * sign);
            continue;
        }
        let mut vars: Vec<_> = word.iter().map(|&(_, x)| x).collect();
        let support = f.support(&vars.iter().map(|q| Bit::bool(next[q])).collect());
        vars.extend(
            support
                .into_iter()
                .filter(|x| next.contains_key(x) && clocks[x] == clocks[&high]),
        );
        vars.sort_unstable();
        vars.dedup();
        if vars.len() > 16
            || !vars.iter().all(|x| clocks[x] == clocks[&high])
            || !seen.insert(vars.clone())
        {
            continue;
        }
        let seed = vars.iter().map(initial).collect();
        // Reuse the original unblocked closure check, with no preconditions.
        let mut invariant = vec![];
        crate::netlist::close_projection(
            f,
            vars,
            |x| next[&x],
            &seed,
            &mut invariant,
            &[],
            limit.min(Instant::now() + Duration::from_millis(350)),
        )?;
        guards.extend(invariant);
    }
    let mut domains: BTreeMap<Vec<Lit>, Vec<Lit>> = BTreeMap::new();
    for word in words.values().filter(|w| w.len() <= 4) {
        for &(_, q) in word {
            let signature = clocks[&q]
                .iter()
                .map(|(_, level)| level.one)
                .collect::<Vec<_>>();
            if clocks[&q].iter().all(|(_, c)| c.known()) {
                domains.entry(signature).or_default().push(q);
            }
        }
    }
    for mut vars in domains.into_values() {
        if vars.len() > 13 || vars.len() < 2 || Instant::now() >= limit {
            continue;
        }
        vars.sort_unstable();
        if !seen.insert(vars.clone()) {
            continue;
        }
        let seed = vars.iter().map(initial).collect();
        let mut invariant = vec![];
        crate::netlist::close_projection(
            f,
            vars,
            |x| next[&x],
            &seed,
            &mut invariant,
            &[],
            limit.min(Instant::now() + Duration::from_millis(480)),
        )?;
        guards.extend(invariant);
    }
    println!(
        "c checked {} invariants={}",
        if reset.is_some() { "reset" } else { "zero" },
        guards.len()
    );
    Ok(f.all(guards))
}

// The q/d/i and event tags belong to the boundary protocol. A user
// identifier only joins bits and matching old and next values.
pub(crate) struct Register {
    pub q: Word,
    pub d: Word,
    explicit: bool,
}

pub(crate) struct Transition {
    pub words: BTreeMap<String, Register>,
    pub reset: Lit,
    pub enables: Vec<Lit>,
}

impl Transition {
    pub fn read(f: &Logic, p: &Pins, out: &Pins) -> Option<Self> {
        let clock = *out.get("e0_event:0:true_0")?;
        let reset = *out.get("e0_event:1:true_0")?;
        let primary: HashSet<_> = p.iter().filter(|(k, _)| k.starts_with("i_"))
            .map(|(_, &bit)| bit).collect();
        if clock == reset || !primary.contains(&clock) || !primary.contains(&reset)
            || out.keys().any(|k| k.starts_with('e') && !k.starts_with("e0_next:")
                && k != "e0_event:0:true_0" && k != "e0_event:1:true_0") {
            return None;
        }
        let ops = f.operations();
        let input = |bit: Lit| bit > 1 && matches!(ops.get(bit as usize), Some(crate::logic::Op::Input));
        if !primary.iter().all(|&x| input(x)) { return None; }
        let mut seen = primary.clone();
        let mut words = BTreeMap::new();
        for pin in p.keys() {
            let Some(key) = pin.strip_prefix("q_").and_then(|k| k.strip_suffix("_0")) else {
                continue;
            };
            let mut q = Vec::new();
            let mut d = Vec::new();
            let mut explicit = true;
            for j in 0.. {
                let Some(&old) = p.get(&format!("q_{key}_{j}")) else { break };
                let next = *out.get(&format!("d_{key}_{j}"))?;
                let write = out.get(&format!("e0_next:{key}_{j}"));
                if !input(old) || !seen.insert(old) || write.copied().unwrap_or(old) != next {
                    return None;
                }
                explicit &= write.is_some();
                q.push(Bit::bool(old));
                d.push(Bit::bool(next));
            }
            words.insert(key.to_owned(), Register { q, d, explicit });
        }
        // Every state bit must belong to a single contiguous word.
        if seen.len() != primary.len() + p.keys().filter(|k| k.starts_with("q_")).count() {
            return None;
        }
        let enables = primary.into_iter().filter(|&x| x != clock && x != reset).collect();
        Some(Self { words, reset, enables })
    }

    pub fn sample(&self, f: &Logic, set: &[(&Register, usize)], admit: bool) -> Res<Vec<bool>> {
        let mut m = vec![false; f.operations().len()];
        if admit {
            for &x in &self.enables { m[x as usize] = true; }
        }
        for &(r, value) in set {
            for (j, bit) in r.q.iter().enumerate() {
                m[bit.one as usize] = j < usize::BITS as usize && (value >> j) & 1 != 0;
            }
        }
        f.replay(&mut m, &[])?;
        Ok(m)
    }
}

impl Register {
    pub fn reads(&self, m: &[bool], value: usize) -> bool {
        self.d.iter().enumerate().all(|(j,b)| {
            crate::sat::holds(m, b.one) == (j < usize::BITS as usize && (value >> j) & 1 != 0)
        })
    }
}

// Refuse ambiguous roles. A name or a traversal order must never break a tie.
pub(crate) fn unique<T>(mut choices: impl Iterator<Item = T>) -> Option<T> {
    let first = choices.next()?;
    choices.next().is_none().then_some(first)
}

fn tree_roles<'a>(f: &Logic, view: &'a Transition) -> Res<Option<[&'a Register; 12]>> {
    let scalar: Vec<_> = view.words.iter().filter(|(k,r)| !k.contains('[') && r.explicit)
        .map(|(_,r)| r).collect();
    let mut reset = vec![false; f.operations().len()];
    reset[view.reset as usize] = true;
    f.replay(&mut reset, &[])?;
    // Pointer slots reset to the null pointer. Payload words may have
    // exactly the same packed width, but do not share this transition.
    let pointers = |r: &&Register| r.d.iter().all(|b| crate::sat::holds(&reset,b.one));
    let width = unique((3..=5).filter(|w| {
        let bits = (1usize << (w-1)) * w;
        scalar.iter().copied().filter(pointers).filter(|r| r.q.len() == bits).count() == 3
    }));
    let Some(w) = width else { return Ok(None) };
    let bits = (1usize << (w-1)) * w;
    let candidates = |n| scalar.iter().copied().filter(move |r| r.q.len() == n);
    let Some(done) = unique(candidates(1)) else { return Ok(None) };
    let init = view.sample(f, &[], true)?;
    let Some(top) = unique(candidates(2).filter(|r| r.reads(&init, 1))) else { return Ok(None) };
    let start = view.sample(f, &[(top,1)], false)?;
    let walk = view.sample(f, &[(top,2)], false)?;
    let controls = || scalar.iter().copied().filter(|r| (2..=3).contains(&r.q.len()) && r.q != top.q);
    let Some(build) = unique(controls().filter(|r| !r.reads(&start,0) && r.reads(&walk,0)))
        else { return Ok(None) };
    let Some(sort) = unique(controls().filter(|r| !r.reads(&walk,0) && r.reads(&start,0)))
        else { return Ok(None) };

    // During traversal a stack write uses its pointer. The current
    // node is the pointer whose successor reads that stack.
    let mut stacks = Vec::new();
    let mut children = Vec::new();
    for mem in candidates(bits).filter(pointers) {
        if f.cone_intersects(&mem.d, &sort.q) { stacks.push(mem); }
        else { children.push(mem); }
    }
    let ([stack], [left,right]) = (stacks.as_slice(),children.as_slice()) else {
        return Ok(None);
    };
    let addresses = || candidates(w).filter(|r| r.q != build.q && r.q != sort.q);
    let Some(node) = unique(addresses().filter(|r| f.cone_intersects(&r.d,&stack.q)))
        else { return Ok(None) };
    let Some(sp) = unique(addresses().filter(|r| r.q != node.q && f.cone_intersects(&stack.d,&r.q)))
        else { return Ok(None) };
    let Some(root) = unique(addresses().filter(|r| r.q != node.q && r.reads(&reset,(1<<w)-1)))
        else { return Ok(None) };
    // The allocation and input counters are constrained equal in the
    // invariant. Identify both by their build-phase update dependencies.
    let pair: Vec<_> = addresses().filter(|r| r.q != root.q && r.q != node.q && r.q != sp.q
        && f.cone_intersects(&r.d, &build.q) && !f.cone_intersects(&r.d,&sort.q)).collect();
    let [a,b] = pair.as_slice() else { return Ok(None) };
    let allocates = |r: &Register| {
        f.cone_intersects(&left.d, &r.q) || f.cone_intersects(&right.d, &r.q)
    };
    let (nf, idx) = match (allocates(a), allocates(b)) {
        (true, false) => (*a, *b),
        (false, true) => (*b, *a),
        _ => return Ok(None),
    };
    Ok(Some([top,build,sort,nf,idx,root,node,sp,left,right,stack,done]))
}

pub(crate) fn ordered_tree(
    f: &Logic, p: &Pins, out: &Pins, base: Lit, deadline: Instant,
) -> Res<Option<Lit>> {
    let Some(view) = Transition::read(f,p,out) else { return Ok(None) };
    let Some(roles) = tree_roles(f, &view)? else { return Ok(None) };
    check_tree(f, roles, base, deadline)
}

pub(crate) fn check_tree(
    f: &Logic, roles: [&Register; 12], base: Lit, deadline: Instant,
) -> Res<Option<Lit>> {
    use crate::logic::number;
    let width = roles[7].q.len();
    if !(3..=5).contains(&width) { return Ok(None); }
    let n = 1usize << (width-1);
    let null = 2*n-1;
    let bw = roles[1].q.len();
    let sw = roles[2].q.len();
    if !(2..=3).contains(&bw) || !(2..=3).contains(&sw) { return Ok(None); }
    let mut old = Vec::new();
    let mut new = Vec::new();
    let mut vars = HashSet::new();
    for (reg,len) in roles.into_iter().zip([2,bw,sw,width,width,width,width,width,
                                          n*width,n*width,n*width,1]) {
        if !reg.explicit || reg.q.len() != len || reg.d.len() != len
            || !reg.q.iter().all(|b| vars.insert(b.one)) {
            return Ok(None);
        }
        old.push(reg.q.clone());
        new.push(reg.d.clone());
    }
    // Determine which traversal and insert phases to propose by probing
    // one transition. Closure, not these examples, decides admissibility.
    let probe = |top: usize, build: usize, sort: usize| -> Res<Vec<usize>> {
        let mut m = vec![false; f.operations().len()];
        for (bus, k) in old.iter().zip([top, build, sort, 0, 0, null]) {
            for (i, x) in bus.iter().enumerate() {
                m[x.one as usize] = k >> i & 1 != 0;
            }
        }
        // Child tables are interchangeable. Probe a leaf independent
        // of which of the two tables is visited first.
        for children in &old[8..10] {
            for x in &children[..width] {
                m[x.one as usize] = true;
            }
        }
        f.replay(&mut m, &[])?;
        Ok(new
            .iter()
            .take(4)
            .map(|bus| {
                bus.iter()
                    .enumerate()
                    .map(|(i, x)| usize::from(crate::sat::holds(&m, x.one)) << i)
                    .sum()
            })
            .collect())
    };
    let direct = probe(1, 0, 0)?[1] == 2;
    let first = probe(1, 1, 0)?[3] == 1;
    let pop_reads_current = probe(2, 0, 2)?[2] == 3;
    let after_visit = probe(2, 0, 3)?[2];
    let null_walk = after_visit == 1;
    // With a separate right-child test, the visit advances to phase 4
    // and a missing child returns to pop, rather than completing the walk.
    // The probe only proposes the shape. Every edge is checked below.
    let check_right = sw == 3 && after_visit == 4 && probe(2, 0, 4)?[2] == 2;
    let lt = |a: &[Bit], b: &[Bit]| f.binary("<", a.to_vec(), b.to_vec())[0].one;
    let val = |i: usize| number(i as u128, width);
    let eq = |a: &[Bit], k: usize| f.same(a, &number(k as u128, a.len()), false);
    let shape = |v: &[Word]| {
        let [top, b, s, nf, idx, root, node, sp, left, right, stack, done] = v else {
            unreachable!()
        };
        let building = eq(top, 1);
        let sorting = eq(top, 2);
        let mut rules = vec![f.or(eq(top, 0), f.or(building, sorting))];
        let active = f.or(building, sorting);
        let mut tree = vec![
            -lt(&val(n), nf),
            f.same(nf, idx, false),
            f.or(
                f.and(eq(nf, 0), eq(root, null)),
                f.and(-eq(nf, 0), eq(root, 0)),
            ),
        ];
        for mem in [left, right] {
            for (j, ch) in mem.chunks_exact(width).enumerate() {
                tree.push(f.or(eq(ch, null), f.and(lt(&val(j), ch), lt(ch, nf))));
            }
        }
        rules.push(f.or(-active, f.all(tree)));
        // A short state register may never leave the first allocation.
        // Keep this proposal only if SAT also excludes all exits.
        if sw == 2 {
            rules.push(-sorting);
            rules.push(-done[0].one);
            rules.push(f.or(
                -building,
                f.all([
                    -lt(&val(1), nf),
                    f.or(-eq(b, 2), eq(nf, 0)),
                    f.or(-eq(b, 3), f.and(eq(nf, 1), eq(node, 0))),
                ]),
            ));
            return rules;
        }
        let insert = eq(b, 2);
        let compare = eq(b, 1);
        let mut build = vec![
            eq(sp, 0),
            f.or(
                f.or(eq(b, 0), eq(b, 3)),
                f.and(f.or(insert, compare), lt(nf, &val(n))),
            ),
            f.or(-eq(b, 3), eq(nf, n)),
        ];
        let reader = if direct {
            f.or(compare, insert)
        } else {
            insert
        };
        let safe = if first {
            lt(node, nf)
        } else {
            f.or(eq(nf, 0), lt(node, nf))
        };
        build.push(f.or(-reader, safe));
        if direct {
            build.push(f.or(-compare, -eq(nf, 0)));
        }
        rules.push(f.or(-building, f.all(build)));
        let end = if check_right { 5 } else { 4 };
        let mut walk = vec![eq(nf, n), -lt(&val(n), sp), -lt(&number(end, 3), s)];
        let current = f.any([
            eq(s, 3),
            if check_right { eq(s, 4) } else { F },
            if pop_reads_current { eq(s, 2) } else { F },
        ]);
        let read = f.or(
            current,
            if null_walk {
                f.and(eq(s, 1), -eq(node, null))
            } else {
                eq(s, 1)
            },
        );
        walk.push(f.or(-read, lt(node, nf)));
        let mut last: Option<&[Bit]> = None;
        for (j, word) in stack.chunks_exact(width).enumerate() {
            let mut safe = lt(word, nf);
            if let Some(prev) = last {
                safe = f.and(safe, lt(prev, word));
            }
            safe = f.and(safe, f.or(-read, lt(word, node)));
            walk.push(f.or(-lt(&val(j), sp), safe));
            last = Some(word);
        }
        rules.push(f.or(-sorting, f.all(walk)));
        rules
    };
    let current = f.all(shape(&old));
    // The initial predicate only refers to distinct state inputs. Replay
    // its actual all-zero assignment before checking the inductive step.
    let mut zero = vec![false; f.operations().len()];
    f.replay(&mut zero, &[])?;
    if !crate::sat::holds(&zero, current) {
        return Ok(None);
    }
    let mut proof = Groups {
        guard: Some(f.and(base, current)),
        ..Default::default()
    };
    for (i, rule) in shape(&new).iter().enumerate() {
        proof.add("tree", i, &[-rule]);
    }
    if matches!(proof.solve(f, deadline)?, Answer::Unsat) {
        println!(
            "c ordered tree closed entries={n} done_excluded={} check_right={check_right}",
            sw == 2
        );
        return Ok(Some(current));
    }
    Ok(None)
}

// Prove a post-reset output property even when matching all internal
// registers is too strong. Unretained state is universally quantified
// separately for each circuit. This never changes the equivalence verdict.
pub(crate) fn constant_outputs(
    f: &Logic,
    reset: Lit,
    updates: &[(Lit, Bit, Bit)],
    ports: &[(Bit, Bit)],
    validity: &[Lit],
    deadline: Instant,
) -> Res<Option<(usize, usize)>> {
    use crate::logic::Op;
    if ports.is_empty() || updates.is_empty() {
        return Ok(None);
    }
    let mut requirements = validity.to_vec();
    for &(_, a, b) in updates {
        requirements.extend([f.defined(a), f.defined(b)]);
    }
    for &(a, b) in ports {
        requirements.extend([f.defined(a), f.defined(b)]);
    }
    let defined = f.all(requirements);
    let graph = f.operations();
    // -1 and +1 are forced values; zero denotes a free binary value.
    // No cancellation that relies on comparing the two machines is used.
    let project = |fixed: &[Lit]| {
        let mut z = vec![0i8; graph.len()];
        z[1] = 1;
        for &x in fixed {
            z[x.unsigned_abs() as usize] = x.signum() as i8;
        }
        for (i, op) in graph.iter().enumerate().skip(2) {
            let at = |x: Lit| z[x.unsigned_abs() as usize] * x.signum() as i8;
            z[i] = match *op {
                Op::Input => continue,
                Op::And(a, b) => at(a).min(at(b)),
                Op::Parity(a, b) => -at(a) * at(b),
            };
        }
        z
    };
    let read = |z: &[i8], x: Lit| z[x.unsigned_abs() as usize] as Lit * x.signum();
    let initial = project(&[reset]);
    let mut kept: Vec<_> = updates
        .iter()
        .filter_map(|&(q, a, b)| {
            let value = read(&initial, a.one);
            (value != 0 && value == read(&initial, b.one)).then_some((value * q, a.one, b.one))
        })
        .collect();
    loop {
        if kept.is_empty() || Instant::now() >= deadline {
            return Ok(None);
        }
        let fixed: Vec<_> = kept.iter().map(|t| t.0).collect();
        let step = project(&fixed);
        kept.retain(|&(x, a, b)| read(&step, a) == x.signum() && read(&step, b) == x.signum());
        if kept.len() != fixed.len() {
            continue;
        }
        let mut high = 0;
        for &(a, b) in ports {
            let value = read(&step, a.one);
            if value == 0 || value != read(&step, b.one) {
                return Ok(None);
            }
            high += usize::from(value > 0);
        }
        drop(graph);
        // Check all loads at reset and every subsequent transition. Also
        // recheck the proposed invariant and all outputs with SAT and RUP.
        let invariant = f.all(fixed);
        let allowed = f.or(reset, invariant);
        let mut bad = vec![f.and(allowed, -defined)];
        for &(x, a, b) in &kept {
            let sign = x.signum();
            bad.push(f.and(allowed, f.or(-sign * a, -sign * b)));
        }
        for &(a, b) in ports {
            let sign = read(&step, a.one);
            bad.push(f.and(invariant, f.or(-sign * a.one, -sign * b.one)));
        }
        return Ok(matches!(
            crate::decompose::query(f, &[f.any(bad)], deadline)?,
            Answer::Unsat
        )
        .then_some((kept.len(), high)));
    }
}

pub(crate) fn run(
    f: &Logic,
    top: &str,
    path: &str,
    zero: bool,
    reset: Option<(String, bool)>,
    inputs: &Pins,
    outputs: &Pins,
    valid_names: &BTreeMap<Lit, String>,
    operands: Vec<(Word, Option<u128>, Lit)>,
    feedback: Option<&str>,
    aliases: &BTreeMap<String, String>,
    pads: &std::collections::BTreeSet<String>,
) -> Res<bool> {
    if let Some(id) = feedback {
        println!("c potential delta feedback on {id} in combinational NBA");
    }
    let bytes = std::fs::read(path).map_err(|e| e.to_string())?;
    let json: Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    drop(bytes);
    let m = &json["modules"][top];
    let ports = map(&m["ports"])?;
    let mut net = Network {
        operands,
        ..Default::default()
    };
    let mut groups = Groups::default();
    let mut port_in = 0;
    let mut port_out = 0;
    let mut pad_mux = HashMap::new();
    let mut pad_enable = HashMap::new();
    for (name, p) in ports {
        let width = bits(&p["bits"])?.len();
        if pads.contains(name) != (p["direction"] == "inout") {
            return Err(format!("port direction {name}"));
        }
        match p["direction"].as_str() {
            Some("inout") => {
                // Only one full-bus Z/data mux, with a separate arbitrary
                // external sample on release and a checked output enable.
                let mut drivers = map(&m["cells"])?
                    .values()
                    .filter(|c| c["type"] == "$mux" && c["connections"]["Y"] == p["bits"]);
                drivers.next().ok_or("no full bus driver")?;
                if drivers.next().is_some() {
                    return Err("several pad drivers".into());
                }
                let key = wire(&bits(&p["bits"])?[0])?;
                let external = vector(inputs, &format!("i_{name}$external"), width)?;
                let enable = vector(outputs, &format!("o_{name}$oe"), 1)?;
                if pad_mux.insert(key, (name, external, enable)).is_some() {
                    return Err("aliased bus".into());
                }
                port_in += width;
                port_out += width + 1;
            }
            Some("input") => {
                net.bind(&p["bits"], &vector(inputs, &format!("i_{name}"), width)?)?;
                port_in += width;
            }
            Some("output") => port_out += width,
            _ => return Err(format!("unsupported bidirectional port {name}")),
        }
    }
    if port_out == 0
        || inputs.keys().filter(|x| x.starts_with("i_")).count() != port_in
        || outputs.keys().filter(|x| x.starts_with("o_")).count() != port_out
        || inputs.contains_key("initial_phase")
    {
        return Err("interface or phase mismatch".into());
    }
    let names = state_names(map(&m["netnames"])?, inputs, aliases)?;
    let (events, mut writes) = controls(outputs)?;
    expand_writes(f, outputs, inputs, &mut writes)?;
    let decode_timer = crate::profile::group("reference_decode");
    let mut history = Pins::new();
    let mut regs = vec![];
    let mut latches = vec![];
    let mut logic = vec![];
    let mut bound = HashSet::new();
    let mut used = HashSet::new();
    for (id, c) in map(&m["cells"])? {
        let kind = c["type"].as_str().ok_or("cell type")?;
        let p = &c["connections"];
        match kind {
            "$scopeinfo" => continue,
            "$dff" | "$adff" | "$aldff" | "$dffsr" | "$dlatch" | "$adlatch" => {
                let q = bits(&p["Q"])?;
                if q.len() != param(c, "WIDTH")? || bits(&p["D"])?.len() != q.len() {
                    return Err(format!("register width {id}"));
                }
                if kind == "$dlatch"
                    && bits(&p["EN"])?.len() == 1
                    && p["EN"][0] == if flag(c, "EN_POLARITY")? { "1" } else { "0" }
                {
                    // Always transparent: wait for D like an ordinary buffer.
                    // Do not invent a Q input for this case.
                    let deps = bits(&p["D"])?.iter().filter_map(Value::as_u64).collect();
                    logic.push((c, deps));
                    continue;
                }
                if kind == "$dlatch"
                    && q.iter()
                        .all(|bit| bit.as_u64().is_some_and(|id| !names.contains_key(&id)))
                {
                    let enable = bits(&p["EN"])?;
                    if enable.len() == 1
                        && enable[0] == if flag(c, "EN_POLARITY")? { "0" } else { "1" }
                    {
                        // An unmatched never-enabled latch is an arbitrary constant.
                        // Compare its consumers for every choice, never tie it low.
                        let free = f.inputs(q.len());
                        for (x, b) in q.iter().zip(&free) {
                            history.insert(format!("held_{}", wire(x)?), b.one);
                        }
                        net.bind(&p["Q"], &free)?;
                        continue;
                    }
                }
                let mut keys = vec![];
                let mut values = vec![];
                for x in q {
                    let j = wire(x)?;
                    let k = names
                        .get(&j)
                        .ok_or_else(|| format!("unmatched register {j} at {id}"))?;
                    if !used.insert(k) {
                        return Err(format!("non-injective register {k}"));
                    }
                    keys.push(k);
                    values.push(Bit::bool(inputs[&format!("q_{k}")]));
                }
                if matches!(kind, "$dlatch" | "$adlatch") {
                    // D and EN are combinational. Insert the transparent
                    // value before evaluating downstream output cones.
                    let deps = ["D", "EN", "ARST"]
                        .iter()
                        .filter_map(|k| p.get(*k))
                        .filter_map(|x| x.as_array())
                        .flatten()
                        .filter_map(Value::as_u64)
                        .collect();
                    logic.push((c, deps));
                    latches.push((c, keys));
                    continue;
                }
                net.bind(&p["Q"], &values)?;
                regs.push((c, keys));
            }
            _ => {
                if p.get("Q").is_some() {
                    return Err(format!("unsupported sequential cell {kind}"));
                }
                let mut dep = vec![];
                for (port, word) in map(p)? {
                    if port == "Y" {
                        continue;
                    }
                    if !matches!(port.as_str(), "A" | "B" | "S") {
                        return Err(format!("unsupported port {kind}.{port}"));
                    }
                    dep.extend(bits(word)?.iter().filter_map(|x| x.as_u64()));
                }
                logic.push((c, dep));
            }
        }
    }
    // memory_map may leave unused out-of-range branches of a hidden
    // read decoder undriven. Only an unproduced private leaf can be X.
    let driven: HashSet<_> = map(&m["cells"])?
        .values()
        .flat_map(|c| {
            ["Y", "Q"]
                .iter()
                .filter_map(move |k| c["connections"].get(*k))
        })
        .filter_map(|v| v.as_array())
        .flatten()
        .filter_map(Value::as_u64)
        .collect();
    for (name, info) in map(&m["netnames"])? {
        if name.starts_with("$memory") && name.contains("$rdmux") && info["hide_name"] == 1 {
            for id in bits(&info["bits"])?.iter().filter_map(Value::as_u64) {
                if !driven.contains(&id) {
                    net.nets.entry(id).or_insert(X);
                }
            }
        }
    }
    while !logic.is_empty() {
        let n = logic.len();
        let mut waiting = Vec::new();
        for (c, dep) in logic {
            if dep.iter().all(|id| net.nets.contains_key(id)) {
                if matches!(c["type"].as_str(), Some("$dlatch" | "$adlatch")) {
                    let p = &c["connections"];
                    if c["type"] == "$dlatch"
                        && level(scalar(&net.read(&p["EN"])?)?, flag(c, "EN_POLARITY")?) == ONE
                        && p["EN"][0].is_string()
                    {
                        let data = net.read(&p["D"])?;
                        net.bind(&p["Q"], &data)?;
                        continue;
                    }
                    let old = bits(&p["Q"])?
                        .iter()
                        .map(|q| {
                            let k = names.get(&wire(q)?).ok_or("latch mapping")?;
                            Ok(Bit::bool(inputs[&format!("q_{k}")]))
                        })
                        .collect::<Res<Word>>()?;
                    let en = level(scalar(&net.read(&p["EN"])?)?, flag(c, "EN_POLARITY")?);
                    let mut word = f.mux(en, &net.read(&p["D"])?, &old);
                    if c["type"] == "$adlatch" {
                        let reset = c["parameters"]["ARST_VALUE"]
                            .as_str()
                            .ok_or("reset value")?
                            .chars()
                            .rev()
                            .map(constant)
                            .collect::<Res<Word>>()?;
                        if reset.len() != word.len() {
                            return Err("latch reset width".into());
                        }
                        word = f.mux(
                            level(scalar(&net.read(&p["ARST"])?)?, flag(c, "ARST_POLARITY")?),
                            &reset,
                            &word,
                        );
                    }
                    net.bind(&p["Q"], &word)?;
                } else {
                    let p = &c["connections"];
                    let key = bits(&p["Y"])?.first().and_then(Value::as_u64);
                    if let Some((name, ext, oe)) = key.and_then(|k| pad_mux.get(&k)) {
                        if c["type"] != "$mux"
                            || ports[*name]["bits"] != p["Y"]
                            || param(c, "WIDTH")? != ext.len()
                        {
                            return Err("ambiguous bus driver".into());
                        }
                        let az = bits(&p["A"])?.iter().all(|x| x == "z");
                        let bz = bits(&p["B"])?.iter().all(|x| x == "z");
                        if az == bz
                            || bits(&p["A"])?.len() != ext.len()
                            || bits(&p["B"])?.len() != ext.len()
                        {
                            return Err("invalid bus data/enable".into());
                        }
                        let sel = level(scalar(&net.read(&p["S"])?)?, az);
                        let data = net.read(if az { &p["B"] } else { &p["A"] })?;
                        net.bind(&p["Y"], &f.mux(sel, &data, ext))?;
                        pad_enable.insert(*name, (sel, oe));
                    } else if c["type"] == "$mux"
                        && ["A", "B"]
                            .iter()
                            .any(|k| p[*k].as_array().is_some_and(|a| a.iter().all(|x| x == "z")))
                        && ports
                            .values()
                            .any(|port| port["direction"] == "output" && port["bits"] == p["Y"])
                    {
                        let width = param(c, "WIDTH")?;
                        if bits(&p["A"])?.len() != width || bits(&p["B"])?.len() != width {
                            return Err("invalid tri-state width".into());
                        }
                        let az = bits(&p["A"])?.iter().all(|x| x == "z");
                        let en = level(scalar(&net.read(&p["S"])?)?, az);
                        let driven = net.read(if az { &p["B"] } else { &p["A"] })?;
                        net.bind(&p["Y"], &f.mux(en, &driven, &vec![X; width]))?;
                    } else {
                        net.lower(f, c)?;
                    }
                }
            } else {
                waiting.push((c, dep));
            }
        }
        if n == waiting.len() {
            return Err(format!("unresolved dependencies or loop at {} cells", n));
        }
        logic = waiting;
    }
    if !net.matched.is_empty() {
        println!(
            "c checked dividend matches={} operands={} attempts={}",
            net.matched.keys().filter(|(_, d)| d.is_some()).count(),
            net.matched.keys().filter(|(_, d)| d.is_none()).count(),
            net.attempts
        );
    }
    drop(decode_timer);
    let pairing = crate::profile::group("reference_pair");
    let mut undef = BTreeMap::new();
    let mut obligations = Vec::new();
    for (name, p) in ports {
        if p["direction"] == "inout" {
            let &(sel, oe) = pad_enable.get(name).ok_or("missing output enable")?;
            obligations.push((format!("oe:{name}"), vec![sel], oe.clone()));
        }
        if p["direction"] == "output" || p["direction"] == "inout" {
            let value = net.read(&p["bits"])?;
            let candidate = vector(outputs, &format!("o_{name}"), value.len())?;
            obligations.push((format!("output:{name}"), value, candidate));
        }
    }
    let mut output_projection =
        reset.is_some() && latches.is_empty() && history.is_empty() && pads.is_empty();
    let mut post_reset = Vec::new();
    let mut endpoints = Vec::new();
    if output_projection {
        for (_, a, b) in &obligations {
            endpoints.extend(a.iter().copied().zip(b.iter().copied()));
        }
    }
    for (c, keys) in latches {
        let y = net.read(&c["connections"]["Q"])?;
        let mut value = vec![];
        for k in &keys {
            let q = inputs[&format!("q_{k}")];
            let mut stored = q;
            for (owner, v) in writes.get(*k).into_iter().flatten() {
                if *v == q {
                    continue;
                }
                if !outputs.contains_key(&format!("{owner}_global:0:true_0")) || stored != q {
                    return Err(format!("latch event mismatch {k}"));
                }
                stored = *v;
            }
            value.push(Bit::bool(stored));
        }
        obligations.push((format!("latch:{}", keys[0]), y, value));
    }
    // A SET or CLR transition can come from load data, even when
    // the RTL enable itself has no edge. Model both instants explicitly.
    let before = if regs.iter().any(|(c, _)| c["type"] == "$dffsr")
        || events.values().any(|ev| ev.len() > 2)
    {
        let mut pairs = HashMap::new();
        for (name, &pin) in inputs {
            let earlier = f.inputs(1)[0].one;
            history.insert(format!("prev_{name}"), earlier);
            pairs.insert(pin, earlier);
        }
        f.resolve(&pairs)?
    } else {
        vec![]
    };
    let rising = |control: Bit| -> Res<Lit> {
        if !control.known() {
            return Err("undefined set/clear trigger".into());
        }
        let now = control.one;
        let old = *before
            .get(now.unsigned_abs() as usize)
            .ok_or("event history missing")?
            * now.signum();
        Ok(f.and(-old, now))
    };
    let mut clocks = HashSet::new();
    for (c, keys) in regs {
        let p = &c["connections"];
        let clk = level(scalar(&net.read(&p["CLK"])?)?, flag(c, "CLK_POLARITY")?);
        let mut value = net.read(&p["D"])?;
        let mut required = vec![clk];
        if c["type"] == "$adff" {
            let rst = level(scalar(&net.read(&p["ARST"])?)?, flag(c, "ARST_POLARITY")?);
            let reset = c["parameters"]["ARST_VALUE"]
                .as_str()
                .ok_or("reset constant")?
                .chars()
                .rev()
                .map(constant)
                .collect::<Res<Word>>()?;
            if reset.len() != value.len() {
                return Err("reset width".into());
            }
            required.push(rst);
            value = f.mux(rst, &reset, &value);
        }
        if c["type"] == "$aldff" {
            let rst = level(scalar(&net.read(&p["ALOAD"])?)?, flag(c, "ALOAD_POLARITY")?);
            let load = net.read(&p["AD"])?;
            if load.len() != value.len() {
                return Err("asynchronous load width".into());
            }
            required.push(rst);
            value = f.mux(rst, &load, &value);
        }
        let sr = if c["type"] == "$dffsr" {
            let set = net.read(&p["SET"])?;
            let clear = net.read(&p["CLR"])?;
            if set.len() != keys.len() || clear.len() != keys.len() {
                return Err("set/clear width".into());
            }
            Some((
                set,
                clear,
                flag(c, "SET_POLARITY")?,
                flag(c, "CLR_POLARITY")?,
            ))
        } else {
            None
        };
        let mut actual = Vec::new();
        for (index, k) in keys.iter().enumerate() {
            let q = inputs[&format!("q_{k}")];
            let mut update = None;
            for (process, v) in writes.get(*k).into_iter().flatten() {
                if *v == q {
                    continue;
                }
                if update.replace(*v).is_some() {
                    return Err(format!("multiple event writers {k}"));
                }
                let clock = events
                    .get(process)
                    .ok_or_else(|| format!("missing edge {k}"))?;
                if !before.is_empty() {
                    let mut event = F;
                    for &(_, pin) in clock {
                        event = f.or(event, rising(pin)?);
                    }
                    update =
                        Some(f.mux(Bit::bool(event), &[Bit::bool(*v)], &[Bit::bool(q)])[0].one);
                    bound.insert(process);
                    continue;
                }
                // A process can contain registers with and without reset.
                // The extra edge is inert only if it provably holds this bit.
                if clock.len() == 2 && required.len() == 1 {
                    let stay = f.mux(clock[1].1, &[Bit::bool(*v)], &[Bit::bool(q)]);
                    groups.compare(f, format!("inactive-edge:{k}"), &[Bit::bool(q)], &stay)?;
                } else if clock.len() != required.len() {
                    return Err(format!(
                        "event count {k} {} vs {}",
                        clock.len(),
                        required.len()
                    ));
                }
                for (i, expected) in required.iter().enumerate() {
                    if clocks.insert((clock[i].1, *expected)) {
                        groups.compare(f, format!("clock:{k}:{i}"), &[*expected], &[clock[i].1])?;
                    }
                }
                bound.insert(process);
            }
            let next = update.unwrap_or(q);
            if let Some((set, clear, sp, cp)) = &sr {
                let set = level(set[index], *sp);
                let clr = level(clear[index], *cp);
                let edge = f.any([rising(clk)?, rising(set)?, rising(clr)?]);
                let loaded = f.mux(clr, &[ZERO], &f.mux(set, &[ONE], &[value[index]]));
                value[index] = f.mux(Bit::bool(edge), &loaded, &[Bit::bool(q)])[0];
                actual.push(Bit::bool(next));
                continue;
            }
            if !before.is_empty() {
                let mut event = F;
                for &pin in &required {
                    event = f.or(event, rising(pin)?);
                }
                value[index] = f.mux(Bit::bool(event), &[value[index]], &[Bit::bool(q)])[0];
                actual.push(Bit::bool(next));
                continue;
            }
            if let Some(&step) = outputs.get(&format!("d_{k}")) {
                if next != step {
                    groups.compare(
                        f,
                        format!("step:{k}"),
                        &[Bit::bool(step)],
                        &[Bit::bool(next)],
                    )?;
                }
            }
            // A clock sampled inside its own process is at the active
            // level on its edge. An async control can trigger it separately.
            if value[index] != Bit::bool(next)
                && clk.known()
                && clk.one.abs() > 1
                && inputs.values().any(|v| *v == clk.one.abs())
                && f.support(&vec![Bit::bool(next)]).contains(&clk.one.abs())
                && required.iter().all(|b| b.known())
            {
                let fire = Bit::bool(f.any(required.iter().map(|x| x.one)));
                value[index] = f.mux(fire, &[value[index]], &[Bit::bool(q)])[0];
                actual.push(f.mux(fire, &[Bit::bool(next)], &[Bit::bool(q)])[0]);
            } else {
                actual.push(Bit::bool(next));
            }
        }
        if output_projection {
            output_projection = c["type"] == "$adff"
                && before.is_empty()
                && required.len() == 2
                && keys.iter().all(|k| {
                    let Some(w) = writes.get(*k) else {
                        return false;
                    };
                    if w.len() != 1 {
                        return false;
                    }
                    let Some(clk) = events.get(&w[0].0) else {
                        return false;
                    };
                    clk.len() == 2
                        && clk[0].1 == required[0]
                        && clk[1].1 == required[1]
                        && Some(&w[0].1) == outputs.get(&format!("d_{k}"))
                });
            if output_projection {
                for ((k, &a), &b) in keys.iter().zip(&value).zip(&actual) {
                    post_reset.push((inputs[&format!("q_{k}")], a, b));
                }
            }
        }
        obligations.push((format!("next:{}", keys[0]), value, actual));
    }
    let validity: Vec<_> = valid_names.keys().copied().collect();
    drop(pairing);
    let validity_time = crate::profile::group("reference_valid");
    let deadline = Instant::now() + Duration::from_secs(50);
    let prefix = if let Some((ref name, active)) = reset {
        let port = ports.get(name).ok_or("unknown reset port")?;
        if port["direction"] != "input" || bits(&port["bits"])?.len() != 1 {
            return Err("reset must name a scalar input".into());
        }
        let x = inputs[&format!("i_{name}_0")];
        Some(if active { x } else { -x })
    } else {
        None
    };
    let guard = if zero || prefix.is_some() {
        let closed = reachable(f, inputs, outputs, &events, &writes, prefix, deadline)?;
        // This additional disjunct checks the actual reset transition
        // from any aligned old state, not just from the projected set.
        f.or(prefix.unwrap_or(F), closed)
    } else {
        crate::logic::T
    };
    let guard = if zero {
        let stop = deadline.min(Instant::now() + Duration::from_secs(8));
        if let Some(extra) = ordered_tree(f, inputs, outputs, guard, stop)? {
            f.and(guard, extra)
        } else {
            guard
        }
    } else {
        guard
    };
    // Validity uses the same induction guard and no additional assumptions.
    // If validity fails, an arbitrary zero payload cannot be a proof.
    println!(
        "c validity count={} graph={}",
        validity.len(),
        f.operations().len()
    );
    if !validity.is_empty() {
        let bad = f.and(guard, -f.all(validity.iter().copied()));
        if bad != F {
            let mut verify = Groups {
                guard: Some(guard),
                ..Default::default()
            };
            verify.add(
                "valid",
                0,
                &validity.iter().map(|&x| -x).collect::<Vec<_>>(),
            );
            match verify.split(f, inputs, outputs, deadline)? {
                Answer::Unsat => (),
                Answer::Open => {
                    println!("s UNKNOWN");
                    return Ok(false);
                }
                Answer::Sat(model) => {
                    let pin = valid_names
                        .iter()
                        .find_map(|(l, n)| (!crate::sat::holds(&model, *l)).then_some(n))
                        .ok_or("validity replay")?;
                    println!("c RTL undefined conditions={} pin={pin}", validity.len());
                    println!("s RTL_UNDEFINED");
                    for (name, &x) in inputs.iter().chain(&history) {
                        if crate::sat::holds(&model, x) {
                            println!("v {name} 1");
                        }
                    }
                    return Ok(false);
                }
            }
        }
    }
    drop(validity_time);
    let guard = if zero {
        let _phase = crate::profile::group("histogram");
        let time = deadline.min(Instant::now() + Duration::from_secs(25));
        if let Some(extra) = crate::histogram::bound(f, inputs, outputs, guard, time)? {
            f.and(guard, extra)
        } else {
            guard
        }
    } else {
        guard
    };
    let compare = crate::profile::group("reference_compare");
    groups.guard = Some(guard);
    for (name, a, b) in obligations {
        if a.len() != b.len() {
            return Err(format!("width {name}"));
        }
        let mut gold = a;
        for (bit, (x, &y)) in gold.iter_mut().zip(&b).enumerate() {
            if !x.known() {
                let unassigned = -f.defined(*x);
                if unassigned != F {
                    undef
                        .entry(unassigned)
                        .or_insert_with(|| format!("{name}+{bit}"));
                }
                *x = Bit::bool(f.or(x.one, f.and(unassigned, y.one)));
            }
        }
        groups.compare(f, name, &gold, &b)?;
    }
    // Check large sets of reference masks with the same exhaustive
    // partitioning as data words. A single wide OR may hide a separate
    // memory-field contradiction behind hundreds of unrelated update bits.
    if undef.len() > 64 || (!undef.is_empty() && groups.pending.len() >= 8) {
        let mut validity = Groups {
            guard: Some(guard),
            ..Default::default()
        };
        validity.add("reference", 0, &undef.keys().copied().collect::<Vec<_>>());
        let _timer = crate::profile::group("reference_defined");
        match validity.reference(f, inputs, outputs, &[], deadline)? {
            Answer::Unsat => undef.clear(),
            Answer::Open => {
                println!("s UNKNOWN");
                return Ok(false);
            }
            Answer::Sat(model) => {
                let name = undef
                    .iter()
                    .find_map(|(l, n)| crate::sat::holds(&model, *l).then_some(n))
                    .ok_or("reference validity replay")?;
                println!("c reference undefined pin={name}");
                println!("s REFERENCE_UNDEFINED");
                for (pin, &x) in inputs.iter().chain(&history) {
                    if crate::sat::holds(&model, x) {
                        println!("v {pin} 1");
                    }
                }
                return Ok(false);
            }
        }
    }
    drop(compare);
    let _solve = crate::profile::group("reference_solve");
    let result = groups.reference(f, inputs, outputs, &net.split_word, deadline)?;
    println!("c relation inputs={port_in} outputs={port_out} state={} private={} processes={} bits={} groups={} sat={} exhaustive={} algebra={} products={} sums={} skipped={} undefined={} decoders={}",used.len(),inputs.len()-port_in-used.len(),bound.len(),groups.total,groups.groups,groups.sat,groups.exhaustive,groups.algebra,net.products,net.sums,net.skipped,undef.len(),net.decoders);
    match result {
        Answer::Sat(model) => {
            if let Some(pin) = prefix {
                if output_projection
                    && endpoints.len() == port_out
                    && post_reset.len() == used.len()
                    && port_in + used.len() == inputs.len()
                    && events
                        .values()
                        .all(|e| e.len() == 2 && e[1].1 == Bit::bool(pin))
                {
                    if let Some((kept, high)) =
                        constant_outputs(f, pin, &post_reset, &endpoints, &validity, deadline)?
                    {
                        println!("c post_reset_constant outputs={port_out} high={high} fixed_state={kept}");
                    }
                }
            }
            println!("s STEP_DIFFERENCE");
            for (name, &x) in inputs.iter().chain(&history) {
                if crate::sat::holds(&model, x) {
                    println!("v {name} 1");
                }
            }
            Ok(false)
        }
        Answer::Open => {
            println!("s UNKNOWN");
            Ok(false)
        }
        Answer::Unsat => {
            if !undef.is_empty() {
                let unknown = f.and(guard, f.any(undef.keys().copied()));
                if unknown != F {
                    match crate::decompose::query(f, &[unknown], deadline)? {
                        Answer::Unsat => (),
                        Answer::Sat(model) => {
                            let name = undef
                                .iter()
                                .find_map(|(l, n)| crate::sat::holds(&model, *l).then_some(n))
                                .ok_or("reference validity replay")?;
                            println!("c reference undefined pin={name}");
                            println!("s DEFINED_ONLY");
                            for (pin, &x) in inputs.iter().chain(&history) {
                                if crate::sat::holds(&model, x) {
                                    println!("v {pin} 1");
                                }
                            }
                            return Ok(false);
                        }
                        Answer::Open => {
                            println!("s UNKNOWN");
                            return Ok(false);
                        }
                    }
                }
            }
            if feedback.is_some() {
                println!("s UNKNOWN");
                return Ok(false);
            }
            println!(
                "s {}",
                if used.is_empty() {
                    "COMBINATIONAL"
                } else if reset.is_some() {
                    "RESET_INDUCTIVE"
                } else if zero {
                    "ZERO_INDUCTIVE"
                } else {
                    "ALIGNED_INDUCTIVE"
                }
            );
            Ok(true)
        }
    }
}
