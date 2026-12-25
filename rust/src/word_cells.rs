//! Specialize named Yosys internal cells into ordinary, locally parsed logic.
//! Only constant widths, truth tables and fixed operator strings are emitted.
use crate::elab::{literal, static_value, Library};
use crate::logic::{integer, Bit, Logic, ONE, ZERO};
use crate::rtl::{cell_definition, Expr, Module, Res};
use std::collections::BTreeMap;

fn model(inputs: &[(&str, usize)], outputs: &[(&str, usize)], body: &str) -> Res<Module> {
    let mut ports = vec![];
    for (dir, list) in [("input", inputs), ("output", outputs)] {
        for &(name, w) in list {
            if w == 0 || w > 8192 {
                return Err(format!("cell port width outside 1..8192 for {name}"));
            }
            ports.push(format!("{dir} [{}:0] {name}", w - 1));
        }
    }
    cell_definition(&format!(
        "module gate({}); {body} endmodule",
        ports.join(",")
    ))
}

fn field(word: &[Bit], offset: usize, width: usize) -> Res<usize> {
    let data = word
        .get(offset..offset + width)
        .ok_or("truncated cell parameter")?;
    let unsigned = integer(data).ok_or("undefined cell parameter")?;
    unsigned
        .try_into()
        .map_err(|_| "cell parameter too large".into())
}

fn term(name: &str, lo: usize, width: usize, signed: bool) -> Res<String> {
    if width == 0 || lo + width > 8192 {
        return Err("bad accumulator slice".into());
    }
    let part = format!("{name}[{}:{lo}]", lo + width - 1);
    Ok(if signed {
        format!("$signed({part})")
    } else {
        part
    })
}

// Unpack descriptor fields from the low end. Materializing each product
// at Y width avoids changing its sign when adding unlike terms.
fn accumulate(kind: &str, params: &BTreeMap<&str, Vec<Bit>>, width: usize) -> Res<Module> {
    let get = |id: &str| {
        params
            .get(id)
            .map(|v| v.as_slice())
            .ok_or_else(|| format!("missing {id}"))
    };
    let size = |id: &str| -> Res<usize> {
        let x = get(id)?;
        field(x, 0, x.len())
    };
    let mut inputs = vec![];
    let mut terms = vec![];
    if kind == "$macc" {
        let (a, b) = (size("A_WIDTH")?, size("B_WIDTH")?);
        let config = get("CONFIG")?;
        let bits = field(config, 0, 4)?;
        if bits == 0 || a > 8192 || b > 8192 {
            return Err("invalid accumulator widths".into());
        }
        let (mut pos, mut i) = (4, 0);
        while i < a {
            let signed = field(config, pos, 1)? == 1;
            let sub = field(config, pos + 1, 1)? == 1;
            let x = field(config, pos + 2, bits)?;
            let y = field(config, pos + 2 + bits, bits)?;
            pos += 2 + 2 * bits;
            let mut e = term("A", i, x, signed)?;
            if y > 0 {
                e.push('*');
                e.push_str(&term("A", i + x, y, signed)?);
            }
            terms.push((sub, e));
            i += x + y;
        }
        if pos != size("CONFIG_WIDTH")? || i != a {
            return Err("inconsistent accumulator descriptor".into());
        }
        for j in 0..b {
            terms.push((false, format!("B[{j}]")));
        }
        if a > 0 {
            inputs.push(("A", a));
        }
        if b > 0 {
            inputs.push(("B", b));
        }
    } else {
        let (n, k) = (size("NPRODUCTS")?, size("NADDENDS")?);
        if n > 512 || k > 512 {
            return Err("too many MAC terms".into());
        }
        let (mut a, mut b, mut c) = (0, 0, 0);
        for j in 0..n {
            let x = field(get("A_WIDTHS")?, j * 16, 16)?;
            let y = field(get("B_WIDTHS")?, j * 16, 16)?;
            let signed = field(get("A_SIGNED")?, j, 1)?;
            if signed != field(get("B_SIGNED")?, j, 1)? {
                return Err("mixed signedness product".into());
            }
            let product = format!(
                "{}*{}",
                term("A", a, x, signed != 0)?,
                term("B", b, y, signed != 0)?
            );
            terms.push((field(get("PRODUCT_NEGATED")?, j, 1)? == 1, product));
            a += x;
            b += y;
        }
        for j in 0..k {
            let z = field(get("C_WIDTHS")?, j * 16, 16)?;
            terms.push((
                field(get("ADDEND_NEGATED")?, j, 1)? == 1,
                term("C", c, z, field(get("C_SIGNED")?, j, 1)? == 1)?,
            ));
            c += z;
        }
        for item in [("A", a), ("B", b), ("C", c)] {
            if item.1 > 0 {
                inputs.push(item);
            }
        }
    }
    if terms.len() > 1024 {
        return Err("too many accumulator terms".into());
    }
    let mut body = String::new();
    let mut total = "1'b0".to_string();
    for (i, (negative, data)) in terms.iter().enumerate() {
        let op = if *negative { "-" } else { "+" };
        body.push_str(&format!(
            "wire [{}:0] term{i}={data}; wire [{}:0] acc{i}={total}{op}term{i};",
            width - 1,
            width - 1
        ));
        total = format!("acc{i}");
    }
    model(
        &inputs,
        &[("Y", width)],
        &format!("{body} assign Y={total};"),
    )
}

pub fn specialize(
    kind: &str,
    args: &[(String, Expr)],
    parent: &Module,
    lib: &Library,
    f: &Logic,
) -> Res<Module> {
    let kind = kind.trim_start_matches('\\');
    let mut params = BTreeMap::new();
    for (key, value) in args {
        let k = key.trim_start_matches('\\');
        if k.starts_with('#') {
            return Err("internal cells require named parameters".into());
        }
        let bits = match value {
            Expr::Id(n) if n.starts_with(|c: char| c.is_ascii_digit() || c == '\'') => {
                literal(n, 0, &Logic::new(true))?
            }
            _ => crate::logic::number(static_value(lib, parent, f, value)? as u128, 64),
        };
        if params.insert(k, bits).is_some() {
            return Err(format!("duplicate parameter {k}"));
        }
    }
    let integer = |key: &str, default: usize| -> Res<usize> {
        let Some(w) = params.get(key) else {
            return Ok(default);
        };
        field(w, 0, w.len())
    };
    let width = |key: &str, default: usize| -> Res<usize> {
        let w = integer(key, default)?;
        if w == 0 || w > 8192 {
            return Err(format!("invalid {key}"));
        }
        Ok(w)
    };
    let w = width("WIDTH", 1)?;
    let y = width("Y_WIDTH", w)?;
    if matches!(kind, "$macc" | "$macc_v2") {
        return accumulate(kind, &params, y);
    }
    let (a, b) = (width("A_WIDTH", w)?, width("B_WIDTH", w)?);
    let (sa, sb) = (integer("A_SIGNED", 0)?, integer("B_SIGNED", 0)?);
    if sa > 1 || sb > 1 {
        return Err("bad sign parameter".into());
    }
    let signed = sa == 1 && sb == 1;
    let out = |pins: &[(&str, usize)], size, expr: &str| {
        model(pins, &[("Y", size)], &format!("assign Y={expr};"))
    };
    let bin = [("A", a), ("B", b)];
    let inputs = [("A", a)];
    let left = if signed { "$signed(A)" } else { "A" };
    let right = if signed { "$signed(B)" } else { "B" };
    let unary = if sa == 1 { "$signed(A)" } else { "A" };
    let op = match kind {
        "$and" => "&",
        "$or" => "|",
        "$xor" => "^",
        "$xnor" => "~^",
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
        "$logic_and" => "&&",
        "$logic_or" => "||",
        _ => "",
    };
    if !op.is_empty() {
        return out(&bin, y, &format!("{left}{op}{right}"));
    }
    let op = match kind {
        "$not" => "~",
        "$pos" => "+",
        "$neg" => "-",
        "$logic_not" => "!",
        "$reduce_bool" | "$reduce_or" => "|",
        "$reduce_and" => "&",
        "$reduce_xor" => "^",
        "$reduce_xnor" => "~^",
        _ => "",
    };
    if !op.is_empty() {
        return out(&inputs, y, &format!("{op}{unary}"));
    }
    if kind.starts_with("$_") {
        if !params.is_empty() {
            return Err("unexpected scalar parameters".into());
        }
        let (pins, expr) = match kind {
            "$_AND_" => ("AB", "A&B"),
            "$_NAND_" => ("AB", "~(A&B)"),
            "$_OR_" => ("AB", "A|B"),
            "$_NOR_" => ("AB", "~(A|B)"),
            "$_XOR_" => ("AB", "A^B"),
            "$_XNOR_" => ("AB", "A~^B"),
            "$_ANDNOT_" => ("AB", "A&~B"),
            "$_ORNOT_" => ("AB", "A|~B"),
            "$_BUF_" => ("A", "A"),
            "$_NOT_" => ("A", "~A"),
            "$_MUX_" => ("ABS", "S?B:A"),
            "$_NMUX_" => ("ABS", "~(S?B:A)"),
            "$_AOI3_" => ("ABC", "~((A&B)|C)"),
            "$_OAI3_" => ("ABC", "~((A|B)&C)"),
            "$_AOI4_" => ("ABCD", "~((A&B)|(C&D))"),
            "$_OAI4_" => ("ABCD", "~((A|B)&(C|D))"),
            _ => return Err(format!("unsupported internal cell {kind}")),
        };
        let fields: Vec<_> = (0..pins.len()).map(|i| (&pins[i..=i], 1)).collect();
        return out(&fields, 1, expr);
    }
    match kind {
        "$buf" | "$barrier" => out(&inputs, y, unary),
        "$equiv" => out(&bin, y, "A"),
        "$mux" => out(&[("A", w), ("B", w), ("S", 1)], w, "S?B:A"),
        "$bwmux" | "$bweqx" => {
            let mut pins = vec![("A", w), ("B", w)];
            if kind == "$bwmux" {
                pins.push(("S", w));
            }
            let parts: Vec<_> = (0..w)
                .rev()
                .map(|i| {
                    if kind == "$bwmux" {
                        format!("(S[{i}]?B[{i}]:A[{i}])")
                    } else {
                        format!("(A[{i}]===B[{i}])")
                    }
                })
                .collect();
            out(&pins, w, &format!("{{{}}}", parts.join(",")))
        }
        "$slice" => {
            let l = integer("OFFSET", 0)?;
            if y > a || l > a - y {
                return Err("slice outside input".into());
            }
            out(&inputs, y, &format!("A[{}:{l}]", l + y - 1))
        }
        "$concat" => out(&bin, a + b, "{B,A}"),
        "$shl" | "$sshl" | "$shr" | "$sshr" => {
            let shift = match kind {
                "$shr" => ">>",
                "$sshr" => ">>>",
                _ => "<<",
            };
            out(&bin, y, &format!("{unary}{shift}B"))
        }
        "$shift" | "$shiftx" => {
            if kind == "$shiftx" && f.undef {
                let index = if sb == 1 { "$signed(B)" } else { "B" };
                let parts: Vec<_> = (0..y).rev().map(|i| format!("A[{index}+{i}]")).collect();
                out(&bin, y, &format!("{{{}}}", parts.join(",")))
            } else if sb == 1 {
                out(
                    &bin,
                    y,
                    &format!("B[{}]?({unary}<<(-B)):({unary}>>B)", b - 1),
                )
            } else {
                out(&bin, y, &format!("{unary}>>B"))
            }
        }
        "$divfloor" | "$modfloor" => {
            let div = kind == "$divfloor";
            if !signed {
                return out(&bin, y, if div { "A/B" } else { "A%B" });
            }
            let n = a.max(b).max(y) - 1;
            let expr = if div {
                "quotient-adjust"
            } else {
                "adjust?remainder+den:remainder"
            };
            model(
                &bin,
                &[("Y", y)],
                &format!(
                    "wire [{n}:0] den=$signed(B);
              wire [{n}:0] quotient=$signed(A)/$signed(B);
              wire [{n}:0] remainder=$signed(A)%$signed(B);
              wire adjust=(A[{}]^B[{}]) && (|remainder) && (|den);
              assign Y={expr};",
                    a - 1,
                    b - 1
                ),
            )
        }
        "$fa" => model(
            &[("A", w), ("B", w), ("C", w)],
            &[("X", w), ("Y", w)],
            "assign X=(A&B)|(C&(A^B)); assign Y=A^B^C;",
        ),
        "$lcu" | "$alu" => {
            let alu = kind == "$alu";
            let n = if alu { y } else { w };
            let (mut body, pins, outputs) = if alu {
                (format!("wire [{}:0] u={left}, extended_b={right}, v=extended_b^{{{n}{{BI}}}}; wire [{}:0] P=u^v,G=u&v; assign X=P; assign Y=P^carry;",n-1,n-1),vec![("A",a),("B",b),("CI",1),("BI",1)],vec![("X",n),("Y",n),("CO",n)])
            } else {
                (
                    String::new(),
                    vec![("P", w), ("G", w), ("CI", 1)],
                    vec![("CO", w)],
                )
            };
            body.push_str(&format!("wire [{n}:0] carry; assign carry[0]=CI;"));
            for i in 0..n {
                body.push_str(&format!(
                    "assign carry[{}]=G[{i}]|(P[{i}]&carry[{i}]);",
                    i + 1
                ));
            }
            body.push_str(&format!("assign CO=carry[{n}:1];"));
            model(&pins, &outputs, &body)
        }
        "$lut" => {
            if w > 13 {
                return Err("LUT input width exceeds table budget".into());
            }
            let data = params.get("LUT").ok_or("missing LUT")?;
            let n = 1usize << w;
            let bits: String = (0..n)
                .rev()
                .map(|i| match data.get(i) {
                    Some(&ONE) => '1',
                    Some(&ZERO) | None => '0',
                    _ => 'x',
                })
                .collect();
            model(
                &[("A", w)],
                &[("Y", 1)],
                &format!(
                    "wire [{}:0] table_bits={n}'b{bits}; assign Y=table_bits[A];",
                    n - 1
                ),
            )
        }
        "$sop" => {
            let dep = width("DEPTH", 1)?;
            if dep * w > 4096 {
                return Err("SOP table budget".into());
            }
            let table = params.get("TABLE").ok_or("missing SOP table")?;
            let mut terms = vec![];
            for i in 0..dep {
                let mut literals = vec![];
                for j in 0..w {
                    match field(table, 2 * (i * w + j), 2)? {
                        1 => literals.push(format!("~A[{j}]")),
                        2 => literals.push(format!("A[{j}]")),
                        _ => {}
                    }
                }
                if literals.is_empty() {
                    literals.push("1'b1".into());
                }
                terms.push(format!("({})", literals.join("&")));
            }
            out(&[("A", w)], 1, &terms.join("|"))
        }
        "$bmux" | "$demux" | "$pmux" => {
            let s = width("S_WIDTH", 1)?;
            let lanes = if kind == "$pmux" {
                s
            } else if s <= 13 {
                1usize << s
            } else {
                return Err("decoder width limit".into());
            };
            if lanes * w > 8192 {
                return Err("multiplexer width limit".into());
            }
            match kind {
                "$bmux" => out(&[("A", lanes * w), ("S", s)], w, &format!("A >> (S*{w})")),
                "$demux" => out(&[("A", w), ("S", s)], lanes * w, &format!("A << (S*{w})")),
                _ => {
                    let mut body = format!("wire [{}:0] stage0=A;", w - 1);
                    for i in 0..s {
                        body.push_str(&format!(
                            "wire [{}:0] stage{}=S[{i}]?B[{}:{}]:stage{i};",
                            w - 1,
                            i + 1,
                            (i + 1) * w - 1,
                            i * w
                        ));
                    }
                    if f.undef {
                        body.push_str(&format!("assign Y=(|(S&(S-1)))?'x:stage{s};"));
                    } else {
                        body.push_str(&format!("assign Y=stage{s};"));
                    }
                    model(&[("A", w), ("B", lanes * w), ("S", s)], &[("Y", w)], &body)
                }
            }
        }
        "$initstate" => out(&[], 1, "$initstate"),
        "$ff" | "$anyinit" => {
            let formal = if kind == "$anyinit" {
                "$anyinit_attr"
            } else {
                ""
            };
            model(&[("D",w)],&[("Q",w)],&format!("{formal} reg [{}:0] storage; always @(posedge $global_clock) storage<=D; assign Q=storage;",w-1))
        }
        "$assert" | "$assume" => model(
            &[("A", 1), ("EN", 1)],
            &[],
            &format!("always @* {}((EN!==1'b1)||A);", &kind[1..]),
        ),
        "$anyconst" | "$anyseq" => model(
            &[],
            &[("Y", w)],
            &format!(
                "{kind}_attr reg [{}:0] arbitrary; assign Y=arbitrary;",
                w - 1
            ),
        ),
        _ => Err(format!("unsupported internal cell {kind}")),
    }
}
