//! Read unpowered SkyWater functional models as data. No script in a
//! configuration is ever executed, including the PDK generation step.
use crate::elab::Library;
use crate::rtl::{self, Action, Expr, Module, Res};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

fn functional(path: &PathBuf) -> Res<Vec<String>> {
    let source =
        std::fs::read_to_string(path).map_err(|e| format!("PDK {}: {e}", path.display()))?;
    let mut defines = BTreeMap::from([
        ("FUNCTIONAL".into(), "1".into()),
        ("UNIT_DELAY".into(), String::new()),
    ]);
    rtl::unit(
        &source.replace("`UNIT_DELAY", ""),
        &BTreeMap::new(),
        &mut defines,
        0,
    )
}

// Accept only the verified positive-edge, asynchronous clear UDP. Other
// state tables must not silently inherit this model.
fn flipflop(name: &str, tokens: &[String]) -> Res<Module> {
    let start = tokens
        .windows(2)
        .position(|w| w[0] == "primitive" && w[1] == name)
        .ok_or("missing DFF primitive")?;
    let block = &tokens[start..];
    let end = block
        .iter()
        .position(|x| x == "endprimitive")
        .ok_or("unterminated DFF primitive")?;
    let text = block[..end].join("");
    let (header, table) = text.split_once("table").ok_or("missing DFF table")?;
    if !name.ends_with("__udp_dff$PR") || !header.contains("(Q,D,CLK,RESET);")
        || table!="*b0:?:-;?(?0)0:?:-;?b(?0):?:-;??1:?:0;0r?:?:0;1r0:?:1;0(x1)?:0:0;1(x1)0:1:1;0x?:0:0;1x0:1:1;?b(?x):0:0;endtable"{
        return Err(format!("unsupported state table {name}"));
    }
    rtl::cell_definition(
        "module ff(output reg Q,input D,CLK,RESET);
        always @(posedge CLK or posedge RESET) if(RESET) Q<=0;else Q<=D;
        endmodule",
    )
}

pub fn load(lib: &mut Library, top: &str, paths: &[PathBuf; 2]) -> Res<()> {
    let primitives = functional(&paths[0])?;
    let models = functional(&paths[1])?;
    let mut names = BTreeMap::new();
    let mut rest = &models[..];
    while let Some(i) = rest.iter().position(|x| x == "module") {
        let end = i + rest[i..]
            .iter()
            .position(|x| x == "endmodule")
            .ok_or("unterminated PDK module")?;
        let k = rest.get(i + 1).ok_or("missing cell name")?;
        if names.insert(k.clone(), &rest[i..=end]).is_some() {
            return Err(format!("duplicate cell {k}"));
        }
        rest = &rest[end + 1..];
    }
    let design = lib.get_mut(top).ok_or("missing PDK top")?;
    let before = design.body.len();
    design.body.retain(|op| {
        if let Action::Instance(kind, _, params, pins) = op {
            let model = kind
                .strip_prefix("sky130_fd_sc_hd__")
                .or_else(|| kind.strip_prefix("sky130_ef_sc_hd__"));
            if model.is_some_and(|v| {
                v.starts_with("fill_") || v.starts_with("decap_") || v.starts_with("tapvpwrvgnd_")
            }) && params.is_empty()
                && pins.is_empty()
            {
                return false;
            }
        }
        true
    });
    let physical = before - design.body.len();
    let mut todo = vec![top.to_owned()];
    let mut seen = BTreeSet::new();
    while let Some(id) = todo.pop() {
        if !seen.insert(id.clone()) {
            continue;
        }
        if !lib.contains_key(&id) {
            let model = if id.contains("__udp_") {
                flipflop(&id, &primitives)?
            } else {
                let tokens = names
                    .get(&id)
                    .ok_or_else(|| format!("undefined PDK model {id}"))?;
                let mut source = String::new();
                let mut supply = None;
                for s in *tokens {
                    match s.as_str() {
                        "supply1" | "supply0" => {
                            supply = Some(s == "supply1");
                            source.push_str("wire ");
                            continue;
                        }
                        ";" => {
                            if let Some(high) = supply.take() {
                                source.push_str(if high { "= 1'b1 " } else { "= 1'b0 " });
                            }
                        }
                        _ => {}
                    }
                    source.push_str(s);
                    source.push(' ');
                }
                rtl::cell_definition(&source).map_err(|e| format!("PDK cell {id}: {e}"))?
            };
            lib.insert(id.clone(), model);
        }
        for action in &lib[&id].body {
            if let Action::Instance(cell, ..) = action {
                todo.push(cell.clone());
            }
        }
    }
    println!(
        "c functional library models={} unconnected_physical={physical}",
        seen.len() - 1
    );
    Ok(())
}

// Resolve single-driver scalar buffer and inverter trees after flattening.
// Do not turn a logic-derived clock into a primary input.
pub fn events(top: &mut Module) -> Res<()> {
    let mut aliases = BTreeMap::new();
    let mut insert = |key: &str, e: &Expr| -> Res<()> {
        let (source, inv) = match e {
            Expr::Id(s) => (s, false),
            Expr::Unary(op, x) if op == "~" || op == "!" => {
                if let Expr::Id(s) = &**x {
                    (s, true)
                } else {
                    return Ok(());
                }
            }
            _ => return Ok(()),
        };
        if aliases
            .insert(key.to_owned(), (source.clone(), inv))
            .is_some()
        {
            return Err(format!("multiple scalar drivers for {key}"));
        }
        Ok(())
    };
    for d in &top.names {
        if d.packed.is_none() && d.rows.is_none() && d.kind == "wire" {
            if let Some(e) = &d.init {
                insert(&d.name, e)?;
            }
        }
    }
    for act in &top.body {
        if let Action::Assign(Expr::Id(key), e, false) = act {
            insert(key, e)?;
        }
    }
    for process in &mut top.synchronous {
        for (name, rise) in &mut process.events {
            let mut path = BTreeSet::new();
            while let Some((id, inv)) = aliases.get(name) {
                if !path.insert(name.clone()) {
                    return Err("cyclic event source".into());
                }
                *name = id.clone();
                *rise ^= *inv;
            }
        }
    }
    Ok(())
}
