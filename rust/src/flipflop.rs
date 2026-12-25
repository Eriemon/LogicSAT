//! Synchronous RTLIL flip-flops. Compare guarded word writes with a bit-level
//! implementation using explicit data, hold and reset multiplexers.
use crate::elab::{static_value, Library};
use crate::hierarchy::bindings;
use crate::logic::Logic;
use crate::rtl::{Action, Expr, Process, Res};

fn active(pin: &Expr, high: bool) -> Expr {
    if high {
        pin.clone()
    } else {
        Expr::Unary("!".into(), Box::new(pin.clone()))
    }
}

fn choose(pin: Expr, yes: Expr, no: Expr) -> Expr {
    Expr::Choice(Box::new(pin), Box::new(yes), Box::new(no))
}

pub fn lower(lib: &mut Library, f: &Logic, fine: bool) -> Res<usize> {
    let mut converted = 0;
    for m in lib.values_mut() {
        let empty = Library::new();
        for item in std::mem::take(&mut m.body) {
            let Action::Instance(kind, _, params, ports) = &item else {
                m.body.push(item);
                continue;
            };
            let kind = kind.trim_start_matches('\\');
            if kind == "$ff" {
                let p = bindings(params.clone(), &["WIDTH".into()])?;
                let ports = bindings(ports.clone(), &["D".into(), "Q".into()])?;
                let width = static_value(
                    &empty,
                    m,
                    f,
                    p.get("WIDTH").ok_or("missing global FF width")?,
                )?;
                let data = ports.get("D").ok_or("missing global FF data")?.clone();
                let q = ports.get("Q").ok_or("missing global FF output")?.clone();
                let Expr::Id(name) = &q else {
                    return Err("expected complete global FF output".into());
                };
                let target = m
                    .names
                    .iter()
                    .find(|v| v.name == *name)
                    .ok_or("global FF output not declared")?;
                if width != crate::elab::static_width(&empty, m, f, target)?
                    || target.rows.is_some()
                    || target.kind == "input"
                {
                    return Err("invalid global FF output shape".into());
                }
                m.synchronous.push(Process {
                    events: vec![("$global_clock".into(), true)],
                    code: Action::Assign(q, data, true),
                });
                converted += width;
                continue;
            }
            if !matches!(
                kind,
                "$dff" | "$dffe" | "$sdff" | "$sdffe" | "$sdffce" | "$adff" | "$adffe"
            ) {
                m.body.push(item);
                continue;
            }
            let asynchronous = kind.starts_with("$a");
            if fine && asynchronous {
                return Err("simplemap does not lower asynchronous reset".into());
            }
            let reset_name = if asynchronous { "ARST" } else { "SRST" };
            let reset_polarity = format!("{reset_name}_POLARITY");
            let reset_value = format!("{reset_name}_VALUE");
            let has_reset = asynchronous || kind.starts_with("$s");
            let enabled = kind.ends_with('e');
            let mut keys = vec!["WIDTH".to_string(), "CLK_POLARITY".to_string()];
            let mut names = vec!["CLK".to_string(), "D".to_string(), "Q".to_string()];
            if enabled {
                keys.push("EN_POLARITY".into());
                names.push("EN".into());
            }
            if has_reset {
                keys.extend([reset_polarity.clone(), reset_value.clone()]);
                names.push(reset_name.into());
            }
            let p = bindings(params.clone(), &keys)?;
            let pins = bindings(ports.clone(), &names)?;
            if p.len() != keys.len() || pins.len() != names.len() {
                return Err(format!("missing {kind} parameter or port"));
            }
            let integer = |name: &str| static_value(&empty, m, f, &p[name]);
            let width = integer("WIDTH")?;
            if !(1..=64).contains(&width) {
                return Err("synchronous cell width outside 1..64".into());
            }
            let polarity = |name: &str| match integer(name)? {
                1 => Ok(true),
                0 => Ok(false),
                _ => Err(format!("bad polarity {name}")),
            };
            let Expr::Id(clock) = &pins["CLK"] else {
                return Err("expected scalar clock".into());
            };
            let rising = polarity("CLK_POLARITY")?;
            let enable = if enabled {
                Some(active(&pins["EN"], polarity("EN_POLARITY")?))
            } else {
                None
            };
            let reset = if has_reset {
                Some(active(&pins[reset_name], polarity(&reset_polarity)?))
            } else {
                None
            };
            let initial = if has_reset { integer(&reset_value)? } else { 0 };
            if initial.checked_shr(width as u32).unwrap_or(0) != 0 {
                return Err("reset value too wide".into());
            }
            let q = &pins["Q"];
            let d = &pins["D"];
            for (id, pin) in &pins {
                let expected = if matches!(id.as_str(), "D" | "Q") {
                    width
                } else {
                    1
                };
                let actual = match pin {
                    Expr::Id(n)
                        if id != "Q"
                            && id != "CLK"
                            && n.starts_with(|c: char| c.is_ascii_digit() || c == '\'') =>
                    {
                        crate::elab::literal(n, 0, f)?.len()
                    }
                    Expr::Id(n) => {
                        let desc = m
                            .names
                            .iter()
                            .find(|x| x.name == *n)
                            .ok_or_else(|| format!("missing signal {n}"))?;
                        if desc.rows.is_some() {
                            return Err("array DFF pin".into());
                        }
                        if let Some((high, low)) = &desc.packed {
                            if static_value(&empty, m, f, low)? != 0 {
                                return Err("DFF pin must start at bit zero".into());
                            }
                            static_value(&empty, m, f, high)?
                                .checked_add(1)
                                .ok_or("invalid DFF width")?
                        } else {
                            1
                        }
                    }
                    Expr::Slice(_, _, None) => 1,
                    Expr::Slice(_, start, Some((op, end))) if op == ":" => {
                        static_value(&empty, m, f, start)?
                            .abs_diff(static_value(&empty, m, f, end)?)
                            + 1
                    }
                    _ => return Err(format!("unsupported {kind} connection {id}")),
                };
                if actual != expected {
                    return Err(format!("{kind} width on {id}"));
                }
            }
            let mut edge = vec![(clock.clone(), rising)];
            if asynchronous {
                let Expr::Id(pin) = &pins[reset_name] else {
                    return Err("unsupported asynchronous control".into());
                };
                edge.push((pin.clone(), polarity(&reset_polarity)?));
            }
            if !fine {
                let write = Action::Assign(q.clone(), d.clone(), true);
                let guard = |op| {
                    if let Some(e) = &enable {
                        Action::Branch(e.clone(), Box::new(op), Box::new(Action::List(vec![])))
                    } else {
                        op
                    }
                };
                let reset_if = |op| {
                    if let Some(r) = &reset {
                        let set = Action::Assign(
                            q.clone(),
                            Expr::Id(format!("{width}'d{initial}")),
                            true,
                        );
                        Action::Branch(r.clone(), Box::new(set), Box::new(op))
                    } else {
                        op
                    }
                };
                let code = if kind == "$sdffce" {
                    guard(reset_if(write))
                } else {
                    reset_if(guard(write))
                };
                m.synchronous.push(Process { events: edge, code });
            } else {
                for i in 0..width {
                    let bit = |x: &Expr| {
                        if width == 1 {
                            x.clone()
                        } else {
                            Expr::Slice(
                                Box::new(x.clone()),
                                Box::new(Expr::Id(i.to_string())),
                                None,
                            )
                        }
                    };
                    let output = bit(q);
                    let mut value = bit(d);
                    if let Some(e) = &enable {
                        let selection = if kind == "$sdffce" {
                            choose(
                                reset.clone().unwrap(),
                                Expr::Id(format!("1'b{}", (initial >> i) & 1)),
                                value,
                            )
                        } else {
                            value
                        };
                        value = choose(e.clone(), selection, output.clone());
                    }
                    if let Some(r) = &reset {
                        if kind != "$sdffce" {
                            value = choose(
                                r.clone(),
                                Expr::Id(format!("1'b{}", (initial >> i) & 1)),
                                value,
                            );
                        }
                    }
                    m.synchronous.push(Process {
                        events: edge.clone(),
                        code: Action::Assign(output, value, true),
                    });
                }
            }
            converted += width;
        }
    }
    Ok(converted)
}
