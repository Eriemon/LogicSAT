//! Resource sharing on flat, unsigned combinational processes. Only rewrite
//! operations whose activation conditions have been proved mutually exclusive.
use super::*;
use crate::sat::Verdict;

struct Use {
    guard: Expr,
    left: Expr,
    right: Expr,
    width: usize,
}

fn condition(outer: &Expr, test: &Expr, positive: bool) -> Expr {
    let enable = if positive {
        test.clone()
    } else {
        Expr::Unary("!".into(), Box::new(test.clone()))
    };
    Expr::Binary("&&".into(), Box::new(outer.clone()), Box::new(enable))
}

struct Pass<'a, 'd> {
    ctx: Eval<'a, 'd>,
    op: &'static str,
    net: String,
    uses: Vec<Use>,
}

impl Pass<'_, '_> {
    fn width(&self, e: &Expr) -> Res<usize> {
        self.ctx.size(e, &self.ctx.design.template)
    }

    fn expression(&mut self, e: &mut Expr, guard: &Expr, context: usize) -> Res<()> {
        let width = context.max(self.width(e)?);
        match e {
            Expr::Binary(op, x, y) if op == self.op => {
                self.uses.push(Use {
                    guard: guard.clone(),
                    left: (**x).clone(),
                    right: (**y).clone(),
                    width,
                });
                *e = Expr::Id(self.net.clone());
            }
            Expr::Binary(op, x, y) => {
                let data = if matches!(
                    op.as_str(),
                    "==" | "!=" | "<" | ">" | "<=" | ">=" | "===" | "!=="
                ) {
                    self.width(x)?.max(self.width(y)?)
                } else if matches!(op.as_str(), "&&" | "||") {
                    0
                } else {
                    width
                };
                self.expression(x, guard, data)?;
                self.expression(
                    y,
                    guard,
                    if matches!(op.as_str(), "<<" | ">>" | "<<<" | ">>>") {
                        0
                    } else {
                        data
                    },
                )?;
            }
            Expr::Choice(test, yes, no) => {
                self.expression(test, guard, 0)?;
                self.expression(yes, &condition(guard, test, true), width)?;
                self.expression(no, &condition(guard, test, false), width)?;
            }
            Expr::Unary(op, x) => self.expression(
                x,
                guard,
                if matches!(op.as_str(), "+" | "-" | "~") {
                    width
                } else {
                    0
                },
            )?,
            Expr::Id(_) => {}
            _ => return Err("share requires simple unsigned arithmetic operands".into()),
        }
        Ok(())
    }

    fn statement(&mut self, stmt: &mut Action, guard: &Expr) -> Res<()> {
        match stmt {
            Action::List(xs) => {
                for x in xs {
                    self.statement(x, guard)?;
                }
            }
            Action::Active(edges, body, _) if edges.is_empty() => self.statement(body, guard)?,
            Action::Assign(lhs, rhs, false) => self.expression(rhs, guard, self.width(lhs)?)?,
            Action::Branch(test, yes, no) => {
                self.expression(test, guard, 0)?;
                self.statement(yes, &condition(guard, test, true))?;
                self.statement(no, &condition(guard, test, false))?;
            }
            _ => return Err("share requires flat combinational assignments".into()),
        }
        Ok(())
    }
}

// Guards and operands may not depend on a process-local temporary or on
// the result being created. That would change the schedule or create a loop.
fn stable(e: &Expr, d: &Design) -> bool {
    match e {
        Expr::Id(n) => {
            d.inputs.contains_key(n)
                || n.starts_with(|c: char| c.is_ascii_digit() || c == '\'')
                || d.template.vars.contains_key(n)
                || n.starts_with("$shared_") && d.names().contains(n)
        }
        Expr::Unary(_, v) => stable(v, d),
        Expr::Binary(_, x, y) => stable(x, d) && stable(y, d),
        Expr::Choice(c, x, y) => stable(c, d) && stable(x, d) && stable(y, d),
        _ => false,
    }
}

pub fn reduce(lib: &mut Library, name: &str, f: &Logic) -> Res<BTreeMap<String, usize>> {
    if f.undef {
        return Err("resource sharing requires two-state inputs".into());
    }
    let mut counts = BTreeMap::new();
    for (op, kind) in [("*", "$mul"), ("/", "$div")] {
        let design = Design::build(lib, name, f, 0)?;
        if design.edge.is_some() || !design.module.start.is_empty() {
            return Err("share requires combinational logic".into());
        }
        let mut module = design.module.clone();
        let mut pass = Pass {
            ctx: Eval {
                design: &design,
                circuit: f,
                level: 0,
            },
            op,
            net: format!("$shared_{}", &kind[1..]),
            uses: vec![],
        };
        if design.names().contains(&pass.net) {
            return Err("shared wire name collision".into());
        }
        let always = Expr::Id("1'b1".into());
        for d in &mut module.names {
            if let Some(init) = &mut d.init {
                pass.expression(
                    init,
                    &always,
                    *design
                        .template
                        .widths
                        .get(&d.name)
                        .ok_or("array declaration in share")?,
                )?;
            }
        }
        for action in &mut module.body {
            pass.statement(action, &always)?;
        }
        let count = pass.uses.len();
        counts.insert(kind.to_string(), count);
        if !(2..=64).contains(&count) {
            continue;
        }
        let width = pass.uses[0].width;
        if pass.uses.iter().any(|u| {
            u.width != width
                || ![&u.left, &u.right, &u.guard]
                    .into_iter()
                    .all(|e| stable(e, &design))
        }) {
            continue;
        }
        let state =
            design.combinational(f, &crate::equiv::fresh(f, &design.inputs), &Signals::new())?;
        let mut enabled = F;
        let mut overlap = F;
        for u in &pass.uses {
            let bit = f.truth(&pass.ctx.eval(&u.guard, &state, 0)?);
            if !bit.known() {
                return Err("unknown resource activation".into());
            }
            overlap = f.or(overlap, f.and(enabled, bit.one));
            enabled = f.or(enabled, bit.one);
        }
        let until = std::time::Instant::now() + std::time::Duration::from_secs(2);
        if !matches!(
            crate::equiv::test(f, &[overlap], Some(until))?,
            Verdict::Refuted(_)
        ) {
            continue;
        }
        let mut it = pass.uses.into_iter().rev();
        let default = it.next().unwrap();
        let (mut a, mut b) = (default.left, default.right);
        for u in it {
            a = Expr::Choice(Box::new(u.guard.clone()), Box::new(u.left), Box::new(a));
            b = Expr::Choice(Box::new(u.guard), Box::new(u.right), Box::new(b));
        }
        let mut wire = crate::cells::port("wire", pass.net, width);
        wire.init = Some(Expr::Binary(op.into(), Box::new(a), Box::new(b)));
        module.names.push(wire);
        lib.insert(name.into(), module);
        counts.insert(kind.to_owned(), 1);
    }
    Ok(counts)
}
