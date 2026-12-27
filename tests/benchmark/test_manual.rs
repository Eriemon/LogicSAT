//! Manual front end to the existing executables. Never infer proof from a historical label.
mod inputs;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::Mutex;
use std::time::{Instant, SystemTime, UNIX_EPOCH};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

const HELP: &str = "logicsat-run case D0640 [--init aligned|zero|recorded] [--repeat N] [--profile]
logicsat-run pico [-j N] [--repeat N] [--profile] [--engine rust|eqy]
logicsat-run bench labeled|comb|sources [-j N] [--prefix ID]
logicsat-run bench all [-j N]
logicsat-run refs [-j N] [--prefix D...] [--init recorded|aligned|zero]
-j, --jobs: workers (default 1). --repeat: serial runs (default 1).
case uses the original netlist and aligned states by default. refs uses recorded inputs.
Set EQY_BIN to the external eqy executable for --engine eqy.
Outputs: results/manual/<unique-run>/. A nonzero exit never certifies equivalence.";

struct Options {
    mode: String,
    target: String,
    init: String,
    jobs: usize,
    repeat: usize,
    profile: bool,
    external: bool,
    prefix: String,
}
fn parse(mut args: impl Iterator<Item = String>) -> Result<Options> {
    let mode = args.next().ok_or(HELP)?;
    let target = match mode.as_str() {
        "case" | "bench" => args.next().ok_or(HELP)?,
        "pico" | "refs" => String::new(),
        _ => return Err(HELP.into()),
    };
    if mode == "bench" && !matches!(target.as_str(), "labeled" | "comb" | "sources" | "all") {
        return Err(HELP.into());
    }
    let mut o = Options {
        init: if mode == "refs" {
            "recorded"
        } else {
            "aligned"
        }
        .into(),
        mode,
        target,
        jobs: 1,
        repeat: 1,
        profile: false,
        external: false,
        prefix: String::new(),
    };
    let mut seen = BTreeSet::new();
    while let Some(arg) = args.next() {
        let k = if arg == "-j" { "--jobs" } else { arg.as_str() };
        if !seen.insert(k.to_owned()) {
            return Err(format!("duplicate option {k}").into());
        }
        let mut val = || args.next().ok_or_else(|| format!("missing value for {k}"));
        match (o.mode.as_str(), k) {
            ("bench" | "pico" | "refs", "--jobs") => o.jobs = val()?.parse()?,
            ("pico" | "case", "--repeat") => o.repeat = val()?.parse()?,
            ("case" | "refs", "--init") => o.init = val()?,
            ("pico" | "case", "--profile") => o.profile = true,
            ("pico", "--engine") => {
                o.external = match val()?.as_str() {
                    "eqy" => true,
                    "rust" => false,
                    _ => return Err("expected rust or eqy".into()),
                }
            }
            ("refs" | "bench", "--prefix") if o.target != "all" => {
                o.prefix = val()?;
                if o.prefix.is_empty() || o.prefix.starts_with('-') {
                    return Err("invalid ID prefix".into());
                }
            }
            _ => {
                return Err(format!("unsupported option {arg} for {} {}", o.mode, o.target).into())
            }
        }
    }
    if !matches!(o.init.as_str(), "aligned" | "zero" | "recorded")
        || !(1..=64).contains(&o.jobs)
        || o.repeat == 0
        || (o.external && o.profile)
    {
        return Err(HELP.into());
    }
    Ok(o)
}

// Only the selected input fields are used. Status, models and timings are computed afresh.
fn select(root: &Path, o: &Options) -> Result<Vec<Value>> {
    let mut set = Vec::new();
    let mut ids = BTreeSet::new();
    for l in BufReader::new(File::open(
        root.join("results/priority_checks/proofs.jsonl"),
    )?)
    .lines()
    {
        let r: Value = serde_json::from_str(&l?)?;
        let tag = r["tag"].as_str().ok_or("missing case ID")?;
        if tag.len() != 5
            || !tag.starts_with('D')
            || !tag[1..].bytes().all(|b| b.is_ascii_digit())
            || !ids.insert(tag.to_string())
        {
            return Err("invalid or duplicate case ID".into());
        }
        if (o.mode == "case" && tag == o.target) || (o.mode == "refs" && tag.starts_with(&o.prefix))
        {
            set.push(r);
        }
    }
    if set.is_empty() {
        return Err("no matching independent reference (example: D0640)".into());
    }
    Ok(set)
}

fn reference(root: &Path, cmd: &mut Command, row: &Value, policy: &str) -> Result<String> {
    let mode = if policy == "recorded" {
        row["mode"].as_str().ok_or("missing mode")?
    } else {
        policy
    };
    let form = if policy == "recorded" {
        row["form"].as_str().ok_or("missing reference form")?
    } else {
        "cells"
    };
    if !matches!(form, "cells" | "folded" | "reduced") {
        return Err("unknown reference form".into());
    }
    let top = row["top"].as_str().ok_or("missing top")?;
    cmd.arg("equiv-json").arg(top);
    match mode {
        "aligned" => {}
        "zero" => {
            cmd.arg("-set-init-zero");
        }
        "reset" => {
            cmd.arg("-reset")
                .arg(row["reset"][0].as_str().ok_or("missing reset pin")?)
                .arg(row["reset"][1].as_str().ok_or("missing reset polarity")?);
        }
        _ => return Err("unknown initial-state policy".into()),
    }
    let data = inputs::directory(root)?;
    let base = data.join("files").canonicalize()?;
    for src in
        std::iter::once(&row["source"]).chain(row["support"].as_array().ok_or("invalid support")?)
    {
        let f = data
            .join(src.as_str().ok_or("invalid source")?)
            .canonicalize()?;
        if f.parent() != Some(base.as_path()) || !f.is_file() {
            return Err("invalid dataset path".into());
        }
        cmd.arg(f);
    }
    let tag = row["tag"].as_str().unwrap();
    let net = root.join(format!("results/independent/{form}/{tag}.json"));
    if !net.is_file() {
        return Err(format!("missing {}", net.display()).into());
    }
    cmd.arg("--").arg(net);
    Ok(format!("{mode}/{form}"))
}

fn run() -> Result<u8> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.is_empty() || matches!(args[0].as_str(), "--help" | "-h") {
        println!("{HELP}");
        return Ok(0);
    }
    let o = parse(args.clone().into_iter())?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let binary = match o.mode.as_str() {
        "pico" if o.external => PathBuf::from(
            std::env::var_os("EQY_BIN").ok_or("set EQY_BIN to the external eqy executable")?,
        ),
        "bench" => std::env::current_exe()?.with_file_name("logicsat-benchmark"),
        _ => root.join("rust/target/release/logicsat"),
    }
    .canonicalize()?;
    let rows = if matches!(o.mode.as_str(), "case" | "refs") {
        inputs::directory(&root)?;
        select(&root, &o)?
    } else {
        vec![]
    };
    let names: Vec<String> = match o.mode.as_str() {
        "refs" => rows
            .iter()
            .map(|r| r["tag"].as_str().unwrap().to_string())
            .collect(),
        "bench" if o.target == "all" => vec!["labeled".into(), "sources".into()],
        "bench" => vec![o.target.clone()],
        _ => (1..=o.repeat)
            .map(|i| {
                format!(
                    "{}-{i}",
                    if o.mode == "case" {
                        o.target.as_str()
                    } else {
                        "pico"
                    }
                )
            })
            .collect(),
    };
    let parent = root.join("results/manual");
    fs::create_dir_all(&parent)?;
    let out = parent.join(format!(
        "{}-{}-{}",
        o.mode,
        SystemTime::now().duration_since(UNIX_EPOCH)?.as_millis(),
        std::process::id()
    ));
    fs::create_dir(&out)?;
    eprintln!("> INFO: [run] {}", out.display());
    fs::write(
        out.join("command.json"),
        serde_json::to_vec_pretty(
            &json!({"args":args,"binary":binary,"jobs":o.jobs,"count":names.len()}),
        )?,
    )?;
    let log = Mutex::new(File::create(out.join("runs.jsonl"))?);
    let invoke = |i: usize| -> Result<(u8, f64)> {
        let name = &names[i];
        let mut cmd = Command::new(&binary);
        if !o.external {
            cmd.env_remove("LOGICSAT_PROFILE");
        }
        if o.profile {
            cmd.env("LOGICSAT_PROFILE", "1");
        }
        let mut policy = String::new();
        match o.mode.as_str() {
            "case" | "refs" => {
                policy = reference(
                    &root,
                    &mut cmd,
                    &rows[if o.mode == "case" { 0 } else { i }],
                    &o.init,
                )?;
                if o.mode == "case" {
                    eprintln!("> INFO: [input] {name} {policy} {cmd:?}");
                }
            }
            "pico" => {
                let job = out.join(name);
                fs::create_dir(&job)?;
                let src = root.join("results/standards/eqy/examples/picorv32");
                for file in [
                    "picorv32_vivado.eqy",
                    "picorv32_vivado.v",
                    "picorv32_modified.v",
                    "init.v",
                ] {
                    fs::copy(src.join(file), job.join(file))?;
                }
                cmd.current_dir(job);
                if !o.external {
                    cmd.arg("eqy");
                }
                cmd.arg("-j")
                    .arg(o.jobs.to_string())
                    .args(["-d", "run", "picorv32_vivado.eqy"]);
            }
            _ => {
                cmd.arg("--jobs").arg(o.jobs.to_string());
                if name != "labeled" {
                    cmd.arg(format!("--{name}"));
                }
                if !o.prefix.is_empty() {
                    cmd.arg(&o.prefix);
                }
            }
        }
        let start = Instant::now();
        let result = cmd.output()?;
        let secs = start.elapsed().as_secs_f64();
        let stdout = String::from_utf8_lossy(&result.stdout);
        let stderr = String::from_utf8_lossy(&result.stderr);
        let ext = if o.mode == "bench" { "jsonl" } else { "log" };
        fs::write(out.join(format!("{name}.{ext}")), &result.stdout)?;
        fs::write(out.join(format!("{name}.stderr")), &result.stderr)?;
        let code = result.status.code().unwrap_or(2) as u8;
        let status = stdout
            .lines()
            .chain(stderr.lines())
            .rev()
            .find(|l| {
                l.starts_with("s ") || l.contains("DONE (") || l.starts_with("> INFO: [benchmark]")
            })
            .unwrap_or("");
        if o.mode == "case" || o.mode == "pico" {
            print!("{stdout}");
        }
        if o.mode != "refs" || code != 0 {
            eprint!("{stderr}");
        }
        // A successful child must also certify the requested proof scope.
        // An early exit with a weaker initial-state contract is not a pass.
        let confirmed = match o.mode.as_str() {
            "pico" => {
                fs::read_to_string(out.join(name).join("run/status"))
                    .is_ok_and(|v| v.trim() == "PASS")
                    && if o.external {
                        status.contains("DONE (PASS")
                    } else {
                        status.starts_with("s INDUCTIVE ")
                    }
            }
            "case" | "refs" => match status {
                "s COMBINATIONAL" => true,
                "s ALIGNED_INDUCTIVE" => policy.starts_with("aligned/"),
                "s ZERO_INDUCTIVE" => policy.starts_with("zero/"),
                "s RESET_INDUCTIVE" => policy.starts_with("reset/"),
                _ => false,
            },
            _ => status.starts_with("> INFO: [benchmark]") && !stdout.is_empty(),
        };
        let rc = if code == 0 && !confirmed {
            eprintln!("> ERR: [run] {name} missing or inconsistent proof status");
            2
        } else {
            code
        };
        let argv: Vec<_> = cmd.get_args().map(|s| s.to_string_lossy()).collect();
        writeln!(
            log.lock().unwrap(),
            "{}",
            json!({"name": name, "policy": policy, "argv": argv, "seconds": secs, "status": status, "child_exit": code, "exit": rc})
        )?;
        eprintln!("> INFO: [result] {name} {policy} rc={rc} {secs:.6}s {status}");
        Ok((rc, secs))
    };
    // Parallelism belongs to the checker or manifest driver except for independent references.
    let count = if o.mode == "refs" {
        o.jobs.min(names.len())
    } else {
        1
    };
    let cursor = std::sync::atomic::AtomicUsize::new(0);
    let runs = std::thread::scope(|scope| {
        let mut tasks = vec![];
        for _ in 0..count {
            tasks.push(scope.spawn(|| {
                let mut done = vec![];
                loop {
                    let i = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if i >= names.len() {
                        break;
                    }
                    done.push(invoke(i));
                }
                done
            }));
        }
        tasks
            .into_iter()
            .flat_map(|t| t.join().unwrap())
            .collect::<Vec<_>>()
    });
    let mut times = vec![];
    let mut exit = 0;
    for r in runs {
        let (rc, secs) = r?;
        exit = exit.max(rc);
        if rc == 0 {
            times.push(secs);
        }
    }
    eprintln!(
        "> INFO: [summary] total={} exit_zero={} nonzero={}",
        names.len(),
        times.len(),
        names.len() - times.len()
    );
    if exit == 0 && o.repeat > 1 {
        times.sort_by(f64::total_cmp);
        let n = times.len();
        eprintln!(
            "> INFO: [time] median={:.6}s",
            (times[(n - 1) / 2] + times[n / 2]) / 2.0
        );
    }
    Ok(exit)
}

fn main() -> ExitCode {
    match run() {
        Ok(rc) => ExitCode::from(rc),
        Err(e) => {
            eprintln!("> ERR: [run] {e}");
            ExitCode::from(2)
        }
    }
}
