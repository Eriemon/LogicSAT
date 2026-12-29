//! Independent dataset driver. The checker receives RTL/CNF, never reference labels.
mod inputs;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::error::Error;
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
    row.get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing {key}").into())
}

fn artifact(path: &str) -> Result<u64> {
    let name = path.strip_prefix("files/").ok_or("input outside files/")?;
    let (digest, kind) = name.split_once('.').ok_or("invalid asset")?;
    if digest.len() != 64
        || !digest.bytes().all(|b| b.is_ascii_hexdigit())
        || !matches!(kind, "v" | "sv" | "cnf" | "drup" | "lrat")
    {
        return Err(format!("invalid asset: {name}").into());
    }
    let meta = Path::new(path).symlink_metadata()?;
    if !meta.file_type().is_file() {
        return Err(format!("invalid asset: {name}").into());
    }
    Ok(meta.len())
}

// Private anonymous files avoid waking the producer for every pipe buffer.
// Each verification starts at offset zero after all writes have completed.
#[cfg(target_os = "linux")]
fn memory_file() -> Option<File> {
    use std::os::fd::FromRawFd;
    unsafe extern "C" {
        fn memfd_create(name: *const std::ffi::c_char, flags: u32) -> i32;
    }
    // SAFETY: the name is NUL terminated. MFD_CLOEXEC prevents leakage
    // across concurrent spawns. A successful call transfers a new fd.
    let fd = unsafe { memfd_create(c"logicsat-blif".as_ptr(), 1) };
    (fd >= 0).then(|| unsafe { File::from_raw_fd(fd) })
}

// Compare completed task time to child CPU time in the same POSIX
// clock units. Under contention favor fewer handoffs for the rest of
// this batch. No process state is carried to a subsequent invocation.
#[cfg(target_os = "linux")]
mod pressure {
    use std::ffi::c_long;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

    static WORK: AtomicU64 = AtomicU64::new(0);
    static BUSY: AtomicBool = AtomicBool::new(false);

    pub fn busy() -> bool {
        BUSY.load(Relaxed)
    }

    fn sample() -> Option<(u64, u64)> {
        unsafe extern "C" {
            fn times(buf: *mut c_long) -> c_long;
        }
        // SAFETY: Linux struct tms consists of four consecutive clock_t
        // fields (signed longs). The last two count reaped children.
        let mut cpu = [0; 4];
        let now = unsafe { times(cpu.as_mut_ptr()) };
        if now < 0 || cpu[2] < 0 || cpu[3] < 0 { return None; }
        Some((now as u64, cpu[2] as u64 + cpu[3] as u64))
    }

    pub fn start() -> Option<u64> {
        if busy() { return None; }
        Some(sample()?.0)
    }

    pub fn finish(start: Option<u64>) {
        let Some(begin) = start else { return };
        let Some((now, cpu)) = sample() else { return };
        let elapsed = now.saturating_sub(begin);
        let work = WORK.fetch_add(elapsed, Relaxed) + elapsed;
        // Ignore the first few clock ticks and require a substantial
        // waiting fraction. In-flight siblings can only inflate cpu.
        if work >= 32 && cpu * 3 < work * 2 {
            BUSY.store(true, Relaxed);
        }
    }
}

// Reuse only the worker's private descriptors. Truncation discards the
// previous child's output before every launch, including after an error.
#[cfg(target_os = "linux")]
fn capture(cmd: &mut Command, verify: bool) -> std::io::Result<std::process::Output> {
    if !pressure::busy() { return cmd.output(); }
    thread_local! {
        static STREAMS: std::cell::RefCell<Option<(File, File)>> =
            std::cell::RefCell::new(memory_file().zip(memory_file()));
    }
    STREAMS.with(|streams| {
        let mut streams = streams.borrow_mut();
        let Some((out, err)) = streams.as_mut() else { return cmd.output(); };
        err.set_len(0)?;
        err.rewind()?;
        cmd.stderr(err.try_clone()?);
        if verify {
            out.set_len(0)?;
            out.rewind()?;
            cmd.stdout(out.try_clone()?);
        }
        let status = cmd.status()?;
        let mut stderr = Vec::new();
        let mut stdout = Vec::new();
        err.rewind()?;
        err.read_to_end(&mut stderr)?;
        if verify {
            out.rewind()?;
            out.read_to_end(&mut stdout)?;
        }
        Ok(std::process::Output { status, stdout, stderr })
    })
}

#[cfg(not(target_os = "linux"))]
fn capture(cmd: &mut Command, _: bool) -> std::io::Result<std::process::Output> {
    cmd.output()
}

// Compare a materialized BLIF stream twice in fresh processes. In the
// second copy invert the driver of one actual observable output.
fn mapped(exe: &Path, args: &[&str], id: &str, expected: &str, start: Instant) -> Result<Value> {
    let mut exporter = Command::new(exe);
    exporter.args(args).env_clear().env("PATH", "/missing");
    #[cfg(target_os = "linux")]
    let mut file = memory_file();
    #[cfg(not(target_os = "linux"))]
    let mut file: Option<File> = None;
    let build = if let Some(file) = &mut file {
        exporter.stdin(Stdio::null()).stdout(file.try_clone()?);
        let mut output = capture(&mut exporter, false)?;
        if output.status.success() {
            file.rewind()?;
            file.read_to_end(&mut output.stdout)?;
        }
        output
    } else {
        exporter.output()?
    };
    if !build.status.success() {
        return Err(format!("{id}: {}", String::from_utf8_lossy(&build.stderr)).into());
    }
    let mut net = String::from_utf8(build.stdout)?;
    let top = net
        .lines()
        .next()
        .and_then(|s| s.strip_prefix(".model "))
        .ok_or("missing BLIF top")?
        .to_string();
    let mut check = |text: &str, change: Option<usize>| -> Result<std::process::Output> {
        let mut cmd = Command::new(exe);
        cmd.arg("equiv-blif")
            .args(&args[1..])
            .env_clear()
            .env("PATH", "/missing")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        // A verifier exits before the next change. Reuse only the bytes,
        // never a proof, process or verdict. Variable-length covers shift
        // the tail, so update the entire suffix in that case.
        if let Some(file) = &mut file {
            if let Some(pos) = change {
                file.seek(SeekFrom::Start(pos as u64))?;
                if file.metadata()?.len() == text.len() as u64 {
                    file.write_all(&text.as_bytes()[pos..pos + 1])?;
                } else {
                    file.write_all(&text.as_bytes()[pos..])?;
                    file.set_len(text.len() as u64)?;
                }
            }
            file.rewind()?;
            cmd.stdin(file.try_clone()?);
            return Ok(capture(&mut cmd, true)?);
        }
        // Avoid the repeated hand-offs of a small pipe for large networks.
        // Close both parent descriptors before waiting, even on a short write.
        #[cfg(unix)]
        if text.len() >= 128 * 1024 {
            use std::os::fd::OwnedFd;
            use std::os::unix::net::UnixStream;
            if let Ok((mut sender, receiver)) = UnixStream::pair() {
                let child = cmd.stdin(Stdio::from(OwnedFd::from(receiver))).spawn()?;
                drop(cmd);
                let sent = sender.write_all(text.as_bytes());
                drop(sender);
                let result = child.wait_with_output()?;
                sent?;
                return Ok(result);
            }
        }
        let mut child = cmd.stdin(Stdio::piped()).spawn()?;
        let sent = child.stdin.take().unwrap().write_all(text.as_bytes());
        let result = child.wait_with_output()?;
        sent?;
        Ok(result)
    };
    let reply = check(&net, None)?;
    let output = String::from_utf8(reply.stdout)?;
    let observed = if !reply.status.success() {
        "error"
    } else if output.contains(" luts=0 ") {
        "wiring"
    } else if output.contains("s COMB_EQUIVALENT") {
        "mapped_comb"
    } else if output.contains("s EVENT_EQUIVALENT") {
        "mapped_event"
    } else if output.contains("s STATE_EQUIVALENT") {
        "mapped_state"
    } else {
        "unknown"
    };
    let bytes = net.len();
    // Both exporters put internal LUTs before the output drivers. Skip
    // their covers in one search, starting after the .outputs declaration.
    // Still parse the candidate line and verify the actual output name.
    let mut offset = net
        .find("\n.names ")
        .and_then(|start| net[start..].find(" o_").map(|at| start + at))
        .and_then(|at| net[..at].rfind('\n'))
        .map_or(0, |pos| pos + 1);
    let mut target = None;
    for line in net[offset..].split_inclusive('\n') {
        offset += line.len();
        if line.starts_with(".names ") {
            let name = line.split_whitespace().last().ok_or("missing output")?;
            if name.starts_with("o_") {
                target = Some(name.to_string());
                break;
            }
        }
    }
    let port = target.ok_or("no output to perturb")?;
    let cube = &net[offset..];
    if cube.starts_with("1 1\n") {
        net.replace_range(offset..offset + 1, "0");
    } else if cube.starts_with("0 1\n") {
        net.replace_range(offset..offset + 1, "1");
    } else if cube.starts_with("1\n") {
        net.replace_range(offset..offset + 2, "");
    } else if cube.starts_with('.') {
        net.insert_str(offset, "1\n");
    } else {
        return Err("unexpected output cover".into());
    }
    let negative = check(&net, Some(offset))?;
    let rejected = negative.status.code() == Some(1)
        && String::from_utf8(negative.stdout)?
            .lines()
            .any(|l| l.strip_prefix("s DIFFERENT ") == Some(port.as_str()));
    let diagnostic = String::from_utf8_lossy(&reply.stderr);
    Ok(
        json!({"id":id,"task":"blif","top":top,"expected":expected,"observed":observed,
        "matches":observed==expected && rejected,"elapsed_us":start.elapsed().as_micros(),
        "diagnostic":diagnostic.trim(),"summary":output.lines().take(2).collect::<Vec<_>>(),
        "bytes":bytes,"inverted_port":port,"detected":rejected}),
    )
}

fn sample(exe: &Path, row: &Value) -> Result<Value> {
    let id = field(row, "id")?;
    let expected = field(row, "expect")?;
    let task = field(row, "task")?;
    let args: Vec<_> = row["argv"]
        .as_array()
        .ok_or("argv missing")?
        .iter()
        .map(|v| v.as_str().ok_or("non-string argument"))
        .collect::<std::result::Result<_, _>>()?;
    if args.first() != Some(&if task == "ip_boundary" { "read" } else { task })
        || !matches!(
            task,
            "read" | "ip_boundary" | "equiv" | "induct" | "prove" | "sat" | "blif"
        )
    {
        return Err("bad task".into());
    }
    for &a in &args {
        if let Some(header) = a.strip_prefix("-I=") {
            artifact(header.split_once('=').ok_or("invalid header")?.1)?;
        } else if a.contains('/') {
            artifact(a)?;
        } else if a.starts_with('-')
            && !matches!(
                a,
                "--" | "-set"
                    | "-set-at"
                    | "-set-init-zero"
                    | "-enable_undef"
                    | "-set-def-inputs"
                    | "-seq"
                    | "-reset"
                    | "-ip-boundary"
                    | "-expose-wire"
                    | "-Dverilator=1"
            )
        {
            return Err(format!("unapproved option in {id}").into());
        } else if a.contains(['\\', ':']) || a == ".." {
            return Err("invalid argument".into());
        }
    }
    let start = Instant::now();
    if task == "blif" {
        return mapped(exe, &args, id, expected, start);
    }
    let mut cmd = Command::new(exe);
    cmd.args(&args)
        .env_clear()
        .env("PATH", "/missing")
        .stdin(Stdio::null());
    if task != "sat" {
        cmd.args(["-timeout", "60"]);
    }
    let r = cmd.output()?;
    let out = String::from_utf8(r.stdout)?;
    let diag = String::from_utf8_lossy(&r.stderr);
    let mut observed = if !r.status.success() {
        "error"
    } else if out.starts_with("READ ") {
        "read"
    } else if out.starts_with("IP_BOUNDARY ") {
        "ip_boundary"
    } else if out.starts_with("s EVENT_INDUCTIVE") {
        "event_inductive"
    } else if out.starts_with("s INDUCTIVE") || out.lines().any(|s| s == "s EQUIVALENT") {
        "equivalent"
    } else if out.starts_with("s COUNTEREXAMPLE") {
        "counterexample"
    } else if out.starts_with("c PROVED boundary") {
        "boundary"
    } else if out.starts_with("c UNSATISFIABLE") {
        "unsat"
    } else {
        "unknown"
    };
    if matches!(observed, "boundary" | "unsat") {
        let verifier = if observed == "boundary" {
            "check"
        } else {
            "drup"
        };
        let mut check = Command::new(exe)
            .env_clear()
            .env("PATH", "/missing")
            .arg(verifier)
            .args(&args[1..])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        check.stdin.take().unwrap().write_all(out.as_bytes())?;
        let verified = check.wait_with_output()?;
        if !verified.status.success() || verified.stdout != b"VERIFIED RUP\n" {
            observed = "rejected_proof";
        }
    }
    Ok(
        json!({"id":id,"task":task,"expected":expected,"observed":observed,
        "matches":observed==expected,"elapsed_us":start.elapsed().as_micros(),
        "diagnostic":diag.trim(),"summary":out.lines().take(2).collect::<Vec<_>>()}),
    )
}

// Rank by work visible in the inputs. Never use outcomes, IDs or prior timings.
fn input_size(row: &Value) -> Result<u64> {
    let mut bytes = 0u64;
    for arg in row["argv"].as_array().ok_or("missing arguments")? {
        let token = arg.as_str().ok_or("non-string argument")?;
        let name = if let Some(header) = token.strip_prefix("-I=") {
            header.split_once('=').ok_or("invalid header")?.1
        } else {
            token
        };
        if name.starts_with("files/") {
            bytes = bytes.saturating_add(artifact(name)?);
        }
    }
    Ok(bytes)
}

// Recognize only plain packed-word declarations with literal unpacked
// bounds. This estimates work; the solver still parses the whole design.
fn array_bits(code: &str) -> Option<u64> {
    fn range(text: &str) -> Option<(u64, &str)> {
        let (bounds, rest) = text.trim_start().strip_prefix('[')?.split_once(']')?;
        let (lo, hi) = bounds.split_once(':')?;
        let len = lo.trim().parse::<u64>().ok()?.abs_diff(hi.trim().parse().ok()?);
        Some((len.saturating_add(1), rest))
    }
    let (kind, body) = code.trim_start().split_once(char::is_whitespace)?;
    if !matches!(kind, "reg" | "logic" | "wire") { return None; }
    let (width, rest) = range(body)?;
    let (name, _) = rest.split_once('[')?;
    if !name.trim().bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') { return None; }
    let (depth, _) = range(&rest[name.len()..])?;
    Some(width.saturating_mul(depth))
}

// A short loop or a product of indexed words can expand to many LUTs.
// Use bounded source hints only for scheduling, never for acceptance.
fn source_weight(path: &str, bytes: u64) -> u64 {
    let Ok(text) = std::fs::read_to_string(path) else { return bytes };
    let mut loops = 0u64;
    let mut product = false;
    let mut storage = 0u64;
    for line in text.lines() {
        let code = line.split_once("//").map_or(line, |(s, _)| s);
        if code.trim_start().strip_prefix("for").is_some_and(|s| s.trim_start().starts_with('(')) {
            loops += 1;
        }
        // An index may itself contain multiplications.
        product |= code.match_indices('*').any(|(i, _)| code[..i].trim_end().ends_with(']'));
        if let Some(bits) = array_bits(code) {
            storage = storage.saturating_add(bits);
        }
    }
    let factor = 1 + loops.min(8) + if product { 8 } else { 0 };
    bytes.saturating_mul(factor).saturating_add(storage.saturating_mul(16))
}

// No reference labels exist for these sources. Keep map consistency and
// inversion sensitivity independent of the labeled score.
fn source_record(exe: &Path, row: &Value) -> Value {
    let start = Instant::now();
    let id = row["id"].as_str().unwrap();
    let file = row["file"].as_str().unwrap();
    // The driver validates every entry before spawning any worker.
    // A source and its original supporting modules stay in the same
    // order for mapping, proof replay and the injected mutation.
    let mut args = vec!["blif", "-hierarchy-top", file];
    if let Some(support) = row["support"].as_array() {
        args.extend(support.iter().map(|p| p.as_str().unwrap()));
    }
    #[cfg(target_os = "linux")]
    let tick = pressure::start();
    let mut out = match mapped(exe, &args, id, "", start) {
        Ok(mut v) => {
            v.as_object_mut().unwrap().remove("matches");
            v["verified"] = json!(
                v["detected"] == true
                    && matches!(
                        v["observed"].as_str(),
                        Some("mapped_comb" | "mapped_state" | "mapped_event" | "wiring")
                    )
            );
            v
        }
        Err(e) => {
            json!({"id":id,"verified":false,"observed":"unresolved","diagnostic":e.to_string(),"elapsed_us":start.elapsed().as_micros()})
        }
    };
    #[cfg(target_os = "linux")]
    pressure::finish(tick);
    out["file"] = json!(file);
    if args.len() > 3 {
        out["support"] = json!(&args[3..]);
    }
    out["task"] = json!("source");
    out["expected"] = Value::Null;
    out
}

// When the caller has provided one Linux CPU per worker, keep the worker
// and its successive children together. Never widen the inherited CPU set.
#[cfg(target_os = "linux")]
fn pin_worker(index: usize, jobs: usize) {
    type Mask = [usize; 1024 / usize::BITS as usize];
    unsafe extern "C" {
        fn sched_getaffinity(pid: i32, size: usize, mask: *mut Mask) -> i32;
        fn sched_setaffinity(pid: i32, size: usize, mask: *const Mask) -> i32;
    }
    let mut allowed: Mask = [0; 1024 / usize::BITS as usize];
    let size = std::mem::size_of::<Mask>();
    // SAFETY: pid zero selects only the calling thread. Both calls use
    // aligned, live buffers of exactly the supplied length.
    if jobs <= 1 || unsafe { sched_getaffinity(0, size, &mut allowed) } != 0 {
        return;
    }
    if allowed.iter().map(|w| w.count_ones() as usize).sum::<usize>() != jobs {
        return;
    }
    let bits = usize::BITS as usize;
    let mut cpus = (0..1024).filter(|&cpu| allowed[cpu / bits] & (1 << (cpu % bits)) != 0);
    if let Some(cpu) = cpus.nth(index) {
        let mut single: Mask = [0; 1024 / usize::BITS as usize];
        single[cpu / bits] = 1 << (cpu % bits);
        // A denied affinity change leaves the ordinary scheduler in charge.
        unsafe { sched_setaffinity(0, size, &single) };
    }
}

fn run() -> Result<bool> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let exe = std::env::var_os("LOGICSAT_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join("rust/target/release/logicsat"))
        .canonicalize()?;
    std::env::set_current_dir(inputs::directory(&root)?)?;
    let mut args = std::env::args().skip(1);
    let mut jobs = 1usize;
    let mut comb = false;
    let mut sources = false;
    let mut filter = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--comb" => comb = true,
            "--sources" => sources = true,
            "--jobs" => jobs = args.next().ok_or("missing job count")?.parse()?,
            s if !s.starts_with('-') && filter.is_none() => filter = Some(arg),
            _ => {
                return Err(
                    "usage: logicsat-benchmark [--comb|--sources] [--jobs N] [ID_PREFIX]".into(),
                )
            }
        }
    }
    if sources && comb {
        return Err("choose one benchmark population".into());
    }
    if !(1..=64).contains(&jobs) {
        return Err("jobs outside 1..64".into());
    }
    // For the full original population the extra scan costs more than
    // it saves. Limit it to the separately materialized repair batch.
    let rank_repairs = sources && jobs > 1
        && std::env::var("LOGICSAT_GROUP").as_deref() == Ok("repairs");
    let mut selected = vec![];
    let mut work = vec![];
    let mut counts = [0usize; 3];
    let mut keys = BTreeSet::new();
    for line in BufReader::new(File::open("manifest.jsonl")?).lines() {
        let row: Value = serde_json::from_str(&line?)?;
        let id = field(&row, "id")?;
        if !keys.insert(id.to_string()) {
            return Err(format!("duplicate id {id}").into());
        }
        let mut bytes = 0u64;
        if field(&row, "task")? == "source" {
            let primary = field(&row, "file")?;
            bytes = artifact(primary)?;
            if let Some(files) = row.get("support") {
                let mut seen = BTreeSet::from([primary]);
                for path in files.as_array().ok_or("support must be an array")? {
                    let name = path.as_str().ok_or("non-string support file")?;
                    if !seen.insert(name) || !name.ends_with(".sv") && !name.ends_with(".v") {
                        return Err(format!("invalid or duplicate RTL dependency for {id}").into());
                    }
                    bytes = bytes.saturating_add(artifact(name)?);
                }
            }
            if !row["expect"].is_null() || !row["argv"].as_array().is_some_and(Vec::is_empty) {
                return Err("labeled source-only case".into());
            }
            counts[2] += 1;
            if !sources {
                continue;
            }
        } else if sources {
            continue;
        }
        if filter
            .as_deref()
            .is_some_and(|pattern| !id.starts_with(pattern))
        {
            continue;
        }
        if !comb || (row["task"] == "equiv" && row["origin"]["kind"] == "comb") {
            let i = selected.len();
            if rank_repairs {
                bytes = source_weight(field(&row, "file")?, bytes);
            } else if jobs > 1 && !sources {
                bytes = input_size(&row)?;
            }
            work.push((i, false, bytes));
            if let Some(mapping) = row.get("mapping").filter(|_| !sources) {
                if field(mapping, "task")? != "blif" || field(mapping, "id")? != id {
                    return Err("invalid secondary mapping".into());
                }
                let size = if jobs > 1 { input_size(mapping)? } else { 0 };
                work.push((i, true, size));
            }
            selected.push(row);
        }
    }
    // Mapping has its own RTL inputs, independent of the primary proof.
    // Only the final verdict depends on both. Preserve CLI order for one job.
    if jobs > 1 {
        work.sort_by_key(|&(_, _, bytes)| std::cmp::Reverse(bytes));
    }
    let cursor = AtomicUsize::new(0);
    let results: Vec<_> = (0..selected.len())
        .map(|_| [std::sync::OnceLock::new(), std::sync::OnceLock::new()])
        .collect();
    std::thread::scope(|scope| {
        for worker in 0..jobs.min(work.len()) {
            let (cursor, work, selected, exe, results) = (&cursor, &work, &selected, &exe, &results);
            scope.spawn(move || {
                #[cfg(target_os = "linux")]
                pin_worker(worker, jobs.min(work.len()));
                loop {
                    let next = cursor.fetch_add(1, Ordering::Relaxed);
                    let Some(&(i, secondary, _)) = work.get(next) else {
                        break;
                    };
                    let row = if secondary { &selected[i]["mapping"] } else { &selected[i] };
                    let result = if sources {
                        Ok(source_record(exe, row))
                    } else {
                        sample(exe, row).map_err(|e| format!("{}: {e}", row["id"]))
                    };
                    results[i][usize::from(secondary)].set(result).unwrap();
                }
            });
        }
    });
    let mut out = std::io::BufWriter::with_capacity(64 * 1024, std::io::stdout().lock());
    for (row, [primary, secondary]) in selected.iter().zip(results) {
        let mut result = primary.into_inner().ok_or("missing worker result")??;
        if !sources && row.get("mapping").is_some() {
            let check = secondary.into_inner().ok_or("missing mapping result")??;
            if check["matches"] != true {
                result["matches"] = json!(false);
            }
            result["mapping"] = check;
        }
        if result[if sources { "verified" } else { "matches" }] == true {
            counts[0] += 1;
        } else {
            counts[1] += 1;
        }
        serde_json::to_writer(&mut out, &result)?;
        out.write_all(b"\n")?;
    }
    out.flush()?;
    if sources {
        eprintln!(
            "> INFO: [benchmark] mapped_and_checked={} unresolved={} attempted={}",
            counts[0],
            counts[1],
            counts[0] + counts[1]
        );
    } else {
        eprintln!(
            "> INFO: [benchmark] matched={} mismatched={} source_only={}",
            counts[0], counts[1], counts[2]
        );
    }
    if counts[0] + counts[1] == 0 {
        return Err("no runnable records selected".into());
    }
    Ok(counts[1] == 0)
}

fn main() -> ExitCode {
    match run() {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("> ERR: [benchmark] {e}");
            ExitCode::from(2)
        }
    }
}
