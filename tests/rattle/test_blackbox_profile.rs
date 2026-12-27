//! Diagnostic launcher for one isolated black-box test, never used for acceptance timings.
use std::fs::OpenOptions;
use std::io::{self, Write};
use std::process::{Command, ExitCode, Stdio};
use std::time::Instant;

fn main() -> io::Result<ExitCode> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let mode = args.first().map_or("", String::as_str);
    // LOGICSAT_PROFILE forces the general engine. Respect commands that
    // could use the CLI fast path and measure only their wall time.
    let fast = (mode == "sat" && args.len() == 2)
        || (matches!(mode, "equiv" | "induct") && args.get(3).is_some_and(|s| s == "--"));
    let mut child = Command::new(env!("LOGICSAT_PROFILE_BIN"));
    child.args(&args).stdin(Stdio::inherit()).stdout(Stdio::inherit());
    if !fast {
        child.env("LOGICSAT_PROFILE", "1");
    }
    let start = Instant::now();
    let reply = child.output()?;
    let elapsed = start.elapsed().as_nanos();
    let mut log = OpenOptions::new().create(true).append(true).open(env!("LOGICSAT_PROFILE_LOG"))?;
    writeln!(log, "command={mode} elapsed_ns={elapsed} status={}", reply.status)?;
    for line in reply.stderr.split_inclusive(|&b| b == b'\n') {
        let timing = ["> INFO: [profile] ns ", "> INFO: [group] ", "> INFO: [prepared] ",
                      "> INFO: [incremental] ", "> INFO: [project_detail] ", "> INFO: [sweep_cache] "];
        if !fast && timing.iter().any(|prefix| line.starts_with(prefix.as_bytes())) {
            log.write_all(line)?;
        } else {
            io::stderr().write_all(line)?;
        }
    }
    Ok(ExitCode::from(reply.status.code().unwrap_or(255) as u8))
}
