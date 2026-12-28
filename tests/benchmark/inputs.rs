//! Share the JSON input adapter with the Python test suite.
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};

// Validate the entire JSON in the existing driver. Only the repair records
// and their original counterparts are needed by the Python materializer.
fn repair_inputs(root: &Path, mut pipe: impl Write) -> io::Result<()> {
    let text = std::fs::read_to_string(root.join("dataset/logicsat-dataset.json"))?;
    let doc: Value = serde_json::from_str(&text)?;
    let invalid = || io::Error::other("invalid repair references");
    let repairs = doc["repairs"].as_array().ok_or_else(invalid)?;
    let mut sources: BTreeMap<_, Option<&str>> = repairs.iter()
        .map(|r| r["original_id"].as_str().map(|id| (id, None)).ok_or_else(invalid))
        .collect::<io::Result<_>>()?;
    if repairs.len() != 149 || sources.len() != repairs.len() {
        return Err(invalid());
    }
    let originals = doc["original"].as_array().ok_or_else(invalid)?;
    if originals.len() != 1842 {
        return Err(invalid());
    }
    for row in originals {
        if let Some(slot) = row["id"].as_str().and_then(|id| sources.get_mut(id)) {
            if slot.replace(row["source"].as_str().ok_or_else(invalid)?).is_some() {
                return Err(invalid());
            }
        }
    }
    if sources.values().any(Option::is_none) {
        return Err(invalid());
    }
    // One complete pair per line lets the adapter start hashing and writing
    // while the next pair is encoded. Embedded RTL newlines are JSON escapes.
    let mut buf = Vec::new();
    for row in repairs {
        let id = row["original_id"].as_str().ok_or_else(invalid)?;
        buf.clear();
        serde_json::to_writer(&mut buf, &(row, sources[id]))?;
        buf.push(b'\n');
        pipe.write_all(&buf)?;
    }
    Ok(())
}

pub fn directory(root: &Path) -> std::io::Result<PathBuf> {
    if let Some(path) = std::env::var_os("LOGICSAT_INPUT_DIR") {
        return PathBuf::from(path).canonicalize();
    }
    // The parent owns the temporary directory through the entire child run.
    let group = std::env::var("LOGICSAT_GROUP").unwrap_or_else(|_| "original".to_string());
    let mut adapter = Command::new("python3");
    adapter.args(["-B", "-S"]).arg(root.join("tests/benchmark/test_dataset_json.py"));
    if group == "repairs" {
        adapter.arg("--repair-pairs").stdin(Stdio::piped());
    } else {
        adapter.arg("--run");
    }
    adapter.arg(&group)
        .arg(std::env::current_exe()?)
        .args(std::env::args_os().skip(1));
    let status = if group == "repairs" {
        // Decode concurrently with Python startup. Close the pipe and reap
        // the child even when parsing or writing the document fails.
        let mut child = adapter.spawn()?;
        let sent = repair_inputs(root, child.stdin.take().unwrap());
        let status = child.wait()?;
        sent?;
        status
    } else {
        adapter.status()?
    };
    process::exit(status.code().unwrap_or(2))
}
