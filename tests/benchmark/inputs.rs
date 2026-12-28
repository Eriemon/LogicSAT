//! Share the JSON input adapter with the Python test suite.
use serde_json::Value;
use std::collections::BTreeSet;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};

// Validate the entire JSON in the existing driver. Only the repair records
// and their original counterparts are needed by the Python materializer.
fn repair_inputs(root: &Path) -> io::Result<Vec<u8>> {
    let bytes = std::fs::read(root.join("dataset/logicsat-dataset.json"))?;
    let mut doc: Value = serde_json::from_slice(&bytes)?;
    let invalid = || io::Error::other("invalid repair references");
    let repairs = doc["repairs"].as_array().ok_or_else(invalid)?;
    let ids: BTreeSet<_> = repairs.iter()
        .map(|r| r["original_id"].as_str().map(str::to_owned).ok_or_else(invalid))
        .collect::<io::Result<_>>()?;
    if repairs.len() != 149 || ids.len() != repairs.len() {
        return Err(invalid());
    }
    let originals = doc["original"].as_array_mut().ok_or_else(invalid)?;
    if originals.len() != 1842 {
        return Err(invalid());
    }
    originals.retain(|r| r["id"].as_str().is_some_and(|id| ids.contains(id)));
    if originals.len() != ids.len() {
        return Err(invalid());
    }
    Ok(serde_json::to_vec(&doc)?)
}

pub fn directory(root: &Path) -> std::io::Result<PathBuf> {
    if let Some(path) = std::env::var_os("LOGICSAT_INPUT_DIR") {
        return PathBuf::from(path).canonicalize();
    }
    // The parent owns the temporary directory through the entire child run.
    let group = std::env::var("LOGICSAT_GROUP").unwrap_or_else(|_| "original".to_string());
    let mut adapter = Command::new("python3");
    adapter.arg("-B").arg(root.join("tests/benchmark/test_dataset_json.py"));
    if group == "repairs" {
        adapter.arg("--repair-input").stdin(Stdio::piped());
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
        let mut pipe = child.stdin.take().unwrap();
        let sent = repair_inputs(root).and_then(|payload| pipe.write_all(&payload));
        drop(pipe);
        let status = child.wait()?;
        sent?;
        status
    } else {
        adapter.status()?
    };
    process::exit(status.code().unwrap_or(2))
}
