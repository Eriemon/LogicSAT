//! Share the JSON input adapter with the Python test suite.
use serde_json::Value;
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};

// Keep the metadata JSON, but transport already decoded RTL and proof
// bytes verbatim. The reader consumes formats in the same serialized order.
fn detach(row: &mut Value, bodies: &mut Vec<String>) -> io::Result<()> {
    let invalid = || io::Error::other("invalid inline file");
    let keys: Vec<_> = row["formats"].as_object().ok_or_else(invalid)?.keys().cloned().collect();
    for key in keys {
        let field = row.get_mut(&key).ok_or_else(invalid)?;
        let Value::String(text) = field.take() else { return Err(invalid()); };
        *field = Value::from(text.len());
        bodies.push(text);
    }
    if let Some(mapping) = row.get_mut("mapping") {
        detach(mapping, bodies)?;
    }
    Ok(())
}

fn stream_inputs(root: &Path, repairs_only: bool, pipe: impl Write) -> io::Result<()> {
    let text = std::fs::read_to_string(root.join("dataset/logicsat-dataset.json"))?;
    let mut doc: Value = serde_json::from_str(&text)?;
    let invalid = || io::Error::other("invalid repair references");
    let mut originals = doc["original"].take();
    let originals = originals.as_array_mut().filter(|rows| rows.len() == 1842)
        .ok_or_else(|| io::Error::other("invalid original records"))?;
    let mut sources: BTreeMap<String, Option<&str>> = BTreeMap::new();
    let rows = if repairs_only {
        let repairs = doc["repairs"].as_array_mut().ok_or_else(invalid)?;
        for row in repairs.iter() {
            sources.insert(row["original_id"].as_str().ok_or_else(invalid)?.to_owned(), None);
        }
        if repairs.len() != 149 || sources.len() != repairs.len() {
            return Err(invalid());
        }
        for row in originals.iter() {
            if let Some(slot) = row["id"].as_str().and_then(|id| sources.get_mut(id)) {
                if slot.replace(row["source"].as_str().ok_or_else(invalid)?).is_some() {
                    return Err(invalid());
                }
            }
        }
        if sources.values().any(Option::is_none) { return Err(invalid()); }
        repairs
    } else {
        originals
    };
    let mut out = io::BufWriter::with_capacity(64 * 1024, pipe);
    let mut bodies = Vec::new();
    for row in rows {
        let source = if repairs_only {
            sources[row["original_id"].as_str().ok_or_else(invalid)?]
        } else { None };
        detach(row, &mut bodies)?;
        serde_json::to_writer(&mut out, &(row, source.map(str::len)))?;
        out.write_all(b"\n")?;
        for body in bodies.drain(..) {
            out.write_all(body.as_bytes())?;
        }
        if let Some(original) = source {
            out.write_all(original.as_bytes())?;
        }
    }
    out.flush()?;
    // Signal EOF before freeing the document.
    drop(out);
    Ok(())
}

pub fn directory(root: &Path) -> std::io::Result<PathBuf> {
    if let Some(path) = std::env::var_os("LOGICSAT_INPUT_DIR") {
        return PathBuf::from(path).canonicalize();
    }
    // The parent owns the temporary directory through the entire child run.
    let group = std::env::var("LOGICSAT_GROUP").unwrap_or_else(|_| "original".to_string());
    if group != "original" && group != "repairs" {
        return Err(io::Error::other("invalid dataset group"));
    }
    let mut adapter = Command::new("python3");
    adapter.args(["-B", "-S"]).arg(root.join("tests/benchmark/test_dataset_json.py"));
    adapter.arg("--inline-bytes").arg(&group)
        .arg(std::env::current_exe()?)
        .args(std::env::args_os().skip(1))
        .stdin(Stdio::piped());
    // Decode concurrently with Python startup. Close the pipe and reap
    // the child even when parsing or writing the document fails.
    let mut child = adapter.spawn()?;
    let sent = stream_inputs(root, group == "repairs", child.stdin.take().unwrap());
    let status = child.wait()?;
    sent?;
    process::exit(status.code().unwrap_or(2))
}
