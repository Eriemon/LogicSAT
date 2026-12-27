//! Share the JSON input adapter with the Python test suite.
use std::path::{Path, PathBuf};
use std::process::{self, Command};

pub fn directory(root: &Path) -> std::io::Result<PathBuf> {
    if let Some(path) = std::env::var_os("LOGICSAT_INPUT_DIR") {
        return PathBuf::from(path).canonicalize();
    }
    // The parent owns the temporary directory through the entire child run.
    let group = std::env::var("LOGICSAT_GROUP").unwrap_or_else(|_| "original".to_string());
    let status = Command::new("python3")
        .arg("-B")
        .arg(root.join("tests/benchmark/test_dataset_json.py"))
        .args(["--run", &group])
        .arg(std::env::current_exe()?)
        .args(std::env::args_os().skip(1))
        .status()?;
    process::exit(status.code().unwrap_or(2))
}
