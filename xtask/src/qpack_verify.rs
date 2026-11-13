//! Production QPACK explorations and allocator replays.

use std::path::Path;
use std::process::Command;

use crate::Result;

pub fn run(args: &[String]) -> Result {
    match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["all"] => crate::explore::run(&["qpack".into()])?,
        ["replay"] => {}
        _ => return Err("expected qpack-verify replay or all".into()),
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let status = Command::new(cargo)
        .current_dir(root)
        .args([
            "test",
            "-p",
            "fictionet",
            "--test",
            "qpack_dynamic",
            "--",
            "--nocapture",
        ])
        .status()?;
    if status.success() {
        Ok(())
    } else {
        Err("QPACK allocator replay failed".into())
    }
}
