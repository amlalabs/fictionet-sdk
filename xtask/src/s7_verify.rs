//! `cargo xtask s7-verify`: the verification of S7comm in
//! `verification/s7/` (its README says what each part claims).
//!
//! | Command | Does |
//! | --- | --- |
//! | `s7-verify kani [harness...]` | the Kani harnesses on the readers, writers and answer bounds, controls included, or the ones named |
//! | `s7-verify resources` | the costed replays |
//! | `s7-verify diff` | `tests/s7_diff.rs`: python-snap7 and nmap against the server, the client against snap7's server |
//! | `s7-verify` or `s7-verify all` | all three |
//!
//! `diff` needs `S7_PYTHON`, a Python with python-snap7 2.x installed (its
//! wheel bundles the snap7 C library), and nmap on the path. Output goes under a fresh run directory in `s7-verify/` in
//! Cargo's target directory.

use std::path::{Path, PathBuf};

use crate::Result;
use crate::report::{Report, logged};
use crate::resources::{self, Replay, Target};
use crate::work_slice::{Gib, scoped};

const COMMAND: &str = "s7-verify";

/// The memory each Kani or Cargo run is held to.
const MEMORY: Gib = Gib(10);

const PROOFS: &str = "stdlib::protocols::s7comm::proofs::";

/// The harnesses on the readers and writers that finish, and the control
/// after the property it breaks. The others in `verification/s7/kani/`
/// do not finish yet (verification/s7/README.md) and are run by name.
const KANI: [&str; 10] = [
    "a_message_reads_without_panicking",
    "a_read_or_write_job_reads_without_panicking",
    "any_other_job_reads_without_panicking",
    "userdata_reads_without_panicking",
    "a_read_answer_reads_without_panicking",
    "an_item_reads_back_as_written",
    "control_an_item_past_24_bits_reads_back",
    "a_block_file_reads_back_as_written",
    "a_length_field_reads_back",
    "setup_settles_within_both",
];

/// Runs `s7-verify` with the arguments after it.
pub fn run(args: &[String]) -> Result {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?
        .to_path_buf();
    let out = crate::verification_run(&crate::target_dir(&root).join(COMMAND))?;
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let mut report = Report::new("s7");
    let all = matches!(args.as_slice(), [] | ["all"]);
    let kind = |k: &str| all || args.first() == Some(&k);
    let named = match args.as_slice() {
        ["kani", named @ ..] => named,
        [] | ["all"] | ["resources" | "diff"] => &[],
        _ => {
            return Err("expected s7-verify kani [harness...], resources, diff or all".into());
        }
    };
    if kind("kani") {
        let chosen: Vec<&str> = if named.is_empty() {
            KANI.to_vec()
        } else {
            named.to_vec()
        };
        for harness in chosen {
            let name = format!("{PROOFS}{harness}");
            report.absorb(kani(&root, &out, harness, &name)?);
        }
    }
    if kind("resources") {
        // The counted Kani harnesses in verification/s7/kani/resources.rs do
        // not finish yet; `s7-verify kani <harness>` runs one by name.
        report.absorb(resources::replay(
            &root,
            &out,
            &Replay {
                name: "s7-replay",
                package: "fictionet",
                features: &[],
                targets: &[Target::Lib],
                filters: &["s7comm::tests::costed"],
            },
        )?);
    }
    if kind("diff") {
        report.absorb(diff(&root, &out)?);
    }
    report.print();
    report.result(COMMAND)
}

/// One harness, its log in a directory of its own under `out`.
fn kani(root: &Path, out: &Path, short: &str, name: &str) -> Result<Report> {
    let dir = out.join(short);
    std::fs::create_dir_all(&dir)?;
    resources::kani(root, &dir, "fictionet", &[name], MEMORY)
}

/// The differential test: it passes, or the report says where it failed.
fn diff(root: &Path, out: &Path) -> Result<Report> {
    let mut report = Report::new("diff");
    let python: PathBuf = std::env::var_os("S7_PYTHON")
        .ok_or("S7_PYTHON must name a Python with python-snap7 2.x")?
        .into();
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut command = scoped(cargo, MEMORY);
    command
        .args([
            "test",
            "-p",
            "fictionet",
            "--features",
            "tokio",
            "--test",
            "s7_diff",
        ])
        .args(["--", "--nocapture"])
        .env("S7_PYTHON", python)
        .current_dir(root);
    let (text, passed) = logged(&mut command, &out.join("diff.out"))?;
    for line in text.lines().filter(|l| l.contains(": got ")) {
        report.fail(line.trim().to_string());
    }
    if passed {
        report
            .pass("snap7 client, nmap s7-info and the client against snap7's server agree".into());
    } else {
        report.fail("s7_diff failed; see diff.out".into());
    }
    Ok(report)
}
