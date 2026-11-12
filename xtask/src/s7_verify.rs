//! `cargo xtask s7-verify`: the verification of S7comm in
//! `verification/s7/` (its README says what each part claims).
//!
//! | Command | Does |
//! | --- | --- |
//! | `s7-verify kani` | the Kani harnesses on the readers, writers and answer bounds, controls included |
//! | `s7-verify tla` | TLC on `Connection.tla` and `Memory.tla`, each config against its first line |
//! | `s7-verify resources` | the counted Kani harnesses, `Memory.tla`'s configs and the costed replays |
//! | `s7-verify diff` | `tests/s7_diff.rs`: python-snap7 and nmap against the server, the client against snap7's server |
//! | `s7-verify` or `s7-verify all` | all four |
//!
//! `diff` needs `S7_PYTHON`, a Python with python-snap7 2.x installed (its
//! wheel bundles the snap7 C library), and nmap on the path. TLC needs
//! `TLA2TOOLS`. Output goes under a fresh run directory in `s7-verify/` in
//! Cargo's target directory.

use std::path::{Path, PathBuf};

use crate::Result;
use crate::report::{Report, logged};
use crate::resources::{self, Replay, Target};
use crate::work_slice::{Gib, scoped};

const COMMAND: &str = "s7-verify";

/// The memory each Kani, Cargo or TLC run is held to.
const MEMORY: Gib = Gib(10);

const PROOFS: &str = "stdlib::protocols::s7comm::proofs::";
const RESOURCE_PROOFS: &str = "stdlib::protocols::s7comm::resource_proofs::";

/// The harnesses on the readers and writers, each control after the
/// property it breaks.
const KANI: [&str; 11] = [
    "a_message_reads_without_panicking",
    "a_job_reads_without_panicking",
    "userdata_reads_without_panicking",
    "a_read_answer_reads_without_panicking",
    "an_item_reads_back_as_written",
    "control_an_item_past_24_bits_reads_back",
    "a_block_file_reads_back_as_written",
    "a_length_field_reads_back",
    "setup_settles_within_both",
    "a_read_answer_stays_within_its_bound",
    "control_a_bound_without_padding_holds",
];

/// The counter's own check, then the counted harnesses and their control.
const KANI_RESOURCES: [&str; 7] = [
    "counting::proofs::the_counter_sees_every_allocation",
    "a_last_segment_stays_within_its_charge",
    "two_segments_stay_within_their_charge",
    "one_segment_out_stays_within_its_charge",
    "three_segments_out_stay_within_their_charge",
    "an_answer_stays_within_its_charge",
    "a_read_answer_stays_within_its_charge",
];

const KANI_RESOURCE_CONTROL: &str = "control_an_answer_written_before_its_charge";

const CONNECTION: [&str; 5] = [
    "Connection_base.cfg",
    "Connection_without_checkamq.cfg",
    "Connection_without_setupfirst.cfg",
    "Connection_without_awaitack.cfg",
    "Connection_without_oneupload.cfg",
];

const MEMORY_CONFIGS: [&str; 5] = [
    "Memory_base.cfg",
    "Memory_without_messagefirst.cfg",
    "Memory_without_downloadfirst.cfg",
    "Memory_without_listfirst.cfg",
    "Memory_without_answerfirst.cfg",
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
    let kind = |k: &str| all || args.as_slice() == [k];
    if !all && !matches!(args.as_slice(), ["kani" | "tla" | "resources" | "diff"]) {
        return Err("expected s7-verify kani, tla, resources, diff or all".into());
    }
    if kind("kani") {
        let names: Vec<String> = KANI.iter().map(|h| format!("{PROOFS}{h}")).collect();
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        report.absorb(resources::kani(&root, &out, "fictionet", &names, MEMORY)?);
    }
    if kind("tla") {
        report.absorb(tlc(&root, &out, "Connection", &CONNECTION)?);
    }
    if kind("tla") || kind("resources") {
        report.absorb(tlc(&root, &out, "Memory", &MEMORY_CONFIGS)?);
    }
    if kind("resources") {
        let mut names: Vec<String> = KANI_RESOURCES
            .iter()
            .map(|h| {
                if h.starts_with("counting::") {
                    (*h).to_string()
                } else {
                    format!("{RESOURCE_PROOFS}{h}")
                }
            })
            .collect();
        names.push(format!("{RESOURCE_PROOFS}{KANI_RESOURCE_CONTROL}"));
        let names: Vec<&str> = names.iter().map(String::as_str).collect();
        report.absorb(resources::kani(&root, &out, "fictionet", &names, MEMORY)?);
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

fn tlc(root: &Path, out: &Path, module: &str, configs: &[&str]) -> Result<Report> {
    resources::tlc(
        root,
        out,
        &root.join("verification/s7/tla"),
        module,
        configs,
    )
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
