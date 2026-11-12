//! `cargo xtask ot-verify`: the proofs and differential tests of the
//! industrial protocols in `verification/ot/`.
//!
//! | Command | Does |
//! | --- | --- |
//! | `ot-verify kani [name...]` | every harness that has passed, one at a time, or those named (by the last part of their path, counted and not yet finishing ones included) |
//! | `ot-verify resources` | the counter's check and the costed replays |
//! | `ot-verify diff` | `tests/ot_diff.rs`: the servers against nmap and Python clients |
//! | `ot-verify all` | all three |
//!
//! `diff` needs nmap on the path and `OT_DIFF_PYTHON` naming a Python with
//! the client libraries the README lists. Output goes to a fresh run
//! directory under `ot-verify/` in Cargo's target directory.

use std::path::{Path, PathBuf};

use crate::Result;
use crate::report::{Report, logged};
use crate::resources::{self, Replay, Target};
use crate::work_slice::{Gib, scoped};

const COMMAND: &str = "ot-verify";

/// The harnesses that have passed: readers that never panic and writers
/// that read back.
const KANI: [&str; 9] = [
    "stdlib::protocols::modbus::proofs::requests_read_without_panic",
    "stdlib::protocols::modbus::proofs::identification_requests_write_and_read_back",
    "stdlib::protocols::fins::proofs::frames_read_without_panic_and_write_back",
    "stdlib::protocols::fins::proofs::commands_read_without_panic",
    "stdlib::protocols::fins::proofs::responses_read_without_panic",
    "stdlib::protocols::fins::proofs::clocks_write_back",
    "stdlib::protocols::fins::proofs::statuses_write_back",
    "stdlib::protocols::fins::proofs::tcp_messages_read_without_panic_and_write_back",
    "stdlib::protocols::slmp::proofs::frames_read_without_panic_and_write_back",
];

/// The counter's own check, which has passed.
const KANI_RESOURCES: [&str; 1] = ["counting::proofs::the_counter_sees_every_allocation"];

/// Harnesses that have not yet finished on this workstation (CBMC ran
/// out of its 14 GiB, or the run was stopped first, or the harness has
/// not run in its present form). They are not must-pass; `ot-verify kani
/// <name>` runs one.
const NOT_YET_FINISHING: [&str; 21] = [
    "stdlib::protocols::modbus::proofs::single_requests_write_back",
    "stdlib::protocols::modbus::proofs::register_writes_write_back",
    "stdlib::protocols::modbus::proofs::coil_writes_write_back",
    "stdlib::protocols::modbus::proofs::identification_responses_read_without_panic",
    "stdlib::protocols::modbus::proofs::identification_responses_write_back",
    "stdlib::protocols::modbus::proofs::every_answer_is_a_response_a_device_may_send",
    "stdlib::protocols::fins::proofs::commands_write_back",
    "stdlib::protocols::fins::proofs::run_and_stop_write_back",
    "stdlib::services::ot::fins::opening::frames_flow_only_after_a_node_is_given",
    "stdlib::protocols::slmp::proofs::commands_read_without_panic",
    "stdlib::protocols::slmp::proofs::commands_write_back",
    "stdlib::services::ot::modbus::proofs::a_coil_read_stays_within_its_charge",
    "stdlib::services::ot::modbus::proofs::a_coil_write_stays_within_its_charge",
    "stdlib::services::ot::modbus::proofs::register_reads_and_writes_stay_within_their_charge",
    "stdlib::services::ot::modbus::proofs::identification_answers_stay_within_their_charge",
    "stdlib::services::ot::fins::proofs::a_memory_read_stays_within_its_charge",
    "stdlib::services::ot::fins::proofs::a_memory_write_stays_within_its_charge",
    "stdlib::services::ot::fins::proofs::controller_reads_stay_within_their_charge",
    "stdlib::services::ot::slmp::proofs::a_bit_read_stays_within_its_charge",
    "stdlib::services::ot::slmp::proofs::word_reads_and_writes_stay_within_their_charge",
    "stdlib::services::ot::slmp::proofs::other_answers_stay_within_their_charge",
];

/// The costed sessions.
const REPLAYS: [Replay<'static>; 1] = [Replay {
    name: "ot-answers",
    package: "fictionet",
    features: &[],
    targets: &[Target::Lib],
    filters: &[
        "services::ot::modbus::tests::costed_answers_stay_within_the_charge",
        "services::ot::fins::tests::costed_fins_answers_stay_within_the_charge",
        "services::ot::slmp::tests::costed_slmp_answers_stay_within_the_charge",
    ],
}];

/// Runs `ot-verify` with the arguments after it.
pub fn run(args: &[String]) -> Result {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?
        .to_path_buf();
    let out = crate::verification_run(&crate::target_dir(&root).join("ot-verify"))?;
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let report = match args.as_slice() {
        ["kani"] => kani(&root, &out)?,
        ["kani", names @ ..] => {
            let chosen: Vec<&str> = KANI
                .iter()
                .chain(&KANI_RESOURCES)
                .chain(&NOT_YET_FINISHING)
                .copied()
                .filter(|h| names.iter().any(|n| h.ends_with(&format!("::{n}"))))
                .collect();
            if let Some(unknown) = names
                .iter()
                .find(|n| !chosen.iter().any(|h| h.ends_with(&format!("::{n}"))))
            {
                return Err(
                    format!("{unknown} is not the last part of a harness ot-verify runs").into(),
                );
            }
            each(&root, &out, &chosen)?
        }
        ["resources"] => resources(&root, &out)?,
        ["diff"] => diff(&root, &out)?,
        ["all"] => {
            let mut report = Report::new("all");
            for step in [
                kani(&root, &out)?,
                resources(&root, &out)?,
                diff(&root, &out)?,
            ] {
                report.pass(step.heading());
                report.absorb(step);
            }
            report
        }
        _ => {
            return Err("expected ot-verify kani [name...], resources, diff, or all".into());
        }
    };
    report.print();
    report.result(COMMAND)
}

fn kani(root: &Path, out: &Path) -> Result<Report> {
    each(root, out, &KANI)
}

/// Each of `harnesses` in a Kani run of its own, so one that runs out of
/// memory leaves the others their verdicts. After the first run Cargo
/// reuses the compiled crate.
fn each(root: &Path, out: &Path, harnesses: &[&str]) -> Result<Report> {
    let mut report = Report::new("kani");
    for harness in harnesses {
        let log = out.join(harness.replace("::", "-"));
        std::fs::create_dir_all(&log)?;
        report.absorb(resources::kani(
            root,
            &log,
            "fictionet",
            &[harness],
            Gib(14),
        )?);
    }
    Ok(report)
}

fn resources(root: &Path, out: &Path) -> Result<Report> {
    let mut report = Report::new("resources");
    report.absorb(each(root, out, &KANI_RESOURCES)?);
    for replay in &REPLAYS {
        report.absorb(resources::replay(root, out, replay)?);
    }
    Ok(report)
}

/// The differential test binary, each test reported by name.
fn diff(root: &Path, out: &Path) -> Result<Report> {
    let mut report = Report::new("diff");
    let python: PathBuf = std::env::var_os("OT_DIFF_PYTHON")
        .ok_or("OT_DIFF_PYTHON must name a Python with the client libraries")?
        .into();
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let (text, passed) = logged(
        scoped(cargo, Gib(10))
            .args([
                "test",
                "-p",
                "fictionet",
                "--features",
                "tokio",
                "--test",
                "ot_diff",
            ])
            .args(["--", "--nocapture", "--test-threads", "1"])
            .env("OT_DIFF_PYTHON", python)
            .current_dir(root),
        &out.join("diff.out"),
    )?;
    // Each test's verdict can follow what it printed on the same line, so
    // the failures come from the list the harness prints at the end.
    let mut failures = Vec::new();
    let mut listing = false;
    for line in text.lines() {
        if line == "failures:" {
            listing = true;
        } else if listing && let Some(name) = line.strip_prefix("    ") {
            failures.push(name.to_string());
        } else if listing && line.starts_with("test result:") {
            listing = false;
        }
    }
    failures.dedup();
    let summary = text
        .lines()
        .rev()
        .find(|line| line.starts_with("test result:"))
        .map(str::to_string);
    for failure in &failures {
        report.fail(format!("{failure}: disagrees; see diff.out"));
    }
    match summary {
        Some(summary) if passed && failures.is_empty() => report.pass(summary),
        Some(summary) => report.fail(format!("{summary}; see diff.out")),
        None => report.fail("the differential tests did not run; see diff.out".into()),
    }
    Ok(report)
}
