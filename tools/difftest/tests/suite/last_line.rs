use std::process::Command;
use std::time::Instant;

use fictionet_difftest::suite::{Cell, Pairing, boot_failure, closing, render};

/// A run in which the stack under test failed.
fn failed(pairing: Pairing) -> Cell {
    boot_failure(pairing, "it is off")
}

#[test]
fn a_failure_of_fictionet_fails_the_run() {
    let cells = [failed(Pairing::SmolOurs), failed(Pairing::OursSmol)];
    let (line, is_passed) = closing(&cells, &[("dst", true)]);
    assert_eq!(line, "Fictionet did not pass: scenarios");
    assert!(!is_passed);
    let (line, is_passed) = closing(&[], &[("dst", false), ("http", true), ("ssh", false)]);
    assert_eq!(line, "Fictionet did not pass: dst, ssh");
    assert!(!is_passed);
}

#[test]
fn a_failure_of_another_stack_is_listed_and_does_not_fail_the_run() {
    let cells = [failed(Pairing::SmolOurs)];
    assert_eq!(closing(&cells, &[]), ("Fictionet passed".into(), true));
    let text = render(&cells, Instant::now(), false);
    assert!(text.contains("== boot [smol>ours]"), "{text}");
    assert!(text.contains("the guest did not boot: it is off"), "{text}");
    assert!(text.contains("Fictionet under test: 0 runs, 0 failed\n"));
    assert!(text.contains("other stacks under test: 1 runs, 1 failed\n"));
}

#[test]
fn the_command_ends_with_what_fictionet_did() {
    // smoltcp does not answer this one, and Fictionet does.
    let ran = Command::new(env!("CARGO_BIN_EXE_difftest"))
        .args(["--sim-only", "--part", "probes"])
        .args(["--only", "rst-in-window-inexact", "--out"])
        .arg(env!("CARGO_TARGET_TMPDIR"))
        .output()
        .unwrap();
    let text = String::from_utf8(ran.stdout).unwrap();
    assert!(text.contains("== rst-in-window-inexact [smol>ours]"));
    assert_eq!(text.lines().last(), Some("Fictionet passed"), "{text}");
    assert!(ran.status.success());
}
