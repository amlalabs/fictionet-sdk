use std::process::Command;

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
