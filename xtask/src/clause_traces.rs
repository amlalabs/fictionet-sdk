//! `cargo xtask clause-traces`: records the clause checker's traces of real
//! runs and keeps the ones the native host replays. The runs: the native TCP
//! tests (`layers/tcp/tests`), the difftest's in-process scenarios with ours
//! in them (every part, every seed), the difftest's own tests and the
//! packetdrill corpus. Each TCP host of ours writes one trace (feature
//! `trace` of `fictionet-layer-tcp`; the format is in
//! the module documentation of
//! `layers/tcp/src/trace.rs`) to `<out>/raw`; the native replay
//! check (`layers/tcp/tests/trace_replay.rs`) writes to `<out>/traces` every
//! trace's prefix whose lines the native host gives back the same, and
//! `<out>/traces/SUMMARY.tsv`.

use std::env;
use std::ffi::OsString;
use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The usage line for `--help`.
pub const USAGE: &str = "cargo xtask clause-traces [--out DIR] [--corpus DIR]\n\
        Records a trace of every TCP host of ours in the native TCP tests, the difftest's\n\
        in-process runs (--sim-only, every seed), the difftest's tests and the packetdrill\n\
        corpus (DIR holds the pinned packetdrill/ and linux-v6.18/ checkouts; default\n\
        tcp-corpora in ../.fictionet-comp-work beside the SDK), replays each through the native\n\
        host, and writes the prefixes it gives back the same to OUT/traces (default\n\
        $CARGO_TARGET_DIR/clause-traces), with SUMMARY.tsv. The format: layers/tcp/src/trace.rs.\n";

/// The audited packetdrill ports and the profile each runs with
/// (`crm/ideas/packetdrill-corpus-20261125.md`).
const AUDITED: [(&str, &str); 6] = [
    (
        "packetdrill/gtests/net/tcp/close/close-on-syn-sent.pkt",
        "--audited-syn-close",
    ),
    (
        "linux-v6.18/tools/testing/selftests/net/packetdrill/tcp_close_close-on-syn-sent.pkt",
        "--audited-syn-close",
    ),
    (
        "packetdrill/gtests/net/tcp/blocking/blocking-connect.pkt",
        "--audited-blocking-connect",
    ),
    (
        "linux-v6.18/tools/testing/selftests/net/packetdrill/tcp_blocking_blocking-connect.pkt",
        "--audited-blocking-connect",
    ),
    (
        "packetdrill/gtests/net/tcp/close/close-local-close-then-remote-fin.pkt",
        "--audited-local-close",
    ),
    (
        "linux-v6.18/tools/testing/selftests/net/packetdrill/tcp_close_close-local-close-then-remote-fin.pkt",
        "--audited-local-close",
    ),
];

fn cargo() -> OsString {
    env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"))
}

fn target_dir(root: &Path) -> PathBuf {
    env::var_os("CARGO_TARGET_DIR").map_or_else(|| root.join("target"), PathBuf::from)
}

fn run(what: &str, command: &mut Command, must_pass: bool) -> io::Result<()> {
    eprintln!("clause-traces: {what}");
    let ok = command.status()?.success();
    if ok || !must_pass {
        if !ok {
            eprintln!("clause-traces: {what} reported failures; its traces are kept");
        }
        Ok(())
    } else {
        Err(Error::other(format!("clause-traces: {what} failed")))
    }
}

fn pkt_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            pkt_files(&p, out);
        } else if p.extension().is_some_and(|x| x == "pkt") {
            out.push(p);
        }
    }
}

/// The output directory and the corpus directory from the arguments.
fn parse(
    root: &Path,
    mut arguments: impl Iterator<Item = OsString>,
) -> io::Result<(PathBuf, PathBuf)> {
    let mut out = target_dir(root).join("clause-traces");
    // Beside the SDK checkout, or beside a worktree made in that folder.
    let mut corpus = [
        root.join("../.fictionet-comp-work/tcp-corpora"),
        root.join("../tcp-corpora"),
    ]
    .into_iter()
    .find(|d| d.is_dir())
    .unwrap_or_else(|| root.join("../.fictionet-comp-work/tcp-corpora"));
    while let Some(a) = arguments.next() {
        match a.to_str() {
            Some("--out") => {
                out = arguments
                    .next()
                    .ok_or_else(|| Error::other("--out needs a directory"))?
                    .into();
            }
            Some("--corpus") => {
                corpus = arguments
                    .next()
                    .ok_or_else(|| Error::other("--corpus needs a directory"))?
                    .into();
            }
            _ => return Err(Error::other(USAGE)),
        }
    }
    if !corpus.join("packetdrill").is_dir() || !corpus.join("linux-v6.18").is_dir() {
        return Err(Error::other(format!(
            "no packetdrill corpus at {} (--corpus DIR: the pinned packetdrill/ and linux-v6.18/ checkouts)",
            corpus.display()
        )));
    }
    Ok((out, corpus))
}

/// A command that records into `raw`.
fn recording(root: &Path, raw: &Path, program: impl AsRef<std::ffi::OsStr>) -> Command {
    let mut c = Command::new(program);
    c.current_dir(root)
        .env("CLAUSE_TRACE_DIR", raw)
        .env_remove("CLAUSE_TRACE_RAW");
    c
}

/// The runs of the native TCP tests and the difftest.
fn record_tests_and_difftest(root: &Path, raw: &Path) -> io::Result<()> {
    let mut tests = recording(root, raw, cargo());
    tests.args([
        "test",
        "--release",
        "-p",
        "fictionet-layer-tcp",
        "--features",
        "trace",
    ]);
    run("the native TCP tests", &mut tests, true)?;
    let mut difftest = recording(root, raw, cargo());
    difftest.args([
        "run",
        "--release",
        "-p",
        "fictionet-difftest",
        "--features",
        "trace",
        "--bin",
        "difftest",
        "--",
        "--sim-only",
        "--out",
    ]);
    difftest.arg(target_dir(root).join("difftest"));
    run("the difftest's in-process runs", &mut difftest, false)?;
    let mut difftest_tests = recording(root, raw, cargo());
    difftest_tests.args([
        "test",
        "--release",
        "-p",
        "fictionet-difftest",
        "--features",
        "trace,packetdrill",
    ]);
    run("the difftest's tests", &mut difftest_tests, false)
}

/// The runs of the packetdrill corpus: the audited ports with their
/// profiles, then every script as written.
fn record_packetdrill(root: &Path, raw: &Path, corpus: &Path) -> io::Result<()> {
    let mut build = Command::new(cargo());
    build.current_dir(root).args([
        "build",
        "--release",
        "-p",
        "fictionet-difftest",
        "--features",
        "trace,packetdrill",
        "--bin",
        "packetdrill",
    ]);
    run("the packetdrill runner", &mut build, true)?;
    let packetdrill = target_dir(root).join("release").join("packetdrill");
    for (path, profile) in AUDITED {
        let mut one = recording(root, raw, &packetdrill);
        one.args(["fictionet", profile]).arg(corpus.join(path));
        run(&format!("packetdrill {path}"), &mut one, false)?;
    }
    let mut all = Vec::new();
    pkt_files(&corpus.join("packetdrill"), &mut all);
    pkt_files(&corpus.join("linux-v6.18"), &mut all);
    all.sort();
    if !all.is_empty() {
        let mut every = recording(root, raw, &packetdrill);
        every.arg("fictionet").args(&all);
        run("packetdrill over the whole corpus", &mut every, false)?;
    }
    Ok(())
}

/// Runs the command.
///
/// # Errors
///
/// When a build fails, a test of the TCP layer fails, or the replay check
/// cannot run.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let (out, corpus) = parse(root, arguments)?;
    let raw = out.join("raw");
    let traces = out.join("traces");
    for d in [&raw, &traces] {
        if d.exists() {
            fs::remove_dir_all(d)?;
        }
        fs::create_dir_all(d)?;
    }
    record_tests_and_difftest(root, &raw)?;
    record_packetdrill(root, &raw, &corpus)?;
    let mut replay = Command::new(cargo());
    replay
        .current_dir(root)
        .args([
            "test",
            "--release",
            "-p",
            "fictionet-layer-tcp",
            "--features",
            "trace",
            "--test",
            "trace_replay",
            "--",
            "--nocapture",
        ])
        .env_remove("CLAUSE_TRACE_DIR")
        .env("CLAUSE_TRACE_RAW", &raw)
        .env("CLAUSE_TRACE_OUT", &traces);
    run("the native replay check", &mut replay, true)?;
    // `traces` keeps what the raw traces hold that the replay gives back;
    // SUMMARY.tsv says where each other one differs.
    fs::remove_dir_all(&raw)?;
    eprintln!("clause-traces: {}", traces.display());
    Ok(())
}
