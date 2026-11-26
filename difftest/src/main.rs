//! `difftest`: runs the differential tests and prints the table.
//!
//! ```text
//! difftest [--guest PATH] [--kernel PATH] [--sim-only | --linux-only]
//!          [--part tcp|probes|send|configs|net]... [--only NAME] [--seed N] [--seeds N]
//!          [--tick-us N] [--one-frame-per-poll] [--out DIR] [--verbose]
//! ```
//!
//! `cargo xtask difftest` builds the guest and runs this; see README.md.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use fictionet_difftest::suite::{self, Options};
use fictionet_difftest::vm::VmConfig;
use fictionet_difftest::{configs, netcases, probe, sendcases};

#[allow(
    clippy::struct_excessive_bools,
    reason = "command-line switches, each its own flag"
)]
struct Args {
    guest: Option<PathBuf>,
    kernel: PathBuf,
    sim: bool,
    linux: bool,
    parts: Vec<String>,
    only: Option<String>,
    seed: u64,
    seeds: u64,
    tick_us: Option<i64>,
    one_frame_per_poll: bool,
    out: PathBuf,
    verbose: bool,
}

fn number<T: std::str::FromStr>(flag: &str, value: &str) -> Result<T, String> {
    value.parse().map_err(|_| format!("{flag}: a number"))
}

fn parse() -> Result<Args, String> {
    let mut args = Args {
        guest: None,
        kernel: PathBuf::from("/boot/vmlinuz-linux"),
        sim: true,
        linux: true,
        parts: Vec::new(),
        only: None,
        seed: 1,
        seeds: 8,
        tick_us: None,
        one_frame_per_poll: false,
        out: PathBuf::from("target/difftest"),
        verbose: false,
    };
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--guest" => args.guest = Some(PathBuf::from(value()?)),
            "--kernel" => args.kernel = PathBuf::from(value()?),
            "--part" => args.parts.push(value()?),
            "--only" => args.only = Some(value()?),
            "--seed" => args.seed = number(&a, &value()?)?,
            "--seeds" => args.seeds = number(&a, &value()?)?,
            "--tick-us" => args.tick_us = Some(number(&a, &value()?)?),
            "--one-frame-per-poll" => args.one_frame_per_poll = true,
            "--out" => args.out = PathBuf::from(value()?),
            "--sim-only" => args.linux = false,
            "--linux-only" => args.sim = false,
            "--verbose" => args.verbose = true,
            other => return Err(format!("unknown argument {other}")),
        }
    }
    if args.parts.is_empty() {
        args.parts = vec![
            "tcp".into(),
            "probes".into(),
            "send".into(),
            "configs".into(),
            "net".into(),
        ];
    }
    Ok(args)
}

/// `difftest --read-pcap FILE`: prints a pcap this tool wrote, a line per frame.
fn read_pcap(path: &str) -> ExitCode {
    let Ok(bytes) = std::fs::read(path) else {
        eprintln!("difftest: cannot read {path}");
        return ExitCode::FAILURE;
    };
    let mut at = 24;
    while at + 16 <= bytes.len() {
        let word =
            |o: usize| u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]]);
        let (secs, micros, len) = (word(at), word(at + 4), word(at + 8) as usize);
        let Some(frame) = bytes.get(at + 16..at + 16 + len) else {
            break;
        };
        let line =
            fictionet_difftest::wire::parse(frame).map(|f| fictionet_difftest::wire::summary(&f));
        println!("{secs}.{micros:06} {}", line.unwrap_or_default());
        at += 16 + len;
    }
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let all: Vec<String> = std::env::args().collect();
    if all.len() == 3 && all[1] == "--read-pcap" {
        return read_pcap(&all[2]);
    }
    let args = match parse() {
        Ok(args) => args,
        Err(e) => {
            eprintln!("difftest: {e}");
            return ExitCode::FAILURE;
        }
    };
    let started = Instant::now();
    let vm = |name: &str, user_net: bool| {
        args.guest
            .as_ref()
            .filter(|_| args.linux)
            .map(|guest| VmConfig {
                kernel: args.kernel.clone(),
                guest: guest.clone(),
                dir: args.out.join(name),
                user_net,
            })
    };
    if args.linux && args.guest.is_none() {
        eprintln!("difftest: no --guest given: running the in-process pairings only");
    }
    let options = Options {
        linux: vm("vm", false),
        sim: args.sim,
        only: args.only.clone(),
        out: args.out.join("pcap"),
        seed: args.seed,
        seeds: args.seeds,
        tick_us: args.tick_us,
        one_frame_per_poll: args.one_frame_per_poll,
        parts: args.parts.clone(),
    };
    let part = |name: &str| options.parts.iter().any(|p| p == name);
    let mut cells = Vec::new();
    if part("tcp") {
        cells.extend(suite::run_all(&options));
    }
    if part("probes") {
        cells.extend(probe::run_all(&options));
    }
    if part("send") {
        cells.extend(sendcases::run_all(&options));
    }
    if part("configs") {
        cells.extend(configs::run_all(&options));
    }
    if part("net") {
        cells.extend(netcases::run_all(&options, vm("vm-net", true).as_ref()));
    }
    print!("{}", suite::render(&cells, started, args.verbose));
    if cells
        .iter()
        .any(|c| c.pairing.subject_is_ours() && !c.passed())
    {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}
