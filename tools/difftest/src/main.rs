//! `difftest`: runs the differential tests and prints the table.
//!
//! ```text
//! difftest [--guest PATH] [--kernel PATH] [--sim-only | --linux-only]
//!          [--part tcp|probes|send|configs|net|router|dst|stations|long|http|ssh]...
//!          [--only NAME] [--seed N] [--seeds N] [--judge-one-in N]
//!          [--shrink] [--path I,J,..] [--linux-every N] [--linux-jobs N]
//!          [--linux-fresh] [--linux-setup WORDS] [--every-setting] [--ours]
//!          [--plans late-reader|two-falls|part-acks] [--seed-list N,N,..] [--threads N]
//!          [--tick-us N] [--one-frame-per-poll] [--out DIR] [--verbose]
//!          [--http-peer go|node|nginx=PATH]... [--http-client curl|go=PATH]...
//! ```
//!
//! `--kernel` takes a kernel image, a kernel package unpacked in a folder,
//! or a folder of those: then `dst` deals its seeds over all of them, and
//! the other parts run on the newest. `--linux-setup "cc=bbr sack=0"` sets
//! the guest up by hand (`plain`: as it starts); without it each `dst`
//! seed draws its setup, and the other parts run on a plain guest.
//!
//! `--judge-one-in N` has the second judge (feature `smollet`) read one run
//! in N; it takes longer than the runs do.
//!
//! `cargo xtask difftest` builds the guest and runs this; see README.md.

use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

use fictionet_difftest::http::{outside, tools};
use fictionet_difftest::linux_setup::LinuxSetup;
use fictionet_difftest::router;
use fictionet_difftest::second_judge::{self, Judge, Setup};
use fictionet_difftest::suite::{self, Kind, Options, Ran, Turns};
use fictionet_difftest::vm::{Second, VmConfig, kernels};
use fictionet_difftest::{configs, dst, http, long, netcases, probe, sendcases, ssh, stations};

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
    judge_one_in: u64,
    tick_us: Option<i64>,
    one_frame_per_poll: bool,
    out: PathBuf,
    verbose: bool,
    shrink: bool,
    linux_every: u64,
    linux_jobs: usize,
    linux_fresh: bool,
    linux_setup: Option<LinuxSetup>,
    ours: bool,
    every_setting: bool,
    seed_list: Vec<u64>,
    plans: Option<dst::changes::Plans>,
    threads: usize,
    path: Vec<usize>,
    http_peers: Vec<(outside::Kind, PathBuf)>,
    http_clients: Vec<(tools::Kind, PathBuf)>,
}

/// What `--part` takes.
const PARTS: [&str; 11] = [
    "tcp", "probes", "send", "configs", "net", "router", "dst", "stations", "long", "http", "ssh",
];

fn number<T: std::str::FromStr>(flag: &str, value: &str) -> Result<T, String> {
    value.parse().map_err(|_| format!("{flag}: a number"))
}

fn numbers<T: std::str::FromStr>(flag: &str, value: &str) -> Result<Vec<T>, String> {
    let words = value.split(',').filter(|w| !w.is_empty());
    words.map(|w| number(flag, w)).collect()
}

#[allow(clippy::too_many_lines, reason = "one arm per option")]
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
        judge_one_in: 1,
        tick_us: None,
        one_frame_per_poll: false,
        out: PathBuf::from("target/difftest"),
        verbose: false,
        shrink: false,
        linux_every: 300,
        linux_jobs: 1,
        linux_fresh: false,
        linux_setup: None,
        ours: false,
        every_setting: false,
        seed_list: Vec::new(),
        plans: None,
        threads: std::thread::available_parallelism().map_or(4, |n| n.get()),
        path: Vec::new(),
        http_peers: Vec::new(),
        http_clients: Vec::new(),
    };
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        let mut value = || it.next().ok_or_else(|| format!("{a} needs a value"));
        match a.as_str() {
            "--guest" => args.guest = Some(PathBuf::from(value()?)),
            "--kernel" => args.kernel = PathBuf::from(value()?),
            "--part" => {
                let part = value()?;
                // A part that is not there would test nothing and pass.
                if !PARTS.contains(&part.as_str()) {
                    return Err(format!(
                        "unknown part {part} (there are {})",
                        PARTS.join(", ")
                    ));
                }
                args.parts.push(part);
            }
            "--only" => args.only = Some(value()?),
            "--seed" => args.seed = number(&a, &value()?)?,
            "--seeds" => args.seeds = number(&a, &value()?)?,
            "--judge-one-in" => args.judge_one_in = number(&a, &value()?)?,
            "--tick-us" => args.tick_us = Some(number(&a, &value()?)?),
            "--one-frame-per-poll" => args.one_frame_per_poll = true,
            "--out" => args.out = PathBuf::from(value()?),
            "--sim-only" => args.linux = false,
            "--linux-only" => args.sim = false,
            "--verbose" => args.verbose = true,
            "--shrink" => args.shrink = true,
            "--linux-every" => args.linux_every = number(&a, &value()?)?,
            "--linux-jobs" => args.linux_jobs = number(&a, &value()?)?,
            "--linux-fresh" => args.linux_fresh = true,
            "--linux-setup" => args.linux_setup = Some(value()?.parse()?),
            "--ours" => args.ours = true,
            "--every-setting" => args.every_setting = true,
            "--plans" => args.plans = Some(value()?.parse()?),
            "--seed-list" => args.seed_list = numbers(&a, &value()?)?,
            "--threads" => args.threads = number(&a, &value()?)?,
            "--http-peer" => {
                let peer = http::named(&value()?, &outside::Kind::ALL, outside::Kind::name)?;
                args.http_peers.push(peer);
            }
            "--http-client" => {
                let client = http::named(&value()?, &tools::Kind::ALL, tools::Kind::name)?;
                args.http_clients.push(client);
            }
            "--path" => {
                args.path = numbers(&a, &value()?)?;
            }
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

/// `--part dst`: prints its report; gives whether Fictionet passed.
fn run_dst(args: &Args, kernels: Vec<PathBuf>, linux: Option<VmConfig>, turns: &Turns) -> bool {
    let (text, ok) = dst::run_all(&dst::DstOptions {
        seed: args.seed,
        seeds: args.seeds,
        seed_list: args.seed_list.clone(),
        linux_every: args.linux_every,
        plans: args.plans,
        linux,
        kernels,
        ours: args.ours,
        shrink: args.shrink,
        verbose: args.verbose,
        threads: args.threads,
        linux_jobs: args.linux_jobs,
        linux_fresh: args.linux_fresh,
        path: args.path.clone(),
        out: args.out.clone(),
        draw: dst::plan::DrawSettings::from_env(),
        turns: turns.clone(),
    });
    print!("{text}");
    ok
}

/// Why nothing was compared with Linux.
const NO_GUEST: &str = "there is no guest";

/// `--part router`: prints its report; gives whether both routers sent the
/// same.
fn run_router(args: &Args, linux: Option<VmConfig>) -> Ran {
    let Some(config) = linux else {
        return Ran::Not(NO_GUEST.into());
    };
    let options = router::RouterOptions {
        only: args.only.clone(),
        seed: args.seed,
        seeds: args.seeds,
        linux_jobs: args.linux_jobs.max(1),
        verbose: args.verbose,
    };
    let (text, ok) = router::run_all(&options, &config);
    print!("{text}");
    ok.into()
}

/// `--part ssh`: prints its report; gives whether Fictionet passed.
fn run_ssh(args: &Args) -> bool {
    let seeds = match &args.seed_list[..] {
        [] => (args.seed..args.seed + args.seeds).collect(),
        list => list.to_vec(),
    };
    let (text, ok) = ssh::run_all(&ssh::Options {
        only: args.only.clone(),
        seeds,
        threads: args.threads,
        shrink: args.shrink,
    });
    print!("{text}");
    ok
}

/// `--part stations`: prints its report; gives whether Fictionet passed.
fn run_stations(args: &Args, linux: Option<VmConfig>) -> bool {
    let (text, ok) = stations::run_all(&stations::StationsOptions {
        seeds: args.seed..args.seed + args.seeds,
        threads: args.threads,
        linux_jobs: args.linux_jobs.max(1),
        linux,
        sim: args.sim,
        verbose: args.verbose,
        out: args.out.join("pcap"),
    });
    print!("{text}");
    ok
}

/// `--part long`: prints its report; gives whether no rule was broken.
fn run_long(args: &Args) -> bool {
    let (text, ok) = long::run_all(args.seed, args.seeds, args.threads);
    print!("{text}");
    ok
}

/// `--part http`: prints its report; gives whether Fictionet passed.
fn run_http(args: &Args) -> bool {
    let (text, ok) = http::run_all(&http::HttpOptions {
        seed: args.seed,
        seeds: args.seeds,
        shrink: args.shrink,
        verbose: args.verbose,
        threads: args.threads,
        programs: args.http_peers.clone(),
        tools: args.http_clients.clone(),
    });
    print!("{text}");
    ok
}

/// Only run the client after unshare put us in a fresh network.
fn loopback_client(mut args: impl Iterator<Item = std::ffi::OsString>) -> ExitCode {
    use std::os::unix::process::CommandExt;
    use std::process::Command;
    let (Some(parent), Some(program)) = (args.next(), args.next()) else {
        return ExitCode::FAILURE;
    };
    let here = std::fs::read_link("/proc/self/ns/net").expect("network namespace");
    assert_ne!(here.as_os_str(), parent);
    let devices = std::fs::read_to_string("/proc/net/dev").expect("network devices");
    let names = devices
        .lines()
        .filter_map(|s| s.split_once(':'))
        .map(|(n, _)| n.trim());
    assert!(names.eq(["lo"]));
    let status = Command::new("ip")
        .args(["link", "set", "lo", "up"])
        .status()
        .expect("ip link");
    if !status.success() {
        return ExitCode::FAILURE;
    }
    let error = Command::new(program).args(args).exec();
    eprintln!("difftest client: {error}");
    ExitCode::FAILURE
}

#[allow(clippy::too_many_lines, reason = "one part after another")]
fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    if args.next().is_some_and(|arg| arg == "--loopback-client") {
        return loopback_client(args);
    }
    let all: Vec<String> = std::env::args().collect();
    if all.len() == 3 && all[1] == "--read-pcap" {
        return read_pcap(&all[2]);
    }
    if all.len() == 3 && all[1] == "--ssh-relay" {
        return match ssh::relay(&all[2]) {
            Ok(()) => ExitCode::SUCCESS,
            Err(_) => ExitCode::FAILURE,
        };
    }
    let args = match parse() {
        Ok(args) => args,
        Err(e) => {
            eprintln!("difftest: {e}");
            return ExitCode::FAILURE;
        }
    };
    let started = Instant::now();
    eprintln!("difftest: smol is {}", fictionet_difftest::smol::VERSION);
    let kernels = match kernels(&args.kernel) {
        Ok(kernels) => kernels,
        Err(e) if args.linux && args.guest.is_some() => {
            eprintln!("difftest: --kernel: {e}");
            return ExitCode::FAILURE;
        }
        Err(_) => vec![args.kernel.clone()],
    };
    let newest = kernels.last().unwrap_or(&args.kernel).clone();
    // The parts but `dst` run on a plain guest unless told otherwise.
    let vm = |name: &str, second: Second, setup: Option<LinuxSetup>| {
        args.guest
            .as_ref()
            .filter(|_| args.linux)
            .map(|guest| VmConfig {
                kernel: newest.clone(),
                guest: guest.clone(),
                dir: args.out.join(name),
                second,
                setup,
            })
    };
    if args.linux && args.guest.is_none() {
        eprintln!("difftest: no --guest given: running the in-process pairings only");
    }
    // The one set of turns at the C stacks' libraries for every part.
    let turns = Turns::default();
    let judge = second_judge::PROGRAM.map(|program| {
        Judge::new(Setup {
            program: program.into(),
            out: args.out.join("second-judge"),
            without: Vec::new(),
            one_in: args.judge_one_in,
        })
    });
    let judged = judge
        .as_ref()
        .map_or_else(|| turns.clone(), |j| turns.judged(j.clone()));
    let options = Options {
        linux: vm("vm", Second::None, args.linux_setup.clone()),
        threads: args.threads,
        linux_jobs: args.linux_jobs.max(1),
        every_setting: args.every_setting,
        sim: args.sim,
        only: args.only.clone(),
        out: args.out.join("pcap"),
        seed: args.seed,
        seeds: args.seeds,
        tick_us: args.tick_us,
        one_frame_per_poll: args.one_frame_per_poll,
        parts: args.parts.clone(),
        turns: judged,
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
        cells.extend(netcases::run_all(
            &options,
            vm("vm-net", Second::UserNet, args.linux_setup.clone()).as_ref(),
        ));
    }
    let dst_vm = vm("vm-dst", Second::None, args.linux_setup.clone());
    let router_vm = vm("vm-router", Second::Card, None);
    let mut parts: Vec<(&str, Ran)> = Vec::new();
    if part("dst") {
        parts.push(("dst", run_dst(&args, kernels, dst_vm, &turns).into()));
    }
    if part("router") {
        parts.push(("router", run_router(&args, router_vm)));
    }
    if part("stations") {
        let linux = vm("vm-stations", Second::None, args.linux_setup.clone());
        parts.push(("stations", run_stations(&args, linux).into()));
    }
    if part("long") {
        parts.push(("long", run_long(&args).into()));
    }
    if part("http") {
        parts.push(("http", run_http(&args).into()));
    }
    if part("ssh") {
        parts.push(("ssh", run_ssh(&args).into()));
    }
    let has_scenarios = ["tcp", "probes", "send", "configs", "net"]
        .into_iter()
        .any(part);
    if has_scenarios {
        print!("{}", suite::render(&cells, started, args.verbose));
    }
    let mut judged = String::new();
    if let Some(report) = judge.and_then(|j| j.report()) {
        print!("{}", report.text);
        judged = format!("; {}", report.summary);
        parts.push(("second judge", report.ran));
    }
    if has_scenarios && !args.sim && options.linux.is_none() {
        parts.push(("scenarios", Ran::Not(NO_GUEST.into())));
    }
    let only = args.only.as_deref().unwrap_or_default();
    let is_named = !cells.is_empty()
        || part("router") && router::has_case(only)
        || part("ssh") && ssh::CASES.contains(&only);
    let only_flag = format!("--only {only}");
    if args.only.is_some() && !is_named {
        let why = format!("no case of {} has that name", options.parts.join(", "));
        parts.push((&only_flag, Ran::Not(why)));
    }
    let (line, is_passed) = suite::closing(&cells, &parts);
    let has_no_guest = args.linux && args.guest.is_none();
    if has_no_guest && args.sim && (has_scenarios || part("dst")) {
        let stacks = if part("dst") {
            dst::in_process_stacks()
        } else {
            suite::other_stacks(&cells)
        };
        let names: Vec<&str> = stacks
            .into_iter()
            .filter(|kind| *kind != Kind::Ours)
            .map(dst::stack_name)
            .collect();
        let whom = if names.is_empty() {
            "itself".into()
        } else {
            names.join(", ")
        };
        let what = "only the runs in one process were made";
        println!("{line}; {what}, against {whom} ({NO_GUEST}){judged}");
    } else {
        println!("{line}{judged}");
    }
    if is_passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
