//! `--part dst`: deterministic simulation testing of TCP/IP and UDP.
//!
//! Each seed generates a whole scenario: several TCP connections
//! opened at random simulated times (actively, passively, simultaneously,
//! to a closed port), scripts of application calls at times or on entering
//! a state (send, read pauses, read sizes, CLOSE, ABORT, every socket
//! setting, in any state including the handshake), IPv4 and IPv6, a link
//! with loss, duplication, jitter, holds, outages and MTU changes, SYN
//! options a middlebox strips from one side, forged RSTs, SYNs and ACKs,
//! replayed old segments, ICMP errors (unreachable, Packet Too Big, time
//! exceeded, parameter problem, source quench), and UDP datagrams of every
//! size and checksum, whole or in fragments (missing, duplicated,
//! overlapping, out of order, late, of odd length), to open and closed
//! ports, both ways, pings, whole or in fragments, with more data than
//! a packet holds, and packets that are not a connection's but name its
//! ports: ICMP errors of the other IP family and IPv4-mapped sources. Some
//! seeds also run a host alone that has a slow device and text for a closed
//! window, or datagrams for a route that goes.
//!
//! The seed runs on every in-process stack as the stack under test against
//! one peer the seed draws (Fictionet, smoltcp, or lwIP with the `lwip`
//! feature), and, for one seed in `--linux-every`, against Linux in the
//! guest. Every run is judged by [`judge()`]; differences between stacks on
//! the same seed are classified as one stack wrong (with the RFC section),
//! or as an allowed choice (the rule and its RFC section, in code). A
//! failing seed replays exactly with `--seed S --seeds 1`, and `--shrink`
//! reduces it to a minimal scenario, printed.

mod ack_numbers;
pub mod blame;
pub mod changes;
mod echo;
pub mod edge;
pub mod frames;
pub mod gaps;
pub mod judge;
mod neighbors;
pub(crate) mod peer_faults;
pub mod pings;
pub mod plan;
pub mod shut_window;
pub mod strays;
pub mod withdrawn_route;
pub mod world;

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fmt::Write as _;
use std::fs::File;
use std::io::{BufWriter, Write as _};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use judge::{Class, Finding, Judged, Level, Who, judge};
use plan::{DrawSettings, Net, Rng, Scenario, generate};

use crate::linux_setup::LinuxSetup;
use crate::monitor::FirstWindow;
use crate::scenarios::{peer_host, subject_host};
use crate::suite::{Kind, Turns};
use crate::vm::{Vm, VmConfig};

/// How the part runs.
#[allow(
    clippy::struct_excessive_bools,
    reason = "command-line switches, each its own flag"
)]
#[derive(Debug, Clone)]
pub struct DstOptions {
    /// The first seed.
    pub seed: u64,
    /// How many seeds.
    pub seeds: u64,
    /// These seeds instead of `seeds` from `seed`.
    pub seed_list: Vec<u64>,
    /// One seed in so many is drawn to run against Linux too (0: none).
    pub linux_every: u64,
    /// The plans the seeds are drawn from, instead of whole scenarios.
    pub plans: Option<changes::Plans>,
    /// The Linux guest, if Linux runs.
    pub linux: Option<VmConfig>,
    /// The kernels its seeds are dealt over.
    pub kernels: Vec<PathBuf>,
    /// Shrink each distinct finding's first seed.
    pub shrink: bool,
    /// Print each run's frames (for a replay of one seed).
    pub verbose: bool,
    /// Worker threads.
    pub threads: usize,
    /// Linux guests per stack under test, each in its own folder under
    /// the guest's `dir` (its sockets, initramfs and console log are
    /// there), the seeds dealt among them.
    pub linux_jobs: usize,
    /// A new guest for every Linux seed, so nothing a seed leaves in the
    /// guest (sockets still retransmitting, reassembly queues, route
    /// MTUs) reaches the next one.
    pub linux_fresh: bool,
    /// Which generator draws the seeds.
    pub draw: DrawSettings,
    /// The turns at the C stacks' libraries every host of the run takes.
    pub turns: Turns,
    /// For a replay of one seed: the shrink steps to take first.
    pub path: Vec<usize>,
    /// Runs of two other stacks only where they tell something about
    /// Fictionet: on a seed whose runs with Fictionet on an end have a
    /// finding (the others' runs then say whose it is).
    pub ours: bool,
    /// Where the list of the runs made goes (`dst-runs.tsv`).
    pub out: PathBuf,
}

impl DstOptions {
    /// The scenario of `seed`.
    #[must_use]
    pub fn scenario(&self, seed: u64) -> Scenario {
        match self.plans {
            Some(plans) => plans.draw(seed, self.linux_every),
            None => generate(seed, self.linux_every, &self.draw),
        }
    }

    /// The seeds asked for.
    fn seeds(&self) -> Vec<u64> {
        if self.seed_list.is_empty() {
            (self.seed..self.seed + self.seeds).collect()
        } else {
            self.seed_list.clone()
        }
    }
}

/// What the other end of a run is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PeerKind {
    /// An in-process stack.
    Sim(Kind),
    /// Linux in the guest.
    Linux,
}

/// The short name of an in-process stack.
#[must_use]
pub const fn stack_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Ours => "ours",
        Kind::Smol => "smol",
        #[cfg(feature = "lwip")]
        Kind::Lwip => "lwip",
        #[cfg(feature = "freertos")]
        Kind::Freertos => "freertos",
        #[cfg(feature = "gvisor")]
        Kind::Gvisor => "gvisor",
        #[cfg(feature = "rattle")]
        Kind::Rattle => "rattle",
        #[cfg(feature = "formal-tcpip")]
        Kind::Formal => "formal",
    }
}

const fn peer_name(p: PeerKind) -> &'static str {
    match p {
        PeerKind::Sim(k) => stack_name(k),
        PeerKind::Linux => "linux",
    }
}

/// A run: which stack under test against which peer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Pairing {
    /// The stack under test.
    pub subject: Kind,
    /// The peer.
    pub peer: PeerKind,
}

impl Pairing {
    /// `subject>peer`.
    #[must_use]
    pub fn name(self) -> String {
        format!("{}>{}", stack_name(self.subject), peer_name(self.peer))
    }
}

impl PartialOrd for Kind {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Kind {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        stack_name(*self).cmp(stack_name(*other))
    }
}

impl std::hash::Hash for Kind {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        stack_name(*self).hash(state);
    }
}

/// The stacks of this build that run in this process.
#[must_use]
pub fn in_process_stacks() -> Vec<Kind> {
    let all = vec![Kind::Ours, Kind::Smol];
    #[cfg(feature = "lwip")]
    let all = [all, vec![Kind::Lwip]].concat();
    #[cfg(feature = "gvisor")]
    let all = [all, vec![Kind::Gvisor]].concat();
    #[cfg(feature = "rattle")]
    let all = [all, vec![Kind::Rattle]].concat();
    #[cfg(feature = "formal-tcpip")]
    let all = [all, vec![Kind::Formal]].concat();
    #[cfg(feature = "freertos")]
    let all = [all, vec![Kind::Freertos]].concat();
    all
}

/// The in-process peer `DST_PEER` names (`ours`, `smol`, `lwip`, `gvisor`,
/// `rattle`, `formal`, `freertos`; a stack this build has), so one scenario
/// can be replayed against every peer.
///
/// # Panics
///
/// When `DST_PEER` names a stack this build does not have.
fn named_peer() -> Option<Kind> {
    let name = std::env::var("DST_PEER").ok()?;
    let named = in_process_stacks()
        .into_iter()
        .find(|k| stack_name(*k) == name);
    Some(named.unwrap_or_else(|| panic!("DST_PEER={name}: not a stack in this build")))
}

/// The in-process peer seed `seed` draws.
fn drawn_peer(seed: u64) -> Kind {
    let stacks = in_process_stacks();
    let mut r = Rng::new(seed ^ 0x7e57_ab1e);
    let weights: Vec<u64> = stacks
        .iter()
        .map(|k| match stack_name(*k) {
            "lwip" | "freertos" => 2,
            _ => 4,
        })
        .collect();
    stacks[r.weighted(&weights)]
}

/// Whether the stack cannot run the scenario: rattle-network a device MTU
/// under 1280 octets, the least it takes for IPv4 too (`rn_new` refuses
/// it), Formal-TCPIP one over 1500, the most it takes (`fsa_host_init_if`
/// refuses it), and `FreeRTOS-Plus-TCP` any but the 1500 it is built with.
fn sits_out(kind: Kind, scenario: &Scenario) -> bool {
    match stack_name(kind) {
        "rattle" => scenario.mtu < 1280,
        "formal" => scenario.mtu > 1500,
        "freertos" => scenario.mtu != 1500,
        _ => false,
    }
}

/// The in-process pairings of a scenario: every stack under test against
/// the peer `DST_PEER` names, or else the one its seed draws. None when the
/// named peer sits the scenario out.
#[must_use]
pub fn sim_pairings(scenario: &Scenario) -> Vec<Pairing> {
    let named = named_peer();
    let peer = match named.unwrap_or_else(|| drawn_peer(scenario.seed)) {
        peer if !sits_out(peer, scenario) => peer,
        _ if named.is_some() => return Vec::new(),
        _ => Kind::Smol,
    };
    in_process_stacks()
        .into_iter()
        // FreeRTOS-Plus-TCP is a peer alone: one host of it exists at a time
        // in a process, and every seed would wait for it.
        .filter(|s| stack_name(*s) != "freertos")
        // One lwIP host at a time in a process: never lwIP on both ends.
        .filter(|s| !(stack_name(*s) == "lwip" && stack_name(peer) == "lwip"))
        .filter(|s| !sits_out(*s, scenario))
        .map(|subject| Pairing {
            subject,
            peer: PeerKind::Sim(peer),
        })
        .collect()
}

/// What the runs of a part share: the turns at the C stacks' libraries.
#[derive(Debug, Clone, Default)]
pub struct Shared {
    /// The turns every host takes.
    pub turns: Turns,
}

/// Runs `go`; a panic becomes a finding against the stack whose call
/// panicked (each stack is [`blame::Named`]), or the harness's.
fn guarded(p: Pairing, go: impl FnOnce() -> (world::Outcome, Judged)) -> (world::Outcome, Judged) {
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(go));
    let payload = match caught {
        Ok(done) => return done,
        Err(payload) => payload,
    };
    let (stack, message) = match payload.downcast::<blame::StackPanic>() {
        Ok(named) => (named.stack, named.message),
        Err(payload) => ("harness", blame::message(payload.as_ref())),
    };
    let who = if stack == stack_name(p.subject) {
        Who::Subject
    } else if stack == peer_name(p.peer) {
        Who::Peer
    } else {
        Who::Either
    };
    let mut judged = Judged::default();
    judged.findings.push(Finding {
        rule: if stack == "harness" {
            "harness-panic"
        } else {
            "panic"
        },
        rfc: "",
        level: Level::Must,
        who,
        item: "run".into(),
        detail: format!("{stack} panicked: {message}"),
        first_window: None,
    });
    (world::Outcome::default(), judged)
}

/// Runs `scenario` on the in-process pairing `p`.
#[must_use]
pub fn run_sim(scenario: &Scenario, p: Pairing, shared: &Shared) -> (world::Outcome, Judged) {
    let PeerKind::Sim(peer_kind) = p.peer else {
        return (world::Outcome::default(), Judged::default());
    };
    guarded(p, || {
        let mut subject_config = subject_host(scenario.seed).on_link(usize::from(scenario.mtu));
        subject_config.tcp_sockets = scenario.tcp_sockets(false);
        subject_config.tcp = scenario.tcp(false);
        let mut subject = blame::Named::new(
            p.subject.make(&subject_config, &shared.turns),
            stack_name(p.subject),
        );
        let mut peer_config = peer_host(scenario.seed ^ 0x55).on_link(usize::from(scenario.mtu));
        peer_config.tcp_sockets = scenario.tcp_sockets(true);
        peer_config.tcp = scenario.tcp(true);
        let mut peer = world::SimPeer::new(Box::new(blame::Named::new(
            peer_kind.make(&peer_config, &shared.turns),
            stack_name(peer_kind),
        )));
        let out = world::run(scenario, &mut subject, &mut peer);
        let mut judged = judge(scenario, &out);
        let alone = || {
            blame::Named::new(
                p.subject.make(&subject_host(scenario.seed), &shared.turns),
                stack_name(p.subject),
            )
        };
        let shut = scenario.shut_window.as_ref();
        judged
            .findings
            .extend(shut.and_then(|shut| shut_window::judge(shut, &mut alone())));
        let route = scenario.withdrawn_route.as_ref();
        judged
            .findings
            .extend(route.and_then(|route| withdrawn_route::judge(route, &mut alone())));
        (out, judged)
    })
}

/// The kernel seed `seed` runs on, of `kernels`.
fn kernel_of(seed: u64, kernels: &[PathBuf]) -> Option<&Path> {
    let at = Rng::new(seed ^ 0x6b65_726e_656c).next() % kernels.len().max(1) as u64;
    kernels.get(at as usize).map(PathBuf::as_path)
}

/// How seed `seed` sets its guest up.
fn setup_of(seed: u64, config: &VmConfig) -> LinuxSetup {
    config
        .setup
        .clone()
        .unwrap_or_else(|| LinuxSetup::draw(seed))
}

/// The memory, IPv4 and IPv6, the guest's answer to `frags` (`v4=N,M
/// v6=N,M`: queues and their memory) gives its reassembly queues.
fn frag_memory(answer: Option<&str>) -> Option<(u64, u64)> {
    let memory = |family: &str| {
        answer?
            .split_whitespace()
            .find_map(|w| w.strip_prefix(family))
            .and_then(|v| v.split(',').nth(1)?.parse::<u64>().ok())
    };
    Some((memory("v4=")?, memory("v6=")?))
}

/// Whether the guest's answer to `frags` says it holds a reassembly queue;
/// no answer, or one that cannot be read, says it may.
fn holds_queues(answer: Option<&str>) -> bool {
    let Some(answer) = answer else { return true };
    let queues = |family: &str| {
        answer
            .split_whitespace()
            .find_map(|w| w.strip_prefix(family))
            .and_then(|v| v.split(',').next()?.parse::<u64>().ok())
    };
    !matches!((queues("v4="), queues("v6=")), (Some(0), Some(0)))
}

/// Whether the guest's answer to `ports` says it still holds a TCP socket on
/// a port the peer of `scenario` uses; no answer, or one that cannot be read,
/// says it may.
fn holds_a_port(answer: Option<&str>, scenario: &Scenario) -> bool {
    let Some(ports) =
        answer.and_then(|a| a.split_whitespace().find_map(|w| w.strip_prefix("ports=")))
    else {
        return true;
    };
    ports.split_terminator(',').any(|port| {
        port.parse().map_or(true, |p: u16| {
            scenario.conns.iter().any(|c| c.peer_port == p)
        })
    })
}

/// Runs `scenario` with `subject` against Linux in `vm`.
pub fn run_linux(
    scenario: &Scenario,
    subject: Kind,
    vm: &mut Vm,
    shared: &Shared,
) -> (world::Outcome, Judged) {
    let p = Pairing {
        subject,
        peer: PeerKind::Linux,
    };
    guarded(p, || {
        let mut config = subject_host(scenario.seed);
        config.tcp_sockets = scenario.tcp_sockets(false);
        config.tcp = scenario.tcp(false);
        let mut stack =
            blame::Named::new(subject.make(&config, &shared.turns), stack_name(subject));
        let mut peer = world::LinuxPeer::new(vm);
        let mut out = world::run(scenario, &mut stack, &mut peer);
        out.unknown = std::mem::take(&mut peer.unknown);
        out.syn_cookies = vm.setup.syn_cookies();
        out.peer_locked_mtu = vm.setup.number("route_mtu_lock", &out.unknown);
        out.peer_frag_memory = frag_memory(vm.run("frags", Duration::from_secs(5)).as_deref());
        let mut judged = judge(scenario, &out);
        if let Some(report) = vm.report() {
            judged.findings.push(judge::finding(
                KERNEL_REPORT,
                "",
                Level::Must,
                Who::Peer,
                "run".into(),
                report,
            ));
        }
        (out, judged)
    })
}

/// The rule of a fault that the guest's kernel reported of itself.
const KERNEL_REPORT: &str = "kernel-report";

/// What one run was: that it was made, and what it reached.
///
/// A seed count says nothing of a guest that never booted or a peer that
/// never answered; these lines do.
#[derive(Debug, Clone)]
pub struct Ran {
    /// The seed.
    pub seed: u64,
    /// The pairing.
    pub pairing: Pairing,
    /// How long it took (the guest's boot not counted).
    pub took: Duration,
    /// Frames the stack under test sent, and the peer.
    pub frames: (usize, usize),
    /// The scenario's connections, and those the stack under test had in a
    /// synchronized state.
    pub conns: (usize, usize),
    /// Octets the stack under test's applications read, and wrote.
    pub octets: (u64, u64),
    /// Per connection: the states the stack under test went through and how
    /// the connection ended.
    pub paths: Vec<String>,
    /// Why the run was not made at all.
    pub not_made: Option<String>,
    /// What it ran on, for a guest: its kernel and how it was set up.
    pub on: Option<(String, LinuxSetup)>,
    /// The words of the setup its kernel has no setting for.
    pub unknown: Vec<String>,
}

impl Ran {
    fn new(seed: u64, pairing: Pairing, took: Duration, out: &world::Outcome, j: &Judged) -> Self {
        let sent = |d| {
            out.events
                .iter()
                .filter(|e| e.sent && e.direction == d)
                .count()
        };
        let paths = out
            .subject
            .iter()
            .enumerate()
            .map(|(i, side)| {
                let states: Vec<String> =
                    side.states.iter().map(|(_, s)| format!("{s:?}")).collect();
                let class = j
                    .classes
                    .get(i)
                    .map_or_else(|| "unjudged".into(), |(c, _)| format!("{c:?}"));
                format!("{}:{class}", states.join(">"))
            })
            .collect();
        Self {
            seed,
            pairing,
            took,
            frames: (
                sent(crate::link::Direction::Out),
                sent(crate::link::Direction::In),
            ),
            conns: (
                out.subject.len(),
                out.subject.iter().filter(|s| s.synchronized()).count(),
            ),
            octets: (
                out.subject.iter().map(|s| s.rx).sum(),
                out.subject.iter().map(|s| s.tx).sum(),
            ),
            paths,
            not_made: j
                .findings
                .iter()
                .find(|f| matches!(f.rule, "peer-start" | "harness-panic"))
                .map(|f| f.detail.clone())
                .or_else(|| {
                    out.stalled.map(|(from, to)| {
                        format!("the machine stopped the run from {from} to {to} us")
                    })
                }),
            on: None,
            unknown: out.unknown.clone(),
        }
    }

    /// The run as made on the guest `vm`.
    fn on(mut self, vm: &Vm) -> Self {
        self.on = Some((vm.release().to_owned(), vm.setup.clone()));
        self
    }

    /// A run that could not be made.
    const fn not_made(seed: u64, pairing: Pairing, why: String) -> Self {
        Self {
            seed,
            pairing,
            took: Duration::ZERO,
            frames: (0, 0),
            conns: (0, 0),
            octets: (0, 0),
            paths: Vec::new(),
            not_made: Some(why),
            on: None,
            unknown: Vec::new(),
        }
    }

    /// The run as a line of `dst-runs.tsv`.
    fn line(&self) -> String {
        let mut paths = self.paths.clone();
        paths.sort_unstable();
        paths.dedup();
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            self.seed,
            self.pairing.name(),
            self.took.as_millis(),
            self.frames.0,
            self.frames.1,
            self.conns.0,
            self.conns.1,
            self.octets.0,
            self.octets.1,
            self.not_made
                .as_deref()
                .unwrap_or("made")
                .replace(char::is_whitespace, " "),
            self.on
                .as_ref()
                .map_or_else(|| "-".to_owned(), |(release, _)| release.clone()),
            self.on
                .as_ref()
                .map_or_else(|| "-".to_owned(), |(_, setup)| setup.to_string()),
            paths.join(" "),
        )
    }
}

/// The first line of `dst-runs.tsv`.
const RAN_HEAD: &str = "seed\tpairing\tms\tframes-sent\tframes-from-peer\tconns\tsynchronized\toctets-read\toctets-written\tmade\tkernel\tsetup\tpaths\n";

/// The runs made of one pairing.
#[derive(Debug, Default)]
struct Totals {
    asked: u64,
    made: u64,
    took: Duration,
    silent_peer: u64,
    conns: (usize, usize),
    paths: std::collections::BTreeSet<String>,
}

/// The runs made on one kernel.
#[derive(Debug, Default)]
struct OnKernel {
    asked: u64,
    made: u64,
    plain: u64,
    frames: (usize, usize),
    octets: (u64, u64),
    unknown: std::collections::BTreeSet<String>,
}

/// The runs of the part: each is a line of `dst-runs.tsv` as soon as it is
/// over, and only totals stay in memory.
#[derive(Debug, Default)]
pub struct RunLog {
    file: Option<BufWriter<File>>,
    /// Why the file could not be written.
    error: Option<String>,
    by: BTreeMap<String, Totals>,
    kernels: BTreeMap<String, OnKernel>,
    not_made: Vec<Ran>,
    slowest: Vec<Ran>,
}

impl RunLog {
    /// A log that writes `dst-runs.tsv` in `dir`.
    fn create(dir: &Path) -> Self {
        let path = dir.join("dst-runs.tsv");
        let made = std::fs::create_dir_all(dir)
            .and_then(|()| File::create(&path))
            .and_then(|mut f| f.write_all(RAN_HEAD.as_bytes()).map(|()| f));
        match made {
            Ok(f) => Self {
                file: Some(BufWriter::new(f)),
                ..Self::default()
            },
            Err(e) => Self {
                error: Some(format!("cannot write {}: {e}", path.display())),
                ..Self::default()
            },
        }
    }

    fn add(&mut self, ran: Ran) {
        if let Some(f) = &mut self.file
            && let Err(e) = f.write_all(ran.line().as_bytes())
        {
            self.error = Some(format!("cannot write dst-runs.tsv: {e}"));
            self.file = None;
        }
        if let Some((release, setup)) = &ran.on {
            let k = self.kernels.entry(release.clone()).or_default();
            k.asked += 1;
            k.made += u64::from(ran.not_made.is_none());
            k.plain += u64::from(setup.is_empty());
            k.frames.0 += ran.frames.0;
            k.frames.1 += ran.frames.1;
            k.octets.0 += ran.octets.0;
            k.octets.1 += ran.octets.1;
            k.unknown.extend(ran.unknown.iter().cloned());
        }
        let t = self.by.entry(ran.pairing.name()).or_default();
        t.asked += 1;
        if ran.not_made.is_some() {
            self.not_made.push(ran);
            return;
        }
        t.made += 1;
        t.took += ran.took;
        t.silent_peer += u64::from(ran.frames.1 == 0);
        t.conns.0 += ran.conns.0;
        t.conns.1 += ran.conns.1;
        for path in &ran.paths {
            if !t.paths.contains(path) {
                t.paths.insert(path.clone());
            }
        }
        let at = self.slowest.partition_point(|r| r.took >= ran.took);
        self.slowest.insert(at, ran);
        self.slowest.truncate(5);
    }

    /// The lines that say what was run and what it cost; ends the file.
    fn render(&mut self, boots: (u64, Duration)) -> String {
        if let Some(mut f) = self.file.take()
            && let Err(e) = f.flush()
        {
            self.error = Some(format!("cannot write dst-runs.tsv: {e}"));
        }
        let mut t = String::new();
        if let Some(e) = &self.error {
            let _ = writeln!(t, "NOT WRITTEN: {e}");
        }
        for (name, n) in &self.by {
            let _ = writeln!(
                t,
                "  {name:<12} made {:>8} of {}, {:.1} s; {} without a frame from the peer; connections {}, synchronized {}; {} paths",
                n.made,
                n.asked,
                n.took.as_secs_f64(),
                n.silent_peer,
                n.conns.0,
                n.conns.1,
                n.paths.len(),
            );
        }
        for (release, k) in &self.kernels {
            let _ = writeln!(
                t,
                "  guest {release}: made {} of {}, {} on the kernel as it starts; {} frames to it, {} from it; {} octets read, {} written",
                k.made, k.asked, k.plain, k.frames.0, k.frames.1, k.octets.0, k.octets.1,
            );
            if !k.unknown.is_empty() {
                let words: Vec<&str> = k.unknown.iter().map(String::as_str).collect();
                let _ = writeln!(t, "    it does not know {}", words.join(", "));
            }
        }
        if boots.0 > 0 {
            let _ = writeln!(
                t,
                "  guests booted {}, {:.2} s each",
                boots.0,
                boots.1.as_secs_f64() / boots.0 as f64
            );
        }
        self.not_made.sort_unstable_by_key(|r| (r.seed, r.pairing));
        for r in &self.not_made {
            let _ = writeln!(
                t,
                "NOT RUN seed {} {}: {}",
                r.seed,
                r.pairing.name(),
                r.not_made.as_deref().unwrap_or_default()
            );
        }
        for r in &self.slowest {
            let _ = writeln!(
                t,
                "  slowest: seed {} {} {:.1} s, {} frames",
                r.seed,
                r.pairing.name(),
                r.took.as_secs_f64(),
                r.frames.0 + r.frames.1
            );
        }
        t
    }
}

/// How a difference or failure is classified.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Verdict {
    /// The stack named is wrong.
    Wrong,
    /// Every stack under test fails the same way against one peer: the
    /// peer is wrong, unless the oracle is.
    EveryoneFails,
    /// The stacks differ in a way the RFC allows.
    Allowed,
    /// A run too slow to end: which end stalls it is read off the frames.
    Slow,
    /// A run the harness stopped at a cap and did not judge.
    Stopped,
}

/// One classified result.
#[derive(Debug, Clone)]
pub struct Classified {
    /// The stack it is about.
    pub stack: &'static str,
    /// The verdict.
    pub verdict: Verdict,
    /// The rule.
    pub rule: String,
    /// Its RFC section.
    pub rfc: String,
    /// MUST or SHOULD.
    pub level: Level,
    /// The pairing it showed on.
    pub pairing: String,
    /// The item and what happened.
    pub detail: String,
}

const fn stack_of_peer(p: PeerKind) -> &'static str {
    peer_name(p)
}

/// Whether what a peer broke on item `broke` may be why item `failed` did:
/// the same connection or datagram, or a rule of the wire (which names no
/// connection) for a connection. What it broke on one connection is no
/// reason for a lost datagram, or for another connection's end. DST
/// 1450800000139 (smol>linux): Linux skipped an urgent octet on a
/// connection, and the datagram smoltcp never sent was called Linux's.
fn may_explain(broke: &str, failed: &str) -> bool {
    broke == failed || broke == "wire" && !failed.starts_with("udp")
}

/// The rules a peer breaks between its TCP and its application: octets it
/// acknowledged that were not read as sent. They explain octets missing at
/// the end of a connection whose every octet went both ways
/// ([`Judged::took`]), and nothing else: not a hang, nor octets or a FIN
/// the stack under test never got across.
const READING: [&str; 3] = ["octets-read", "urgent-octets-lost", "acknowledged-not-read"];

/// The peer's MUST failures of the run that can have done `f` (not how much
/// it sent at first, which ends nothing): on its item ([`may_explain`]), and
/// those between its TCP and its application only where [`READING`] allows.
fn peer_must<'a>(j: &'a Judged, f: &Finding) -> Vec<&'a str> {
    j.findings
        .iter()
        .filter(|g| {
            g.who == Who::Peer
                && g.level == Level::Must
                && may_explain(&g.item, &f.item)
                && (!READING.contains(&g.rule)
                    || f.rule == "incomplete" && j.took.contains(&f.item))
                && !g.rule.starts_with("initial-window")
        })
        .map(|g| g.rule)
        .collect()
}

/// Classifies the runs of one seed.
#[must_use]
#[allow(
    clippy::too_many_lines,
    reason = "the three kinds of difference, in order"
)]
pub fn classify(scenario: &Scenario, runs: &[(Pairing, Judged)]) -> Vec<Classified> {
    let mut found = Vec::new();
    // Any finding the run cannot attribute, on the same item, counts as
    // the same failure (a hang on one stack is an incomplete run on another),
    // but not one the peer explains there: that stack did not fail.
    let failed = |j: &Judged, f: &Finding| {
        j.findings.iter().any(|g| {
            g.who == Who::Either
                && g.item == f.item
                && g.rule != "slow"
                && peer_must(j, g).is_empty()
        })
    };
    for (p, j) in runs {
        for f in &j.findings {
            let peer_must = peer_must(j, f);
            let mut detail = format!("{}: {}", f.item, f.detail);
            // RFC 6928 (Experimental) lets the initial window be up to 10
            // segments, Linux's default, and recommends keeping it after one
            // SYN or SYN,ACK sent again: Linux cuts it to one segment only
            // after more than one (tcp_init_transfer). An allowed choice for
            // a stack that starts at Linux's window, on either end.
            let sender = match f.who {
                Who::Peer => Some((p.peer, stack_of_peer(p.peer))),
                Who::Subject => Some((PeerKind::Sim(p.subject), stack_name(p.subject))),
                Who::Either => None,
            };
            if let Some((kind, stack)) = sender
                && let Some(sent) = f.first_window
                && let Some(rfc) = ten_to_start(kind, f.rule, sent)
            {
                found.push(Classified {
                    stack,
                    verdict: Verdict::Allowed,
                    rule: format!("{}-iw10", f.rule),
                    rfc: rfc.into(),
                    level: f.level,
                    pairing: p.name(),
                    detail: format!("{}: {}", f.item, f.detail),
                });
                continue;
            }
            // Past `cwnd-growth-octets`, the bound of this slow start, it is
            // a finding of its own.
            if f.rule == "cwnd-growth" && f.who == Who::Subject && p.subject == Kind::Ours {
                found.push(Classified {
                    stack: stack_name(p.subject),
                    verdict: Verdict::Allowed,
                    rule: format!("{}-by-octets", f.rule),
                    rfc: "rfc/tcp/DEVIATIONS.md, \"Slow start grows by all that an ACK acknowledges\"".into(),
                    level: f.level,
                    pairing: p.name(),
                    detail: format!("{}: {}", f.item, f.detail),
                });
                continue;
            }
            // RFC 9293 3.10.7.4's update rule left the window shut where
            // Linux's takes it (`peer_faults::held_back`): allowed, counted
            // and shown apart, so that no other hold hides behind it.
            if matches!(
                f.rule,
                "held-back-rfc-window" | "smaller-rfc-window" | "smaller-rfc-window-subject"
            ) {
                found.push(Classified {
                    stack: if f.rule == "smaller-rfc-window-subject" {
                        stack_name(p.subject)
                    } else {
                        stack_of_peer(p.peer)
                    },
                    verdict: Verdict::Allowed,
                    rule: f.rule.into(),
                    rfc: f.rfc.into(),
                    level: f.level,
                    pairing: p.name(),
                    detail,
                });
                continue;
            }
            // A rule of congestion control broken by a build with none
            // (smoltcp's, `Kind::congestion_control`): not applicable, as
            // the suite has it (`suite::applicable`).
            let uncontrolled = match f.who {
                Who::Subject => !p.subject.congestion_control(),
                Who::Peer => matches!(p.peer, PeerKind::Sim(k) if !k.congestion_control()),
                Who::Either => false,
            };
            if uncontrolled && crate::suite::congestion_rule(f.rule) {
                found.push(Classified {
                    stack: if f.who == Who::Subject {
                        stack_name(p.subject)
                    } else {
                        stack_of_peer(p.peer)
                    },
                    verdict: Verdict::Allowed,
                    rule: format!("{}-not-applicable", f.rule),
                    rfc: "not applicable: this build has no congestion control".into(),
                    level: f.level,
                    pairing: p.name(),
                    detail,
                });
                continue;
            }
            let (stack, verdict) = match f.who {
                Who::Either if f.rule == "slow" => (stack_name(p.subject), Verdict::Slow),
                Who::Either if f.rule == judge::STOPPED => {
                    (stack_name(p.subject), Verdict::Stopped)
                }
                Who::Subject => (stack_name(p.subject), Verdict::Wrong),
                Who::Peer => (stack_of_peer(p.peer), Verdict::Wrong),
                Who::Either if !peer_must.is_empty() => {
                    let _ = write!(detail, " (after the peer broke {})", peer_must.join(", "));
                    (stack_of_peer(p.peer), Verdict::Wrong)
                }
                Who::Either => {
                    let others: Vec<&Judged> = runs
                        .iter()
                        .filter(|(q, _)| q.peer == p.peer && q.subject != p.subject)
                        .map(|(_, k)| k)
                        .collect();
                    if others.is_empty() {
                        (stack_name(p.subject), Verdict::EveryoneFails)
                    } else if others.iter().all(|k| failed(k, f)) {
                        (stack_of_peer(p.peer), Verdict::EveryoneFails)
                    } else {
                        (stack_name(p.subject), Verdict::Wrong)
                    }
                }
            };
            // An EveryoneFails is reported once per seed, on one pairing.
            if verdict == Verdict::EveryoneFails
                && found.iter().any(|c: &Classified| {
                    c.verdict == Verdict::EveryoneFails && c.rule == f.rule && c.stack == stack
                })
            {
                continue;
            }
            found.push(Classified {
                stack,
                verdict,
                rule: f.rule.to_owned(),
                rfc: f.rfc.to_owned(),
                level: f.level,
                pairing: p.name(),
                detail,
            });
        }
    }
    // Connections that end differently on different stacks under test
    // against the same peer, where no run failed a check on it: allowed by
    // the spoilers the scenario has there.
    for (i, _) in scenario.conns.iter().enumerate() {
        let item = format!("conn {i}");
        let mut by_peer: BTreeMap<PeerKind, Vec<(Pairing, Class, &Judged)>> = BTreeMap::new();
        for (p, j) in runs {
            if let Some((class, _)) = j.classes.get(i) {
                by_peer.entry(p.peer).or_default().push((*p, *class, j));
            }
        }
        for rows in by_peer.values() {
            let clean = rows
                .iter()
                .all(|(_, _, j)| !j.findings.iter().any(|f| f.item == item));
            let first = rows.first().map(|r| r.1);
            if clean && rows.iter().any(|r| Some(r.1) != first) {
                let mut all: Vec<(&str, &str)> = rows
                    .iter()
                    .flat_map(|r| r.2.classes[i].1.iter().copied())
                    .collect();
                all.sort_unstable();
                all.dedup();
                let spoilers = all.iter().map(|(r, _)| *r).collect::<Vec<_>>().join("+");
                let rfc = all.iter().map(|(_, f)| *f).collect::<Vec<_>>().join("; ");
                found.push(Classified {
                    stack: "all",
                    verdict: Verdict::Allowed,
                    rule: format!("ends-differ-under:{spoilers}"),
                    rfc,
                    level: Level::Must,
                    pairing: rows
                        .iter()
                        .map(|(p, c, _)| format!("{}={c:?}", p.name()))
                        .collect::<Vec<_>>()
                        .join(" "),
                    detail: item.clone(),
                });
            }
        }
    }
    // Inbound UDP: differences where the RFC allows either.
    for (i, u) in scenario.udp.iter().enumerate() {
        if let judge::Expect::Either(rule, rfc) = judge::expect(*u) {
            let counts: Vec<(String, u64)> = runs
                .iter()
                .filter_map(|(p, j)| j.delivered.get(i).map(|d| (p.name(), *d)))
                .collect();
            if counts
                .iter()
                .any(|(_, d)| Some(d) != counts.first().map(|c| &c.1))
            {
                found.push(Classified {
                    stack: "all",
                    verdict: Verdict::Allowed,
                    rule: rule.to_owned(),
                    rfc: rfc.to_owned(),
                    level: Level::Must,
                    pairing: counts
                        .iter()
                        .map(|(n, d)| format!("{n}={d}"))
                        .collect::<Vec<_>>()
                        .join(" "),
                    detail: format!("udp {i}: delivered counts differ"),
                });
            }
        }
    }
    found
}

/// Whether the stack starts at Linux's initial window of 10 segments and
/// keeps it after one SYN sent again: Linux, and gVisor (`InitialCwnd` 10 in
/// tcp/snd.go, never cut after a SYN sent again). rattle-network starts there
/// too (`initial` in tcp/src/congestion.rt), and after a SYN sent again at one
/// SMSS of octets, in however many segments. Formal-TCPIP starts at 4 segments
/// (`cwnd` in `fsa_tcp.c`), which RFC 6928 allows.
const fn linux_initial_window(p: PeerKind) -> bool {
    match p {
        PeerKind::Linux => true,
        #[cfg(feature = "gvisor")]
        PeerKind::Sim(Kind::Gvisor) => true,
        #[cfg(feature = "rattle")]
        PeerKind::Sim(Kind::Rattle) => true,
        #[cfg(feature = "formal-tcpip")]
        PeerKind::Sim(Kind::Formal) => true,
        PeerKind::Sim(_) => false,
    }
}

/// Whether a first window that broke `rule` is one Linux sends: at most
/// 10 segments and 10 full-sized segments' octets (RFC 6928 2), and for the
/// lost-SYN rule after exactly one SYN sent again (Linux cuts to one
/// segment after more than one).
const fn within_linux_window(rule: &str, sent: FirstWindow) -> bool {
    let window = sent.segments <= 10 && sent.octets <= 10 * 1460;
    match rule.as_bytes() {
        b"initial-window" | b"initial-window-segments" => window,
        b"initial-window-syn-lost" => window && sent.syn_resends == 1,
        _ => false,
    }
}

/// Whether the harness's own route setting `initcwnd` gave the guest the
/// first window `sent` that broke `rule` (`ip route ... initcwnd`; Linux's
/// `tcp_init_cwnd` takes the route's `RTAX_INITCWND`): the harness's choice,
/// not the guest's fault (300002910187: Linux 6.6 with `initcwnd=40`, 40
/// segments of 36 octets).
fn set_by_setup(f: &Finding, setup: &LinuxSetup) -> bool {
    let initcwnd = setup.get("initcwnd").and_then(|v| v.parse::<u64>().ok());
    f.who == Who::Peer
        && matches!(f.rule, "initial-window" | "initial-window-segments")
        && f.first_window
            .zip(initcwnd)
            .is_some_and(|(sent, n)| sent.segments <= n || sent.octets <= n * 1460)
}

/// What allows `kind` the first window `sent` that broke `rule`, if anything
/// does: Linux's window for a stack that has it, and Fictionet's own.
fn ten_to_start(kind: PeerKind, rule: &str, sent: FirstWindow) -> Option<&'static str> {
    if linux_initial_window(kind) && within_linux_window(rule, sent) {
        return Some(
            "RFC 6928 2 (IW up to 10 segments, kept after one SYN sent again; Linux's initcwnd)",
        );
    }
    matches!(kind, PeerKind::Sim(k) if k.starts_with_ten(rule, sent))
        .then_some("rfc/tcp/DEVIATIONS.md, \"The initial window is ten segments\"")
}

/// Turns what [`set_by_setup`] says of the findings into notes.
fn take_set_by_setup(j: &mut Judged, setup: &LinuxSetup) {
    let (set, left) = std::mem::take(&mut j.findings)
        .into_iter()
        .partition(|f| set_by_setup(f, setup));
    j.findings = left;
    let set: Vec<Finding> = set;
    if !set.is_empty() {
        j.notes.push("initial-window-by-initcwnd");
    }
}

/// A distinct finding over every seed.
#[derive(Debug, Clone)]
pub struct Distinct {
    /// Its first instance.
    pub first: Classified,
    /// The seed it first showed on.
    pub seed: u64,
    /// How many seeds showed it.
    pub seeds: u64,
    /// The first of them (at most 40).
    pub seed_list: Vec<u64>,
    /// The scenario shrunk.
    pub shrunk: Option<String>,
}

type Key = (&'static str, Verdict, String);

fn key(c: &Classified) -> Key {
    (c.stack, c.verdict, c.rule.clone())
}

/// What a whole run of the part gave.
#[derive(Debug, Default)]
pub struct Summary {
    /// Runs per pairing name.
    pub runs: BTreeMap<String, u64>,
    /// Runs with a finding about Fictionet, per pairing name.
    pub ours_failed: BTreeMap<String, u64>,
    /// Distinct findings.
    pub distinct: BTreeMap<Key, Distinct>,
    /// Seeds run in-process, and against Linux.
    pub seeds: (u64, u64),
    /// Seeds rattle-network sat out (an MTU under 1280 octets).
    pub rattle_skipped: u64,
    /// Seeds Formal-TCPIP sat out (an MTU over 1500 octets).
    pub formal_skipped: u64,
    /// Seeds FreeRTOS-Plus-TCP sat out (an MTU other than 1500 octets).
    pub freertos_skipped: u64,
    /// Every run.
    pub log: RunLog,
    /// What the plans reached, counted.
    pub reached: BTreeMap<String, u64>,
    /// Each finding of each run with ours on an end, a line each: the
    /// grouped findings name the first run only.
    pub each: Vec<String>,
    /// Guests booted, and how long their boots took together.
    pub boots: (u64, Duration),
}

impl Summary {
    /// Whether Fictionet passed and every run asked for was made.
    fn passed(&self) -> bool {
        !self
            .distinct
            .values()
            .any(|d| d.first.stack == "ours" && d.first.verdict == Verdict::Wrong)
            && self.log.not_made.is_empty()
    }

    fn add(&mut self, seed: u64, runs: &[(Pairing, Judged)], classified: Vec<Classified>) {
        for (p, j) in runs {
            *self.runs.entry(p.name()).or_default() += 1;
            for (what, n) in &j.reached {
                let what = format!("{}: {what}", p.name());
                *self.reached.entry(what).or_default() += n;
            }
        }
        let ours: std::collections::BTreeSet<String> = classified
            .iter()
            .filter(|c| c.stack == "ours" && matches!(c.verdict, Verdict::Wrong))
            .map(|c| c.pairing.clone())
            .collect();
        for p in ours {
            *self.ours_failed.entry(p).or_default() += 1;
        }
        let mut counted: Vec<Key> = Vec::new();
        for c in classified {
            if c.verdict != Verdict::Allowed && c.pairing.split('>').any(|end| end == "ours") {
                self.each.push(each_line(seed, &c));
            }
            let k = key(&c);
            if counted.contains(&k) {
                continue;
            }
            counted.push(k.clone());
            // Seeds finish in any order across the worker threads: the
            // lowest seed is the first, and the list keeps the lowest 40,
            // so the output does not depend on which thread was faster.
            match self.distinct.entry(k) {
                Entry::Occupied(mut found) => {
                    let d = found.get_mut();
                    d.seeds += 1;
                    let at = d.seed_list.partition_point(|s| *s < seed);
                    if at < 40 {
                        d.seed_list.insert(at, seed);
                        d.seed_list.truncate(40);
                    }
                    if seed < d.seed {
                        d.seed = seed;
                        d.first = c;
                    }
                }
                Entry::Vacant(new) => {
                    new.insert(Distinct {
                        first: c,
                        seed,
                        seeds: 1,
                        seed_list: vec![seed],
                        shrunk: None,
                    });
                }
            }
        }
    }
}

/// The runs of a seed, judged.
type Runs = Vec<(Pairing, Judged)>;

/// A finding of one run on a line, its detail cut.
fn each_line(seed: u64, c: &Classified) -> String {
    let verdict = match c.verdict {
        Verdict::Wrong => "wrong",
        Verdict::EveryoneFails => "every-stack-fails-against",
        Verdict::Allowed => "allowed",
        Verdict::Slow => "slow",
        Verdict::Stopped => "stopped",
    };
    let detail: String = c.detail.chars().take(160).collect();
    format!(
        "EACH {seed} {} {} {verdict} {}: {detail}",
        c.pairing, c.stack, c.rule
    )
}

/// Runs the in-process pairings of the scenario; with `ours`, those with
/// Fictionet on an end, and the others only when one of those has a finding
/// ([`DstOptions::ours`]).
fn all_sim(scenario: &Scenario, ours: bool, shared: &Shared) -> (Runs, Vec<Ran>) {
    let has_ours =
        |p: &Pairing| !ours || p.subject == Kind::Ours || p.peer == PeerKind::Sim(Kind::Ours);
    let (with, without): (Vec<Pairing>, Vec<Pairing>) =
        sim_pairings(scenario).into_iter().partition(has_ours);
    let (mut runs, mut ran) = sim_of(scenario, with, shared);
    let about_ours = |(p, j): &(Pairing, Judged)| {
        j.findings.iter().any(|f| match f.who {
            Who::Subject => p.subject == Kind::Ours,
            Who::Peer => p.peer == PeerKind::Sim(Kind::Ours),
            Who::Either => true,
        })
    };
    if runs.iter().any(about_ours) {
        let (more, more_ran) = sim_of(scenario, without, shared);
        runs.extend(more);
        ran.extend(more_ran);
    }
    (runs, ran)
}

fn sim_of(scenario: &Scenario, pairings: Vec<Pairing>, shared: &Shared) -> (Runs, Vec<Ran>) {
    pairings
        .into_iter()
        .map(|p| {
            let started = Instant::now();
            let (out, judged) = run_sim(scenario, p, shared);
            let ran = Ran::new(scenario.seed, p, started.elapsed(), &out, &judged);
            ((p, judged), ran)
        })
        .unzip()
}

fn reproduces(scenario: &Scenario, k: &Key, shared: &Shared) -> bool {
    let (runs, _) = all_sim(scenario, false, shared);
    classify(scenario, &runs).iter().any(|c| key(c) == *k)
}

/// The candidates one step smaller than `s`.
#[allow(
    clippy::too_many_lines,
    reason = "one candidate kind after another, in the order shrinking tries them"
)]
fn smaller(s: &Scenario) -> Vec<Scenario> {
    let mut out = Vec::new();
    for i in 0..s.conns.len() {
        let mut t = s.clone();
        t.conns.remove(i);
        t.events.retain_mut(|e| match &mut e.net {
            Net::Icmp(k, ..) | Net::Forge(k, ..) => {
                if *k == i {
                    false
                } else {
                    if *k > i {
                        *k -= 1;
                    }
                    true
                }
            }
            _ => true,
        });
        t.strays.retain(|x| x.conn != i);
        for x in &mut t.strays {
            x.conn -= usize::from(x.conn > i);
        }
        out.push(t);
    }
    for i in 0..s.strays.len() {
        let mut t = s.clone();
        t.strays.remove(i);
        out.push(t);
    }
    for i in 0..s.udp.len() {
        let mut t = s.clone();
        t.udp.remove(i);
        out.push(t);
    }
    for i in 0..s.pings.len() {
        let mut t = s.clone();
        t.pings.remove(i);
        out.push(t);
    }
    for i in 0..s.events.len() {
        let mut t = s.clone();
        t.events.remove(i);
        out.push(t);
    }
    for (i, c) in s.conns.iter().enumerate() {
        for a in 0..c.actions.len() {
            let mut t = s.clone();
            t.conns[i].actions.remove(a);
            out.push(t);
        }
    }
    let chaos = s.chaos;
    for f in 0..5 {
        let mut t = s.clone();
        match f {
            0 => t.chaos.loss_ppm = 0,
            1 => t.chaos.dup_ppm = 0,
            2 => t.chaos.hold_ppm = 0,
            3 => t.chaos.jitter_us = 0,
            _ => t.chaos.delay_us = t.chaos.delay_us.min(200),
        }
        if t.chaos != chaos {
            out.push(t);
        }
    }
    for (i, c) in s.conns.iter().enumerate() {
        if c.strip.is_some() {
            let mut t = s.clone();
            t.conns[i].strip = None;
            out.push(t);
        }
        if c.peer.mode != crate::app::Mode::Sink {
            let mut t = s.clone();
            t.conns[i].peer.mode = crate::app::Mode::Sink;
            out.push(t);
        }
        let shrunk_mode = match c.peer.mode {
            crate::app::Mode::Source(n) if n > 1 => Some(crate::app::Mode::Source(n / 2)),
            crate::app::Mode::Duplex(n) if n > 1 => Some(crate::app::Mode::Duplex(n / 2)),
            crate::app::Mode::Trickle(n, w) if n > 1 => Some(crate::app::Mode::Trickle(n / 2, w)),
            _ => None,
        };
        if let Some(m) = shrunk_mode {
            let mut t = s.clone();
            t.conns[i].peer.mode = m;
            out.push(t);
        }
        for (a, act) in c.actions.iter().enumerate() {
            if let plan::Act::Send(n) = act.act
                && n > 1
            {
                let mut t = s.clone();
                t.conns[i].actions[a].act = plan::Act::Send(n / 2);
                out.push(t);
            }
        }
        // The socket's options to the defaults, its buffers kept: they are
        // its host's (`plan::generate`), shrunk below for every socket.
        let default = crate::stack::TcpOptions {
            rx_bytes: c.tcp.rx_bytes,
            tx_bytes: c.tcp.tx_bytes,
            ..crate::stack::TcpOptions::default()
        };
        if format!("{:?}", c.tcp) != format!("{default:?}") {
            let mut t = s.clone();
            t.conns[i].tcp = default;
            out.push(t);
        }
        if c.open_at > 0 {
            let mut t = s.clone();
            let shift = t.conns[i].open_at;
            t.conns[i].open_at = 0;
            t.conns[i].peer_at = (t.conns[i].peer_at - shift).max(0);
            out.push(t);
        }
    }
    // The stack under test's host to the default buffers, on every socket.
    let default = crate::stack::TcpOptions::default();
    if s.conns
        .iter()
        .any(|c| (c.tcp.rx_bytes, c.tcp.tx_bytes) != (default.rx_bytes, default.tx_bytes))
    {
        let mut t = s.clone();
        for c in &mut t.conns {
            c.tcp.rx_bytes = default.rx_bytes;
            c.tcp.tx_bytes = default.tx_bytes;
        }
        out.push(t);
    }
    out
}

/// Shrinks `scenario` while it still shows `k`; gives the smallest found
/// and the path to it (the index in [`smaller`] taken at each step, which
/// `--path` replays).
fn shrink(scenario: &Scenario, k: &Key, budget: usize, shared: &Shared) -> (Scenario, Vec<usize>) {
    let mut best = scenario.clone();
    let mut path = Vec::new();
    let mut tries = 0;
    'outer: loop {
        for (i, t) in smaller(&best).into_iter().enumerate() {
            if tries >= budget {
                break 'outer;
            }
            tries += 1;
            if reproduces(&t, k, shared) {
                best = t;
                path.push(i);
                continue 'outer;
            }
        }
        break;
    }
    (best, path)
}

/// The scenario `s` after the shrink steps `path`.
#[must_use]
pub fn scenario_at(mut s: Scenario, path: &[usize]) -> Scenario {
    for i in path {
        let Some(t) = smaller(&s).into_iter().nth(*i) else {
            break;
        };
        s = t;
    }
    s
}

fn print_run(out: &world::Outcome, j: &Judged, p: Pairing) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "--- {} ---", p.name());
    for (i, side) in out.subject.iter().enumerate() {
        let _ = writeln!(
            s,
            "  conn {i}: tx {} want {} rx {} fin {} bad {:?} closed in {:?} aborted in {:?} done at {:?}; peer {:?} ended {}; states {:?}",
            side.tx,
            side.want,
            side.rx,
            side.fin,
            side.bad,
            side.closed_in,
            side.aborted_in,
            side.done_at,
            out.peer.get(i).cloned().flatten(),
            out.peer_ended.get(i).copied().unwrap_or(false),
            side.states
        );
        if let Some((c, sp)) = j.classes.get(i) {
            let _ = writeln!(s, "    {c:?} spoilers {sp:?}");
        }
        if let Some(e) = out.edge.get(i)
            && (e.mss_written > 0
                || e.urgent_marks != [0, 0]
                || e.shift != [(None, None); 2]
                || !e.renege_dropped.is_empty()
                || e.time_wait_syn.is_some()
                || !e.flood.is_empty()
                || e.carried != (0, 0))
        {
            let _ = writeln!(s, "    round 11/12 middlebox {e:?}");
        }
    }
    if !j.notes.is_empty() {
        let _ = writeln!(s, "  notes {:?}", j.notes);
    }
    if let Ok(pat) = std::env::var("DST_DEBUG_DELIVERED") {
        for e in &out.events {
            if let Some(f) = crate::wire::parse(&e.frame) {
                let line = crate::wire::summary(&f);
                if line.contains(&pat) {
                    let _ = writeln!(
                        s,
                        "  DBG {} {:?} sent={} {line}",
                        e.time_us, e.direction, e.sent
                    );
                }
            }
        }
    }
    for (i, u) in out.udp.iter().enumerate() {
        let _ = writeln!(
            s,
            "  udp {i}: got {} (linux {:?}) refused {:?} port-unreachable {}",
            u.got.len(),
            u.linux_count,
            u.refused,
            u.port_unreachable
        );
    }
    for f in &j.findings {
        let _ = writeln!(
            s,
            "  FINDING {:?} {} [{}] {}: {}",
            f.who, f.rule, f.rfc, f.item, f.detail
        );
    }
    s
}

fn print_frames(out: &world::Outcome) -> String {
    let mut lines: Vec<String> = crate::suite::trace(&crate::run::Outcome {
        events: out.events.clone(),
        ..crate::run::Outcome::default()
    });
    if std::env::var_os("DST_DELIVERED").is_some() {
        for e in out.events.iter().filter(|e| !e.sent) {
            let line = crate::wire::parse(&e.frame)
                .map(|f| crate::wire::summary(&f))
                .unwrap_or_default();
            let to = if e.direction == crate::link::Direction::In {
                ">S"
            } else {
                ">P"
            };
            lines.push(format!("{:>10.6} {to} {line}", e.time_us as f64 / 1e6));
        }
        // As the network cut them up on their last hop.
        for (at, src, dst, id, offset, len, more) in &out.fragments_in {
            lines.push(format!(
                "{:>10.6} >S cut up: {src} > {dst} id={id} off={offset} len={len} more={more}",
                *at as f64 / 1e6
            ));
        }
    }
    for (t, l) in &out.injected_lines {
        lines.push(format!("{:>10.6} N> {l}", *t as f64 / 1e6));
    }
    lines.into_iter().map(|l| l + "\n").collect()
}

/// Runs the part; gives the printed report and whether Fictionet passed.
#[must_use]
#[allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "a replay of one seed and a run over many, side by side"
)]
pub fn run_all(o: &DstOptions) -> (String, bool) {
    let started = Instant::now();
    let shared = Shared {
        turns: o.turns.clone(),
    };
    let mut text = String::new();
    if o.seeds == 1 && o.seed_list.is_empty() {
        // A replay: everything about the one seed.
        let s = scenario_at(o.scenario(o.seed), &o.path);
        let _ = writeln!(text, "{s}");
        let mut runs = Vec::new();
        let mut summary = Summary {
            log: RunLog::create(&o.out),
            ..Summary::default()
        };
        for p in sim_pairings(&s) {
            let begun = Instant::now();
            let (out, j) = run_sim(&s, p, &shared);
            summary
                .log
                .add(Ran::new(o.seed, p, begun.elapsed(), &out, &j));
            text.push_str(&print_run(&out, &j, p));
            if o.verbose {
                text.push_str(&print_frames(&out));
            }
            runs.push((p, j));
        }
        if s.linux
            && let Some(config) = &o.linux
        {
            for subject in [Kind::Ours, Kind::Smol] {
                let mut c = config.clone();
                c.dir = c.dir.join(format!("dst-{}", stack_name(subject)));
                if let Some(kernel) = kernel_of(o.seed, &o.kernels) {
                    kernel.clone_into(&mut c.kernel);
                }
                let p = Pairing {
                    subject,
                    peer: PeerKind::Linux,
                };
                match Vm::boot(&c) {
                    Ok(mut vm) => {
                        vm.setup = setup_of(o.seed, &c);
                        let _ = writeln!(text, "guest {}: {}", vm.release(), vm.setup);
                        let begun = Instant::now();
                        let (out, mut j) = run_linux(&s, subject, &mut vm, &shared);
                        take_set_by_setup(&mut j, &vm.setup);
                        summary
                            .log
                            .add(Ran::new(o.seed, p, begun.elapsed(), &out, &j).on(&vm));
                        text.push_str(&print_run(&out, &j, p));
                        if o.verbose {
                            text.push_str(&print_frames(&out));
                        }
                        runs.push((p, j));
                    }
                    Err(e) => {
                        let why = format!("linux guest did not boot: {e}");
                        let _ = writeln!(text, "{why}");
                        summary.log.add(Ran::not_made(o.seed, p, why));
                    }
                }
            }
        }
        let classified = classify(&s, &runs);
        summary.add(o.seed, &runs, classified);
        summary.seeds = (1, u64::from(s.linux && o.linux.is_some()));
        if o.shrink {
            shrink_all(&mut summary, o, &shared);
        }
        let ok = summary.passed();
        text.push_str(&render(&mut summary, o, started));
        return (text, ok);
    }
    let summary = Mutex::new(Summary {
        log: RunLog::create(&o.out),
        ..Summary::default()
    });
    let seeds = Mutex::new(o.seeds().into_iter());
    std::thread::scope(|scope| {
        for _ in 0..o.threads.max(1) {
            scope.spawn(|| {
                while let Some(seed) = take(&seeds) {
                    let s = o.scenario(seed);
                    let (runs, ran) = all_sim(&s, o.ours, &shared);
                    let classified = classify(&s, &runs);
                    if let Ok(mut sum) = summary.lock() {
                        sum.add(seed, &runs, classified);
                        for r in ran {
                            sum.log.add(r);
                        }
                        sum.seeds.0 += 1;
                        let sat_out = |name| {
                            let mut stacks = in_process_stacks().into_iter();
                            u64::from(stacks.any(|k| stack_name(k) == name && sits_out(k, &s)))
                        };
                        sum.rattle_skipped += sat_out("rattle");
                        sum.formal_skipped += sat_out("formal");
                        sum.freertos_skipped += sat_out("freertos");
                    }
                }
            });
        }
    });
    if let Some(config) = &o.linux {
        linux_runs(&summary, o, config, &shared);
    }
    let mut summary = summary.into_inner().unwrap_or_default();
    if o.shrink {
        shrink_all(&mut summary, o, &shared);
    }
    let ok = summary.passed();
    text.push_str(&render(&mut summary, o, started));
    (text, ok)
}

/// The next seed of a queue several threads take from.
fn take(seeds: &Mutex<impl Iterator<Item = u64>>) -> Option<u64> {
    seeds.lock().ok()?.next()
}

/// One guest's place: its folder, the guest once booted, and the boots.
struct Seat {
    config: VmConfig,
    vm: Option<Vm>,
    boots: (u64, Duration),
}

/// Runs `scenario` with `subject` against Linux in the guest at `seat`,
/// booting its kernel first if that guest is not there. A guest that does
/// not answer is given up, and the seed is run once more in a new one.
fn linux_seed(
    scenario: &Scenario,
    subject: Kind,
    o: &DstOptions,
    seat: &mut Seat,
    shared: &Shared,
) -> (Option<Judged>, Ran) {
    let pairing = Pairing {
        subject,
        peer: PeerKind::Linux,
    };
    let seed = scenario.seed;
    if let Some(kernel) = kernel_of(seed, &o.kernels) {
        kernel.clone_into(&mut seat.config.kernel);
    }
    // A guest that ran a seed may still hold that seed's reassembly queues:
    // Linux keeps one until `ipfrag_time` ends it (30 s; IPv6 60 s), and
    // refuses every new fragment while they hold more than
    // `ipfrag_high_thresh` (4 MiB, inet_frag_find; 1447800002162). A guest
    // holding any is left for a new one. So is one that still holds a
    // connection of an earlier seed with this seed's ports: it would answer
    // for that connection (500100212000 after 500100210000).
    if o.linux_fresh
        || seat.vm.as_mut().is_some_and(|vm| {
            vm.kernel() != seat.config.kernel
                || holds_queues(vm.run("frags", Duration::from_secs(5)).as_deref())
                || holds_a_port(vm.run("ports", Duration::from_secs(5)).as_deref(), scenario)
        })
    {
        seat.vm = None;
    }
    let mut last = None;
    for _ in 0..2 {
        if seat.vm.is_none() {
            let started = Instant::now();
            match Vm::boot(&seat.config) {
                Ok(guest) => seat.vm = Some(guest),
                Err(e) => {
                    let why = format!("the guest did not boot: {e}");
                    last = Some((None, Ran::not_made(seed, pairing, why)));
                }
            }
            seat.boots.0 += 1;
            seat.boots.1 += started.elapsed();
        }
        let Some(guest) = seat.vm.as_mut() else {
            continue;
        };
        guest.setup = setup_of(seed, &seat.config);
        let started = Instant::now();
        let (out, mut judged) = run_linux(scenario, subject, guest, shared);
        take_set_by_setup(&mut judged, &guest.setup);
        let ran = Ran::new(seed, pairing, started.elapsed(), &out, &judged).on(guest);
        let reported = judged.findings.iter().any(|f| f.rule == KERNEL_REPORT);
        // Real time does not come twice: what may be a finding on the stack
        // under test keeps its frames, and so does a fault of the kernel.
        if reported || judged.findings.iter().any(|f| f.who != Who::Peer) {
            keep_frames(&o.out, &ran, &out, &judged);
        }
        // A checker in the kernel may report its first fault only.
        if reported {
            seat.vm = None;
            return (Some(judged), ran);
        }
        if ran.not_made.is_none() {
            return (Some(judged), ran);
        }
        seat.vm = None;
        last = Some((Some(judged), ran));
    }
    last.unwrap_or_else(|| {
        let why = "no guest".to_owned();
        (None, Ran::not_made(seed, pairing, why))
    })
}

/// Writes a run against a guest, its frames and all, to the folder `frames`
/// in `dir`.
fn keep_frames(dir: &Path, ran: &Ran, out: &world::Outcome, judged: &Judged) {
    let folder = dir.join("frames");
    let pairing = ran.pairing.name().replace('>', "-");
    let file = folder.join(format!("{}-{pairing}.txt", ran.seed));
    let on = ran
        .on
        .as_ref()
        .map_or_else(String::new, |(release, setup)| format!("{release} {setup}"));
    let text = format!(
        "{on}\n{}{}",
        print_run(out, judged, ran.pairing),
        print_frames(out)
    );
    if let Err(e) = std::fs::create_dir_all(&folder).and_then(|()| std::fs::write(&file, text)) {
        eprintln!("difftest: {}: {e}", file.display());
    }
}

/// Adds the runs of a seed against Linux, compared with the same seed
/// in-process (the UDP reference counts).
fn add_linux(summary: &Mutex<Summary>, s: &Scenario, mut runs: Runs, on: &str, shared: &Shared) {
    let against_linux = runs.len();
    runs.extend(all_sim(s, false, shared).0);
    let classified: Vec<Classified> = classify(s, &runs)
        .into_iter()
        .filter(|c| c.pairing.contains("linux"))
        .map(|mut c| {
            c.detail.push_str(on);
            c
        })
        .collect();
    runs.truncate(against_linux);
    if let Ok(mut sum) = summary.lock() {
        sum.add(s.seed, &runs, classified);
        sum.seeds.1 += 1;
    }
}

/// The seeds one stack ran against Linux and the other did not yet, with the
/// run unless it was not made.
type Waiting = Mutex<BTreeMap<u64, Option<(Pairing, Judged)>>>;

/// Runs one seed with `subject` at `seat`; the second stack to run a seed
/// has it judged.
fn run_seed(
    seed: u64,
    subject: Kind,
    seat: &mut Seat,
    waiting: &Waiting,
    summary: &Mutex<Summary>,
    o: &DstOptions,
    shared: &Shared,
) {
    let s = o.scenario(seed);
    let (judged, ran) = linux_seed(&s, subject, o, seat, shared);
    let on = ran
        .on
        .as_ref()
        .map_or_else(String::new, |(release, setup)| {
            format!(" [linux {release}: {setup}]")
        });
    let run = judged.map(|j| (ran.pairing, j));
    if let Ok(mut sum) = summary.lock() {
        sum.log.add(ran);
    }
    let other = waiting.lock().ok().and_then(|mut w| match w.entry(seed) {
        Entry::Occupied(first) => Some(first.remove()),
        Entry::Vacant(place) => {
            place.insert(run.clone());
            None
        }
    });
    if let Some(other) = other {
        let mut runs: Runs = run.into_iter().chain(other).collect();
        runs.sort_unstable_by_key(|r| r.0);
        add_linux(summary, &s, runs, &on, shared);
    }
}

/// Runs the seeds drawn for Linux. The guests take them as they come free,
/// and a seed is judged and let go once both stacks ran it.
fn linux_runs(summary: &Mutex<Summary>, o: &DstOptions, config: &VmConfig, shared: &Shared) {
    if o.linux_every == 0 {
        return;
    }
    let subjects = [Kind::Ours, Kind::Smol];
    // Kernel by kernel, so a guest boots about once for each.
    let mut seeds = o.seeds();
    seeds.retain(|s| s.is_multiple_of(o.linux_every));
    seeds.sort_by_key(|seed| (kernel_of(*seed, &o.kernels), *seed));
    let queues = subjects.map(|subject| (subject, Mutex::new(seeds.clone().into_iter())));
    let waiting = Waiting::default();
    let jobs = o.linux_jobs.max(1);
    std::thread::scope(|scope| {
        for (subject, seeds) in &queues {
            for job in 0..jobs {
                let waiting = &waiting;
                scope.spawn(move || {
                    // Each guest has its own folder: guests sharing one
                    // would take each other's sockets.
                    let mut config = config.clone();
                    config.dir = config.dir.join(if jobs == 1 {
                        format!("dst-{}", stack_name(*subject))
                    } else {
                        format!("dst-{}-{job}", stack_name(*subject))
                    });
                    let mut seat = Seat {
                        config,
                        vm: None,
                        boots: (0, Duration::ZERO),
                    };
                    while let Some(seed) = take(seeds) {
                        run_seed(seed, *subject, &mut seat, waiting, summary, o, shared);
                    }
                    if let Ok(mut sum) = summary.lock() {
                        sum.boots.0 += seat.boots.0;
                        sum.boots.1 += seat.boots.1;
                    }
                });
            }
        }
    });
}

fn shrink_all(summary: &mut Summary, o: &DstOptions, shared: &Shared) {
    let keys: Vec<Key> = summary
        .distinct
        .iter()
        .filter(|(_, d)| d.first.verdict != Verdict::Allowed && !d.first.pairing.contains("linux"))
        .map(|(k, _)| k.clone())
        .collect();
    for k in keys {
        let Some(d) = summary.distinct.get(&k) else {
            continue;
        };
        let s = o.scenario(d.seed);
        let (small, path) = shrink(&s, &k, 400, shared);
        if let Some(d) = summary.distinct.get_mut(&k) {
            let path = path
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",");
            d.shrunk = Some(format!(
                "replay: --part dst --seed {} --seeds 1 --path {path}\n{small}",
                d.seed
            ));
        }
    }
}

/// One distinct finding, with its first seed.
fn render_finding(t: &mut String, d: &Distinct, verbose: bool) {
    let c = &d.first;
    let what = match c.verdict {
        Verdict::Wrong => format!("{} wrong", c.stack),
        Verdict::EveryoneFails => format!("every stack under test fails against {}", c.stack),
        Verdict::Allowed => "allowed choice".into(),
        Verdict::Stopped => format!(
            "stopped by the harness with {} as the stack under test, unjudged",
            c.stack
        ),
        Verdict::Slow => format!(
            "slow with {} as the stack under test, unattributed",
            c.stack
        ),
    };
    let _ = writeln!(
        t,
        "\n{} [{what}] {} ({:?}; {}) on {} seeds; first seed {} on {}: {}",
        match c.verdict {
            Verdict::Allowed => "ALLOWED",
            Verdict::Slow => "SLOW",
            _ => "FINDING",
        },
        c.rule,
        c.level,
        c.rfc,
        d.seeds,
        d.seed,
        c.pairing,
        c.detail
    );
    if verbose {
        let _ = writeln!(t, "  seeds: {:?}", d.seed_list);
    }
    if let Some(s) = &d.shrunk {
        let _ = writeln!(t, "  shrunk:\n{}", indent(s));
    }
}

fn render(summary: &mut Summary, o: &DstOptions, started: Instant) -> String {
    let mut t = String::new();
    let _ = writeln!(
        t,
        "\ndst: {} ({} in-process, {} against Linux), {:.1} s",
        if o.seed_list.is_empty() {
            format!("seeds {}..{}", o.seed, o.seed + o.seeds)
        } else {
            format!("{} seeds of a list", o.seed_list.len())
        },
        summary.seeds.0,
        summary.seeds.1,
        started.elapsed().as_secs_f64()
    );
    if summary.rattle_skipped > 0 {
        let _ = writeln!(
            t,
            "  rattle-network sat out {} seeds with a device MTU under 1280 octets (it takes none, for IPv4 either)",
            summary.rattle_skipped
        );
    }
    if summary.formal_skipped > 0 {
        let _ = writeln!(
            t,
            "  Formal-TCPIP sat out {} seeds with a device MTU over 1500 octets (it takes none)",
            summary.formal_skipped
        );
    }
    if summary.freertos_skipped > 0 {
        let _ = writeln!(
            t,
            "  FreeRTOS-Plus-TCP sat out {} seeds with a device MTU other than 1500 octets (the one it is built with)",
            summary.freertos_skipped
        );
    }
    for (p, n) in &summary.runs {
        let failed = summary.ours_failed.get(p).copied().unwrap_or(0);
        let _ = writeln!(
            t,
            "  {p:<12} runs {n:>8}   with a finding on ours {failed:>6}"
        );
    }
    for (what, n) in &summary.reached {
        let _ = writeln!(t, "  reached: {what:<60} {n:>10}");
    }
    let ran = summary.log.render(summary.boots);
    t.push_str(&ran);
    let mut order: Vec<&Distinct> = summary.distinct.values().collect();
    order.sort_by_key(|d| {
        (
            d.first.verdict,
            d.first.stack != "ours",
            d.first.stack,
            std::cmp::Reverse(d.seeds),
        )
    });
    for d in order {
        render_finding(&mut t, d, o.verbose);
    }
    if o.verbose && (o.seeds > 1 || !o.seed_list.is_empty()) {
        let mut each: Vec<&String> = summary.each.iter().collect();
        each.sort_unstable();
        for line in each {
            let _ = writeln!(t, "{line}");
        }
    }
    t
}

fn indent(s: &str) -> String {
    s.lines().fold(String::new(), |mut out, l| {
        let _ = writeln!(out, "    {l}");
        out
    })
}

#[cfg(test)]
mod tests {
    use super::judge::{Finding, Judged, Level, Who, finding};
    use super::{FirstWindow, Kind, Pairing, PeerKind, Verdict, classify, holds_a_port, plan};

    /// A peer's fault takes only the failed end that no end is named for: a
    /// rule that the stack under test broke in the same run stays with it.
    #[test]
    fn a_fault_of_the_peer_hides_none_of_the_stack_under_test() {
        let scenario = plan::generate(1, 1, &plan::DrawSettings::default());
        let pairing = Pairing {
            subject: Kind::Ours,
            peer: PeerKind::Sim(Kind::Smol),
        };
        let of = |rule, who| finding(rule, "", Level::Must, who, "conn 0".into(), String::new());
        let judged = Judged {
            findings: vec![
                of("incomplete", Who::Either),
                of("ack-below-its-sequence", Who::Peer),
                of("ack-unsent", Who::Subject),
            ],
            ..Judged::default()
        };
        let found = classify(&scenario, &[(pairing, judged)]);
        let wrong: Vec<_> = found
            .iter()
            .filter(|c| c.verdict == Verdict::Wrong)
            .map(|c| (c.rule.as_str(), c.stack))
            .collect();
        let (ours, peer) = (super::stack_name(Kind::Ours), super::stack_name(Kind::Smol));
        assert_eq!(
            wrong,
            [
                ("incomplete", peer),
                ("ack-below-its-sequence", peer),
                ("ack-unsent", ours)
            ]
        );
    }

    /// `rfc/tcp/DEVIATIONS.md`, "The initial window is ten segments": ten are
    /// allowed, eleven are not, and after a lost SYN only one.
    #[test]
    fn fictionets_first_window_is_ten_segments_and_no_more() {
        let scenario = plan::generate(1, 1, &plan::DrawSettings::default());
        let pairing = Pairing {
            subject: Kind::Ours,
            peer: PeerKind::Sim(Kind::Smol),
        };
        let verdict = |rule, segments, syn_resends| {
            let f = finding(
                rule,
                "",
                Level::Must,
                Who::Subject,
                "wire".into(),
                String::new(),
            );
            let sent = FirstWindow {
                segments,
                octets: segments * 8960,
                syn_resends,
            };
            let judged = Judged {
                findings: vec![Finding {
                    first_window: Some(sent),
                    ..f
                }],
                ..Judged::default()
            };
            classify(&scenario, &[(pairing, judged)])[0].verdict
        };
        assert_eq!(verdict("initial-window", 10, 0), Verdict::Allowed);
        assert_eq!(verdict("initial-window", 11, 0), Verdict::Wrong);
        assert_eq!(verdict("initial-window-syn-lost", 2, 1), Verdict::Wrong);
    }

    #[test]
    fn a_guest_that_holds_a_connection_on_the_seeds_ports_is_not_used_again() {
        // 500100212000 draws the ports 500100210000 had: 20000 and 20001.
        let scenario = plan::generate(500_100_212_000, 1, &plan::DrawSettings::default());
        assert!(holds_a_port(Some("ports=80,20001"), &scenario));
        assert!(!holds_a_port(Some("ports=80,20003"), &scenario));
        assert!(!holds_a_port(Some("ports="), &scenario));
        for unread in [None, Some("err=no-sockets"), Some("ports=x")] {
            assert!(holds_a_port(unread, &scenario), "{unread:?}");
        }
    }
}
