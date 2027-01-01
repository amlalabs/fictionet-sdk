//! Running every scenario on every pairing and printing the table.

use std::fmt::Write as _;
use std::fs;
use std::io::BufWriter;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use std::thread;
use std::time::Instant;

use crate::link::Direction;
use crate::monitor::{FirstWindow, Violation};
use crate::run::{self, LinuxPeer, Outcome, SimPeer};
use crate::scenarios::{self, Peers, Scenario, peer_host, subject_host};
use crate::second_judge::Judge;
use crate::stack::{HostConfig, Stack};
use crate::vm::{Vm, VmConfig};
use crate::wire::{self, Pcap};
use crate::{ours, smol};

/// A stack the harness runs in-process.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Fictionet's.
    Ours,
    /// smoltcp 0.14.
    Smol,
    /// lwIP (upstream master a33328d0ee).
    #[cfg(feature = "lwip")]
    Lwip,
    /// `FreeRTOS-Plus-TCP` 4.4.2.
    #[cfg(feature = "freertos")]
    Freertos,
    /// gVisor's netstack.
    #[cfg(feature = "gvisor")]
    Gvisor,
    /// rattle-network.
    #[cfg(feature = "rattle")]
    Rattle,
    /// Formal-TCPIP.
    #[cfg(feature = "formal-tcpip")]
    Formal,
}

/// Turns at the C stacks' libraries.
///
/// lwIP and `FreeRTOS` keep their state in the globals of a library each
/// host loads afresh and unloads at its end, so one host of each runs at a
/// time in the process: a host takes the turn at its library for its life.
/// Made once by what runs the hosts and handed to every host it makes;
/// clones share the turns, and the second judge of Fictionet's hosts, if any.
#[derive(Debug, Clone, Default)]
pub struct Turns {
    libraries: Arc<Libraries>,
    judge: Option<Judge>,
    /// The run the hosts are made for, for what the judge says; empty for
    /// hosts it does not watch.
    run: String,
}

/// The libraries a host holds now, and the signal that one was let go.
#[derive(Debug, Default)]
struct Libraries {
    held: Mutex<Vec<&'static str>>,
    let_go: Condvar,
}

impl Turns {
    /// These turns, with `judge` watching every host of Fictionet's that is
    /// made for a named run ([`Turns::of`]).
    #[must_use]
    pub fn judged(&self, judge: Judge) -> Self {
        Self {
            judge: Some(judge),
            ..self.clone()
        }
    }

    /// These turns, for the hosts of the run `run`.
    #[must_use]
    pub fn of(&self, run: String) -> Self {
        Self {
            run,
            ..self.clone()
        }
    }

    /// Waits until no host holds the library at `path`, then holds it
    /// until the [`Turn`] is dropped.
    #[must_use]
    pub fn take(&self, path: &'static str) -> Turn {
        let mut held = self
            .libraries
            .held
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        while held.contains(&path) {
            held = self
                .libraries
                .let_go
                .wait(held)
                .unwrap_or_else(PoisonError::into_inner);
        }
        held.push(path);
        drop(held);
        Turn {
            turns: self.clone(),
            path,
        }
    }
}

/// A host's hold on a library, from [`Turns::take`]; let go when dropped.
#[derive(Debug)]
pub struct Turn {
    turns: Turns,
    path: &'static str,
}

impl Drop for Turn {
    fn drop(&mut self) {
        let libraries = &self.turns.libraries;
        libraries
            .held
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .retain(|p| *p != self.path);
        libraries.let_go.notify_all();
    }
}

impl Kind {
    /// A host of this stack on `config`; a C stack's host waits for its
    /// turn in `turns`.
    #[must_use]
    pub fn make(self, config: &HostConfig, turns: &Turns) -> Box<dyn Stack> {
        match self {
            Self::Ours => {
                let host = Box::new(ours::Host::new(config, 0));
                match &turns.judge {
                    Some(judge) if !turns.run.is_empty() => judge.watch(&turns.run, config, host),
                    _ => host,
                }
            }
            Self::Smol => Box::new(smol::Host::new(config, 0)),
            #[cfg(feature = "lwip")]
            Self::Lwip => Box::new(crate::lwip::Host::new(config, 0, turns)),
            #[cfg(feature = "freertos")]
            Self::Freertos => Box::new(crate::freertos::Host::new(config, turns)),
            #[cfg(feature = "gvisor")]
            Self::Gvisor => Box::new(crate::gvisor::Host::new(config, 0)),
            #[cfg(feature = "rattle")]
            Self::Rattle => Box::new(crate::rattle::Host::new(config, 0)),
            #[cfg(feature = "formal-tcpip")]
            Self::Formal => Box::new(crate::formal_tcpip::Host::new(config, 0)),
        }
    }
}

impl Kind {
    /// Whether this build of the stack runs congestion control. The
    /// difftest builds smoltcp without its `socket-tcp-reno` and
    /// `socket-tcp-cubic` features (they would change the controller of
    /// every build that shares the crate, the benches' included), so its
    /// sockets take no controller and send as the window allows.
    #[must_use]
    pub const fn congestion_control(self) -> bool {
        !matches!(self, Self::Smol)
    }

    /// Whether `sent`, which broke `rule`, is the first window Fictionet has
    /// in place of RFC 5681 3.1's: ten segments of any size
    /// (`rfc/tcp/DEVIATIONS.md`, "The initial window is ten segments"). After
    /// a lost SYN or SYN,ACK it is one segment, as the RFC says.
    #[must_use]
    pub const fn starts_with_ten(self, rule: &str, sent: FirstWindow) -> bool {
        matches!(self, Self::Ours)
            && matches!(
                rule.as_bytes(),
                b"initial-window" | b"initial-window-segments"
            )
            && sent.segments <= 10
    }

    /// The one hop limit all TCP segments of this stack have, when it has no
    /// setting for it: rattle-network's connections send with 64.
    #[must_use]
    pub const fn fixed_hop_limit(self) -> Option<u8> {
        #[cfg(feature = "rattle")]
        if matches!(self, Self::Rattle) {
            return Some(64);
        }
        None
    }

    /// Whether the seed of a host picks the first sequence number of its
    /// connections, so that a search over seeds finds any.
    #[must_use]
    pub const fn isn_from_seed(self) -> bool {
        #[cfg(feature = "rattle")]
        if matches!(self, Self::Rattle) {
            return true;
        }
        #[cfg(feature = "formal-tcpip")]
        if matches!(self, Self::Formal) {
            return true;
        }
        matches!(self, Self::Ours | Self::Smol)
    }
}

/// The rules of congestion control (RFC 5681 3.1, 4.1).
const CONGESTION_RULES: [&str; 7] = [
    "initial-window",
    "initial-window-segments",
    "initial-window-syn-lost",
    "initial-window-unknown-smss",
    "loss-window",
    "loss-window-inferred",
    "idle-restart-window",
];

/// Whether `rule` is one of congestion control's (RFC 5681 3.1, 4.1).
#[must_use]
pub fn congestion_rule(rule: &str) -> bool {
    CONGESTION_RULES.contains(&rule)
}

/// `v` as it applies to `kind`.
///
/// A rule of congestion control broken by a build with none
/// ([`Kind::congestion_control`]) is not applicable, a note that names the
/// rule. A first window of ten is a note too where it is the stack's own
/// ([`Kind::starts_with_ten`]).
#[must_use]
pub fn applicable(v: Violation, kind: Kind) -> Violation {
    if v.first_window
        .is_some_and(|sent| kind.starts_with_ten(v.rule, sent))
    {
        return Violation {
            rule: "initial-window-ten",
            ..v
        };
    }
    if kind.congestion_control() || !congestion_rule(v.rule) {
        return v;
    }
    Violation {
        rule: "not-applicable",
        detail: format!(
            "{}: {} (not applicable: this build has no congestion control)",
            v.rule, v.detail
        ),
        ..v
    }
}

/// Which stacks a column pairs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pairing {
    /// Fictionet against Linux.
    OursLinux,
    /// smoltcp against Linux.
    SmolLinux,
    /// Fictionet against smoltcp, in-process.
    OursSmol,
    /// smoltcp against Fictionet, in-process.
    SmolOurs,
    /// Fictionet against Fictionet, in-process.
    OursOurs,
    /// Linux alone (the probes' reference answers).
    Linux,
    /// lwIP against Linux.
    #[cfg(feature = "lwip")]
    LwipLinux,
    /// lwIP against Fictionet, in-process.
    #[cfg(feature = "lwip")]
    LwipOurs,
    /// lwIP against smoltcp, in-process.
    #[cfg(feature = "lwip")]
    LwipSmol,
    /// Fictionet against lwIP, in-process.
    #[cfg(feature = "lwip")]
    OursLwip,
    /// smoltcp against lwIP, in-process.
    #[cfg(feature = "lwip")]
    SmolLwip,
    /// `FreeRTOS` against Fictionet, in-process.
    #[cfg(feature = "freertos")]
    FreertosOurs,
    /// `FreeRTOS` against smoltcp, in-process.
    #[cfg(feature = "freertos")]
    FreertosSmol,
    /// `FreeRTOS` against lwIP, in-process.
    #[cfg(all(feature = "freertos", feature = "lwip"))]
    FreertosLwip,
    /// Fictionet against `FreeRTOS`, in-process.
    #[cfg(feature = "freertos")]
    OursFreertos,
    /// smoltcp against `FreeRTOS`, in-process.
    #[cfg(feature = "freertos")]
    SmolFreertos,
    /// gVisor against Fictionet, in-process.
    #[cfg(feature = "gvisor")]
    GvisorOurs,
    /// gVisor against smoltcp, in-process.
    #[cfg(feature = "gvisor")]
    GvisorSmol,
    /// Fictionet against gVisor, in-process.
    #[cfg(feature = "gvisor")]
    OursGvisor,
    /// smoltcp against gVisor, in-process.
    #[cfg(feature = "gvisor")]
    SmolGvisor,
    /// rattle-network against Fictionet, in-process.
    #[cfg(feature = "rattle")]
    RattleOurs,
    /// rattle-network against smoltcp, in-process.
    #[cfg(feature = "rattle")]
    RattleSmol,
    /// Fictionet against rattle-network, in-process.
    #[cfg(feature = "rattle")]
    OursRattle,
    /// smoltcp against rattle-network, in-process.
    #[cfg(feature = "rattle")]
    SmolRattle,
    /// Formal-TCPIP against Linux.
    #[cfg(feature = "formal-tcpip")]
    FormalLinux,
    /// Formal-TCPIP against Fictionet, in-process.
    #[cfg(feature = "formal-tcpip")]
    FormalOurs,
    /// Formal-TCPIP against smoltcp, in-process.
    #[cfg(feature = "formal-tcpip")]
    FormalSmol,
    /// Fictionet against Formal-TCPIP, in-process.
    #[cfg(feature = "formal-tcpip")]
    OursFormal,
    /// smoltcp against Formal-TCPIP, in-process.
    #[cfg(feature = "formal-tcpip")]
    SmolFormal,
}

impl Pairing {
    /// A short folder name for the pairing's guest.
    #[must_use]
    pub const fn short(self) -> &'static str {
        match self {
            Self::OursLinux => "o",
            Self::SmolLinux => "s",
            #[cfg(feature = "lwip")]
            Self::LwipLinux => "l",
            #[cfg(feature = "formal-tcpip")]
            Self::FormalLinux => "f",
            _ => "x",
        }
    }

    /// The column's heading.
    #[must_use]
    pub const fn heading(self) -> &'static str {
        match self {
            Self::OursLinux => "ours>linux",
            Self::SmolLinux => "smol>linux",
            Self::OursSmol => "ours>smol",
            Self::SmolOurs => "smol>ours",
            Self::OursOurs => "ours>ours",
            Self::Linux => "linux",
            #[cfg(feature = "lwip")]
            Self::LwipLinux => "lwip>linux",
            #[cfg(feature = "lwip")]
            Self::LwipOurs => "lwip>ours",
            #[cfg(feature = "lwip")]
            Self::LwipSmol => "lwip>smol",
            #[cfg(feature = "lwip")]
            Self::OursLwip => "ours>lwip",
            #[cfg(feature = "lwip")]
            Self::SmolLwip => "smol>lwip",
            #[cfg(feature = "freertos")]
            Self::FreertosOurs => "freertos>ours",
            #[cfg(feature = "freertos")]
            Self::FreertosSmol => "freertos>smol",
            #[cfg(all(feature = "freertos", feature = "lwip"))]
            Self::FreertosLwip => "freertos>lwip",
            #[cfg(feature = "freertos")]
            Self::OursFreertos => "ours>freertos",
            #[cfg(feature = "freertos")]
            Self::SmolFreertos => "smol>freertos",
            #[cfg(feature = "gvisor")]
            Self::GvisorOurs => "gvisor>ours",
            #[cfg(feature = "gvisor")]
            Self::GvisorSmol => "gvisor>smol",
            #[cfg(feature = "gvisor")]
            Self::OursGvisor => "ours>gvisor",
            #[cfg(feature = "gvisor")]
            Self::SmolGvisor => "smol>gvisor",
            #[cfg(feature = "rattle")]
            Self::RattleOurs => "rattle>ours",
            #[cfg(feature = "rattle")]
            Self::RattleSmol => "rattle>smol",
            #[cfg(feature = "rattle")]
            Self::OursRattle => "ours>rattle",
            #[cfg(feature = "rattle")]
            Self::SmolRattle => "smol>rattle",
            #[cfg(feature = "formal-tcpip")]
            Self::FormalLinux => "formal>linux",
            #[cfg(feature = "formal-tcpip")]
            Self::FormalOurs => "formal>ours",
            #[cfg(feature = "formal-tcpip")]
            Self::FormalSmol => "formal>smol",
            #[cfg(feature = "formal-tcpip")]
            Self::OursFormal => "ours>formal",
            #[cfg(feature = "formal-tcpip")]
            Self::SmolFormal => "smol>formal",
        }
    }

    const fn linux(self) -> bool {
        match self {
            Self::OursLinux | Self::SmolLinux => true,
            #[cfg(feature = "lwip")]
            Self::LwipLinux => true,
            #[cfg(feature = "formal-tcpip")]
            Self::FormalLinux => true,
            _ => false,
        }
    }

    /// Whether the stack under test is Fictionet's.
    #[must_use]
    pub const fn subject_is_ours(self) -> bool {
        match self {
            Self::OursLinux | Self::OursSmol | Self::OursOurs => true,
            #[cfg(feature = "lwip")]
            Self::OursLwip => true,
            #[cfg(feature = "freertos")]
            Self::OursFreertos => true,
            #[cfg(feature = "gvisor")]
            Self::OursGvisor => true,
            #[cfg(feature = "rattle")]
            Self::OursRattle => true,
            #[cfg(feature = "formal-tcpip")]
            Self::OursFormal => true,
            _ => false,
        }
    }

    /// The stack under test.
    #[must_use]
    pub const fn subject(self) -> Kind {
        match self {
            Self::SmolLinux | Self::SmolOurs => Kind::Smol,
            #[cfg(feature = "lwip")]
            Self::SmolLwip => Kind::Smol,
            #[cfg(feature = "lwip")]
            Self::LwipLinux | Self::LwipOurs | Self::LwipSmol => Kind::Lwip,
            #[cfg(feature = "freertos")]
            Self::SmolFreertos => Kind::Smol,
            #[cfg(feature = "freertos")]
            Self::FreertosOurs | Self::FreertosSmol => Kind::Freertos,
            #[cfg(all(feature = "freertos", feature = "lwip"))]
            Self::FreertosLwip => Kind::Freertos,
            #[cfg(feature = "gvisor")]
            Self::SmolGvisor => Kind::Smol,
            #[cfg(feature = "gvisor")]
            Self::GvisorOurs | Self::GvisorSmol => Kind::Gvisor,
            #[cfg(feature = "rattle")]
            Self::SmolRattle => Kind::Smol,
            #[cfg(feature = "rattle")]
            Self::RattleOurs | Self::RattleSmol => Kind::Rattle,
            #[cfg(feature = "formal-tcpip")]
            Self::SmolFormal => Kind::Smol,
            #[cfg(feature = "formal-tcpip")]
            Self::FormalLinux | Self::FormalOurs | Self::FormalSmol => Kind::Formal,
            _ => Kind::Ours,
        }
    }

    /// The in-process peer.
    #[must_use]
    pub const fn peer(self) -> Kind {
        match self {
            Self::OursSmol => Kind::Smol,
            #[cfg(feature = "lwip")]
            Self::LwipSmol => Kind::Smol,
            #[cfg(feature = "lwip")]
            Self::OursLwip | Self::SmolLwip => Kind::Lwip,
            #[cfg(feature = "freertos")]
            Self::FreertosSmol => Kind::Smol,
            #[cfg(all(feature = "freertos", feature = "lwip"))]
            Self::FreertosLwip => Kind::Lwip,
            #[cfg(feature = "freertos")]
            Self::OursFreertos | Self::SmolFreertos => Kind::Freertos,
            #[cfg(feature = "gvisor")]
            Self::GvisorSmol => Kind::Smol,
            #[cfg(feature = "gvisor")]
            Self::OursGvisor | Self::SmolGvisor => Kind::Gvisor,
            #[cfg(feature = "rattle")]
            Self::RattleSmol => Kind::Smol,
            #[cfg(feature = "rattle")]
            Self::OursRattle | Self::SmolRattle => Kind::Rattle,
            #[cfg(feature = "formal-tcpip")]
            Self::FormalSmol => Kind::Smol,
            #[cfg(feature = "formal-tcpip")]
            Self::OursFormal | Self::SmolFormal => Kind::Formal,
            _ => Kind::Ours,
        }
    }

    /// The in-process pairings of the TCP scenarios.
    #[must_use]
    pub fn sim() -> Vec<Self> {
        let all = vec![Self::OursSmol, Self::SmolOurs, Self::OursOurs];
        #[cfg(feature = "lwip")]
        let all = [
            all,
            vec![
                Self::LwipOurs,
                Self::LwipSmol,
                Self::OursLwip,
                Self::SmolLwip,
            ],
        ]
        .concat();
        // FreeRTOS against lwIP, never the other way: the FreeRTOS host's
        // lock is always taken before lwIP's.
        #[cfg(all(feature = "freertos", feature = "lwip"))]
        let all = [all, vec![Self::FreertosLwip]].concat();
        #[cfg(feature = "freertos")]
        let all = [
            all,
            vec![
                Self::FreertosOurs,
                Self::FreertosSmol,
                Self::OursFreertos,
                Self::SmolFreertos,
            ],
        ]
        .concat();
        #[cfg(feature = "gvisor")]
        let all = [
            all,
            vec![
                Self::GvisorOurs,
                Self::GvisorSmol,
                Self::OursGvisor,
                Self::SmolGvisor,
            ],
        ]
        .concat();
        #[cfg(feature = "rattle")]
        let all = [
            all,
            vec![
                Self::RattleOurs,
                Self::RattleSmol,
                Self::OursRattle,
                Self::SmolRattle,
            ],
        ]
        .concat();
        #[cfg(feature = "formal-tcpip")]
        let all = [
            all,
            vec![
                Self::FormalOurs,
                Self::FormalSmol,
                Self::OursFormal,
                Self::SmolFormal,
            ],
        ]
        .concat();
        all
    }

    /// The pairings against Linux.
    #[must_use]
    pub fn against_linux() -> Vec<Self> {
        let all = vec![Self::OursLinux, Self::SmolLinux];
        #[cfg(feature = "lwip")]
        let all = [all, vec![Self::LwipLinux]].concat();
        #[cfg(feature = "formal-tcpip")]
        let all = [all, vec![Self::FormalLinux]].concat();
        all
    }

    /// The in-process pairings of the settings sweep.
    #[must_use]
    pub fn config_sim() -> Vec<Self> {
        let all = vec![Self::OursSmol, Self::SmolOurs];
        #[cfg(feature = "lwip")]
        let all = [all, vec![Self::LwipOurs, Self::OursLwip]].concat();
        #[cfg(feature = "freertos")]
        let all = [all, vec![Self::FreertosOurs, Self::OursFreertos]].concat();
        #[cfg(feature = "gvisor")]
        let all = [all, vec![Self::GvisorOurs, Self::OursGvisor]].concat();
        #[cfg(feature = "rattle")]
        let all = [all, vec![Self::RattleOurs, Self::OursRattle]].concat();
        #[cfg(feature = "formal-tcpip")]
        let all = [all, vec![Self::FormalOurs, Self::OursFormal]].concat();
        all
    }

    /// One in-process pairing per stack under test, each with Fictionet's
    /// or smoltcp's stack as the other end (the probes and the cases where
    /// the harness itself plays the peer).
    #[must_use]
    pub fn each_subject() -> Vec<Self> {
        let all = vec![Self::OursSmol, Self::SmolOurs];
        #[cfg(feature = "lwip")]
        let all = [all, vec![Self::LwipOurs]].concat();
        #[cfg(feature = "freertos")]
        let all = [all, vec![Self::FreertosOurs]].concat();
        #[cfg(feature = "gvisor")]
        let all = [all, vec![Self::GvisorOurs]].concat();
        #[cfg(feature = "rattle")]
        let all = [all, vec![Self::RattleOurs]].concat();
        #[cfg(feature = "formal-tcpip")]
        let all = [all, vec![Self::FormalOurs]].concat();
        all
    }
}

/// One scenario on one pairing.
#[derive(Debug)]
pub struct Cell {
    /// The scenario's name.
    pub scenario: String,
    /// The pairing.
    pub pairing: Pairing,
    /// What failed; empty when it passed.
    pub problems: Vec<String>,
    /// Rules broken by the stack under test.
    pub violations: Vec<Violation>,
    /// Rules broken by the peer.
    pub peer_violations: Vec<Violation>,
    /// Why the run failed through the peer, not the stack under test: a
    /// peer that stalled into a zero window (RFC 9293 MUST-36).
    pub peer_failure: Vec<String>,
    /// The stack in this process at the other end. `None`: Linux in a guest,
    /// or the harness itself, whose broken rules are the test.
    pub peer: Option<Kind>,
    /// What failed with Fictionet as the peer of another stack, where it is
    /// not known whose fault it is: neither end broke a MUST rule, or it
    /// handed on a wrong octet and the segments do not settle why.
    pub unsettled: Vec<String>,
    /// Whether the harness failed, and the stack under test never ran.
    pub is_harness_failure: bool,
    /// Scenario time taken.
    pub elapsed_ms: i64,
    /// The trace of the run, one line per frame, kept when it failed.
    pub trace: Vec<String>,
    /// The stack under test's states and when it entered them.
    pub states: String,
}

impl Cell {
    /// Whether the stack under test passed.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.problems.is_empty() && self.violations.iter().all(|v| !v.must())
    }

    /// The MUST rules Fictionet broke as the peer.
    fn broken_as_peer(&self) -> impl Iterator<Item = &Violation> {
        let is_ours = self.peer == Some(Kind::Ours);
        self.peer_violations
            .iter()
            .filter(move |v| is_ours && v.must())
    }

    /// Whether the run failed through the peer, or Fictionet was the peer
    /// and broke a rule.
    #[must_use]
    pub fn peer_failed(&self) -> bool {
        !self.peer_failure.is_empty() || self.broken_as_peer().next().is_some()
    }

    /// Whether Fictionet failed, at either end.
    #[must_use]
    pub fn fictionet_failed(&self) -> bool {
        let is_tested = self.pairing.subject_is_ours() && !self.is_harness_failure;
        is_tested && !self.passed() || self.peer == Some(Kind::Ours) && self.peer_failed()
    }
}

/// How the suite runs.
#[derive(Debug, Clone)]
pub struct Options {
    /// Run the Linux pairings (needs QEMU, KVM and the guest).
    pub linux: Option<VmConfig>,
    /// In-process threads per pairing, in the part `configs`.
    pub threads: usize,
    /// Guests per pairing at once, in the part `configs`.
    pub linux_jobs: usize,
    /// Every combination of settings against Linux, each with every one of
    /// Linux's own sets, and not the pairwise set (`configs`).
    pub every_setting: bool,
    /// Run the in-process pairings.
    pub sim: bool,
    /// Only scenarios whose name contains this.
    pub only: Option<String>,
    /// Where pcaps of failed runs go.
    pub out: PathBuf,
    /// The link's seed.
    pub seed: u64,
    /// How many link seeds each in-process run is tried with.
    pub seeds: u64,
    /// Poll in-process stacks at least this often (diagnosis: a failure
    /// that goes away with it is a wrong `poll_at`).
    pub tick_us: Option<i64>,
    /// Poll after every frame received (diagnosis: a failure that goes
    /// away with it needs a burst of frames in one poll).
    pub one_frame_per_poll: bool,
    /// Which parts run: `tcp`, `probes`, `send`, `configs`, `net`.
    pub parts: Vec<String>,
    /// The turns at the C stacks' libraries every host of the run takes.
    pub turns: Turns,
}

/// One line per frame sent in `outcome`.
#[must_use]
pub fn trace(outcome: &Outcome) -> Vec<String> {
    outcome
        .events
        .iter()
        .filter(|e| e.sent)
        .map(|e| {
            let who = if e.direction == Direction::Out {
                "S>"
            } else {
                "P>"
            };
            let line = wire::parse(&e.frame)
                .map(|f| wire::summary(&f))
                .unwrap_or_default();
            let lost = if e.dropped {
                "  [dropped by the link]"
            } else {
                ""
            };
            format!("{:>10.6} {who} {line}{lost}", e.time_us as f64 / 1e6)
        })
        .collect()
}

/// Writes the frames sent in `outcome` to `dir/name.pcap`.
pub fn write_pcap(dir: &Path, name: &str, outcome: &Outcome) {
    let _ = fs::create_dir_all(dir);
    let Ok(file) = fs::File::create(dir.join(format!("{name}.pcap"))) else {
        return;
    };
    let Ok(mut pcap) = Pcap::new(BufWriter::new(file)) else {
        return;
    };
    for event in outcome.events.iter().filter(|e| e.sent) {
        let _ = pcap.frame(event.time_us, &event.frame);
    }
}

/// A peer that stalled into a zero window (RFC 9293 MUST-36): the run
/// failed through it.
fn peer_failure(outcome: &Outcome, peer_violations: &[Violation]) -> Vec<String> {
    if !scenarios::peer_stalled(outcome) {
        return Vec::new();
    }
    peer_violations
        .iter()
        .filter(|v| v.rule == "zero-window-stall")
        .map(|v| format!("peer {}", v.detail))
        .collect()
}

/// Which of a scenario's cells over the link seeds is reported: a
/// failure first, then a peer's failure, then one with notes.
fn rank(c: &Cell) -> u8 {
    if !c.passed() {
        3
    } else if c.peer_failed() {
        2
    } else {
        u8::from(!c.violations.is_empty())
    }
}

/// What is wrong with `outcome`. A stack without a setting for the hop limit
/// ([`Kind::fixed_hop_limit`]) is held to the one it has, with a note where
/// the scenario asks for another.
fn judged(
    scenario: &Scenario,
    subject: Kind,
    outcome: &Outcome,
) -> (Vec<String>, Option<Violation>) {
    let asked = scenario.ttl;
    let Some(fixed) = subject
        .fixed_hop_limit()
        .filter(|f| asked.is_some_and(|a| a != *f))
    else {
        return (scenarios::verdict(scenario, outcome), None);
    };
    let held = Scenario {
        ttl: Some(fixed),
        ..scenario.clone()
    };
    let note = Violation::new(
        "not-applicable",
        Direction::Out,
        0,
        format!(
            "the socket's hop limit is {asked:?}: this stack has no setting for it, its TCP segments have {fixed}"
        ),
    );
    (scenarios::verdict(&held, outcome), Some(note))
}

/// What is not settled in the run of `cell` (see [`Cell::unsettled`]).
fn unsettled(cell: &Cell, scenario: &Scenario, outcome: &Outcome) -> Vec<String> {
    let is_ours = cell.peer == Some(Kind::Ours) && !cell.pairing.subject_is_ours();
    if !is_ours || cell.peer_failed() {
        return Vec::new();
    }
    let mut found = Vec::new();
    if !cell.violations.iter().any(Violation::must) {
        found = scenarios::shortfall(scenario, outcome);
        // The segments settle that one, or give the note below.
        let read = outcome.peer.as_ref().and_then(|r| r.bad);
        found.retain(|p| Some(p) != read.map(scenarios::peer_wrong_octet).as_ref());
    }
    let notes = cell.peer_violations.iter();
    let open = notes.filter(|v| v.rule == "wrong-octet-unsettled");
    found.extend(open.map(|v| v.detail.clone()));
    found
}

/// The cell of one run of `scenario`.
#[must_use]
pub fn cell(scenario: &Scenario, pairing: Pairing, outcome: &Outcome, options: &Options) -> Cell {
    let (problems, hop_limit) = judged(scenario, pairing.subject(), outcome);
    let mut violations: Vec<Violation> = outcome
        .violations
        .iter()
        .filter(|v| v.sender == Direction::Out)
        .map(|v| applicable(v.clone(), pairing.subject()))
        .collect();
    violations.extend(hop_limit);
    if outcome.timed_out && outcome.still_moving {
        violations.push(Violation::new("slow", Direction::Out, outcome.elapsed_us, format!("the limit of {} s came while data still moved: slow, not hung (read and sent {:?})", outcome.elapsed_us / 1_000_000, outcome.last_progress)));
    }
    for (seq, times) in &outcome.flat_backoff {
        violations.push(Violation::new(
            "backoff",
            Direction::Out,
            times[0],
            format!(
                "retransmissions of {seq} at {times:?} us: the gaps did not double (RFC 6298 5.5)"
            ),
        ));
    }
    let peer_violations: Vec<Violation> = outcome
        .violations
        .iter()
        .filter(|v| v.sender == Direction::In)
        .map(|v| applicable(v.clone(), pairing.peer()))
        .collect();
    let peer_failure = peer_failure(outcome, &peer_violations);
    let mut cell = Cell {
        scenario: scenario.name.clone(),
        pairing,
        problems,
        violations,
        peer_violations,
        peer_failure,
        peer: (!pairing.linux()).then(|| pairing.peer()),
        unsettled: Vec::new(),
        is_harness_failure: false,
        elapsed_ms: outcome.elapsed_us / 1000,
        states: format!(
            "{} (at the end: poll_at {:?} us, send queue {}, read and sent {:?})",
            outcome
                .states
                .iter()
                .map(|(t, s)| format!("{:.3}:{s:?}", *t as f64 / 1e6))
                .collect::<Vec<_>>()
                .join(" "),
            outcome.last_poll_at,
            outcome.last_send_queue,
            outcome.last_progress
        ),
        trace: Vec::new(),
    };
    cell.unsettled = unsettled(&cell, scenario, outcome);
    if !cell.passed() || cell.peer_failed() {
        cell.trace = trace(outcome);
        write_pcap(
            &options.out,
            &format!("{}-{}", scenario.name, pairing.heading().replace('>', "-")),
            outcome,
        );
    }
    cell
}

/// The scenarios of `all` that `options.only` picks, each with its index in
/// `all`: the index sets the run's ports and seeds, so it is the scenario's
/// place in the whole list, never in a part of it.
#[must_use]
pub fn wanted<'a>(options: &Options, all: &'a [Scenario]) -> Vec<(usize, &'a Scenario)> {
    all.iter()
        .enumerate()
        .filter(|(_, s)| {
            options
                .only
                .as_ref()
                .is_none_or(|o| s.name.contains(o.as_str()))
        })
        .collect()
}

/// Runs a scenario's rounds on one stack under test (one round unless it
/// repeats); gives the first failing round's cell, or the last one, with the
/// rules Fictionet broke as the peer in the rounds before.
pub fn rounds(
    scenario: &Scenario,
    (index, seed): (usize, u64),
    pairing: Pairing,
    options: &Options,
    subject: &mut dyn Stack,
    go: &mut dyn FnMut(&run::Plan, &mut dyn Stack) -> Outcome,
) -> Cell {
    let total = scenario.repeat.max(1);
    let mut last = None;
    let mut broken_before = Vec::new();
    for round in 0..total {
        let mut plan = scenario.plan_round(index, seed, round);
        plan.tick_us = options.tick_us;
        plan.one_frame_per_poll = options.one_frame_per_poll;
        let outcome = go(&plan, subject);
        let mut c = cell(scenario, pairing, &outcome, options);
        c.peer_violations.append(&mut broken_before);
        if !c.passed() {
            if total > 1 {
                c.problems.insert(
                    0,
                    format!("connection {} of {total} on one stack", round + 1),
                );
            }
            return c;
        }
        broken_before.extend(c.broken_as_peer().cloned());
        last = Some(c);
    }
    last.unwrap_or_else(|| boot_failure(pairing, "no round ran"))
}

/// Runs a scenario with `run` on each of `options.seeds` link seeds.
///
/// Gives the cell of the first seed that failed, with how many did, and with
/// the rules Fictionet broke as the peer and what is not settled on the others.
pub fn over_seeds(options: &Options, run: impl FnMut(u64) -> Cell) -> Cell {
    let total = options.seeds.max(1);
    let mut cells: Vec<Cell> = (options.seed..options.seed + total).map(run).collect();
    let mut failed = 0;
    let mut peer_failed = 0;
    let mut first = 0;
    for (at, seed) in (options.seed..options.seed + total).enumerate() {
        let c = &mut cells[at];
        if !c.passed() {
            failed += 1;
            c.problems.insert(0, format!("link seed {seed}"));
        } else if c.peer_failed() {
            peer_failed += 1;
            c.peer_failure.insert(0, format!("link seed {seed}"));
        }
        for v in &mut cells[at].peer_violations {
            v.detail = format!("link seed {seed}: {}", v.detail);
        }
        for u in &mut cells[at].unsettled {
            *u = format!("link seed {seed}: {u}");
        }
        if rank(&cells[first]) < rank(&cells[at]) {
            first = at;
        }
    }
    let mut c = cells.remove(first);
    let elsewhere = cells.iter().flat_map(Cell::broken_as_peer);
    c.peer_violations.extend(elsewhere.cloned());
    c.unsettled
        .extend(cells.into_iter().flat_map(|c| c.unsettled));
    if failed > 0 {
        c.problems
            .insert(0, format!("failed with {failed} of {total} link seeds"));
    }
    if peer_failed > 0 {
        c.peer_failure.insert(
            0,
            format!("the peer failed with {peer_failed} of {total} link seeds"),
        );
    }
    c
}

/// Runs `rows` (from [`wanted`]) on an in-process pairing, each over
/// `options.seeds` link seeds.
#[must_use]
pub fn run_sim(pairing: Pairing, options: &Options, rows: &[(usize, &Scenario)]) -> Vec<Cell> {
    let (subject_kind, peer_kind) = (pairing.subject(), pairing.peer());
    let mut cells = Vec::new();
    for &(index, scenario) in rows {
        if scenario.peers == Peers::Linux {
            continue;
        }
        cells.push(over_seeds(options, |seed| {
            let subject_config = HostConfig {
                tcp: scenario.subject_tcp,
                ..subject_host(seed + index as u64)
            };
            let peer_config = HostConfig {
                tcp: scenario.peer_tcp,
                ..peer_host(seed + 1000 + index as u64)
            };
            let name = format!("{} {} seed {seed}", scenario.name, pairing.heading());
            let turns = options.turns.of(name.clone());
            let peer_turns = options.turns.of(format!("{name} the peer"));
            let mut subject = subject_kind.make(&subject_config, &turns);
            let mut go = |plan: &run::Plan, subject: &mut dyn Stack| {
                let mut peer = SimPeer::new(peer_kind.make(&peer_config, &peer_turns));
                run::run(plan, subject, &mut peer)
            };
            rounds(
                scenario,
                (index, seed),
                pairing,
                options,
                subject.as_mut(),
                &mut go,
            )
        }));
    }
    cells
}

/// The cell for a guest that did not boot.
#[must_use]
pub fn boot_failure(pairing: Pairing, error: &str) -> Cell {
    Cell {
        scenario: "boot".into(),
        pairing,
        problems: vec![format!("the guest did not boot: {error}")],
        violations: Vec::new(),
        peer_violations: Vec::new(),
        peer_failure: Vec::new(),
        peer: None,
        unsettled: Vec::new(),
        is_harness_failure: true,
        elapsed_ms: 0,
        trace: Vec::new(),
        states: String::new(),
    }
}

/// Runs `all` against Linux in a guest of its own.
#[must_use]
pub fn run_linux(
    pairing: Pairing,
    options: &Options,
    config: &VmConfig,
    all: &[Scenario],
) -> Vec<Cell> {
    let mut config = config.clone();
    config.dir = config.dir.join(pairing.short());
    let mut vm = match Vm::boot(&config) {
        Ok(vm) => vm,
        Err(e) => return vec![boot_failure(pairing, &e.to_string())],
    };
    let mut cells = Vec::new();
    for (index, scenario) in wanted(options, all) {
        let name = format!("{} {}", scenario.name, pairing.heading());
        let mut subject = pairing.subject().make(
            &subject_host(options.seed + index as u64),
            &options.turns.of(name),
        );
        let mut go = |plan: &run::Plan, subject: &mut dyn Stack| {
            let mut peer = LinuxPeer::new(&mut vm);
            run::run(plan, subject, &mut peer)
        };
        cells.push(rounds(
            scenario,
            (index, options.seed),
            pairing,
            options,
            subject.as_mut(),
            &mut go,
        ));
    }
    cells
}

/// Runs the suite; gives every cell.
#[must_use]
pub fn run_all(options: &Options) -> Vec<Cell> {
    let mut pairings: Vec<Pairing> = Vec::new();
    if options.linux.is_some() {
        pairings.extend(Pairing::against_linux());
    }
    if options.sim {
        pairings.extend(Pairing::sim());
    }
    thread::scope(|scope| {
        // Collected first, so every pairing runs at once before any is joined.
        #[allow(clippy::needless_collect, reason = "spawn all, then join")]
        let handles: Vec<_> = pairings
            .iter()
            .map(|pairing| {
                let pairing = *pairing;
                scope.spawn(move || {
                    if pairing.linux() {
                        options.linux.as_ref().map_or_else(Vec::new, |c| {
                            run_linux(pairing, options, c, &scenarios::all())
                        })
                    } else {
                        run_sim(pairing, options, &wanted(options, &scenarios::all()))
                    }
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|h| {
                h.join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    })
}

/// The table's columns, in order.
fn columns() -> Vec<Pairing> {
    let mut columns = vec![Pairing::OursLinux, Pairing::SmolLinux];
    #[cfg(feature = "lwip")]
    columns.push(Pairing::LwipLinux);
    #[cfg(feature = "formal-tcpip")]
    columns.push(Pairing::FormalLinux);
    columns.extend([Pairing::OursSmol, Pairing::SmolOurs, Pairing::OursOurs]);
    #[cfg(feature = "lwip")]
    columns.extend([
        Pairing::LwipOurs,
        Pairing::LwipSmol,
        Pairing::OursLwip,
        Pairing::SmolLwip,
    ]);
    #[cfg(feature = "freertos")]
    columns.extend([Pairing::FreertosOurs, Pairing::FreertosSmol]);
    #[cfg(all(feature = "freertos", feature = "lwip"))]
    columns.push(Pairing::FreertosLwip);
    #[cfg(feature = "freertos")]
    columns.extend([Pairing::OursFreertos, Pairing::SmolFreertos]);
    #[cfg(feature = "gvisor")]
    columns.extend([
        Pairing::GvisorOurs,
        Pairing::GvisorSmol,
        Pairing::OursGvisor,
        Pairing::SmolGvisor,
    ]);
    #[cfg(feature = "rattle")]
    columns.extend([
        Pairing::RattleOurs,
        Pairing::RattleSmol,
        Pairing::OursRattle,
        Pairing::SmolRattle,
    ]);
    #[cfg(feature = "formal-tcpip")]
    columns.extend([
        Pairing::FormalOurs,
        Pairing::FormalSmol,
        Pairing::OursFormal,
        Pairing::SmolFormal,
    ]);
    columns.push(Pairing::Linux);
    columns
}

fn mark(cell: Option<&Cell>) -> &'static str {
    cell.map_or("-", |c| match (c.passed(), c.violations.is_empty()) {
        (true, _) if c.peer_failed() => "PEER",
        (true, true) => "pass",
        (true, false) => "note",
        _ => "FAIL",
    })
}

fn render_table(out: &mut String, cells: &[Cell]) {
    let mut names: Vec<&str> = Vec::new();
    for c in cells {
        if !names.contains(&c.scenario.as_str()) {
            names.push(&c.scenario);
        }
    }
    let columns = columns();
    // As wide as the widest heading, and at least 11.
    let width = columns
        .iter()
        .map(|p| p.heading().len())
        .max()
        .unwrap_or(0)
        .max(11);
    let _ = write!(out, "{:<30}", "scenario");
    for p in &columns {
        let _ = write!(out, " {:>width$}", p.heading());
    }
    out.push('\n');
    for name in &names {
        let row: Vec<&Cell> = cells.iter().filter(|c| c.scenario == *name).collect();
        // Settings runs are many: only the ones that did not pass get a row.
        if name.starts_with("cfg:") && row.iter().all(|c| c.passed() && c.violations.is_empty()) {
            continue;
        }
        let _ = write!(out, "{name:<30}");
        for p in &columns {
            let found = row.iter().find(|c| c.pairing == *p).copied();
            let _ = write!(out, " {:>width$}", mark(found));
        }
        out.push('\n');
    }
}

fn render_cell(out: &mut String, c: &Cell, verbose: bool) {
    let _ = writeln!(
        out,
        "\n== {} [{}] ({} ms)",
        c.scenario,
        c.pairing.heading(),
        c.elapsed_ms
    );
    let _ = writeln!(out, "  states: {}", c.states);
    for p in &c.problems {
        let _ = writeln!(out, "  outcome: {p}");
    }
    for p in &c.peer_failure {
        let _ = writeln!(out, "  peer failure: {p}");
    }
    for u in &c.unsettled {
        let _ = writeln!(out, "  not settled: {u}");
    }
    let is_recovery = c.scenario.starts_with("recovery-");
    let listed = |v: &&Violation| !(is_recovery && v.rule == "measured");
    for v in c.violations.iter().filter(listed) {
        let kind = if v.must() { "rule" } else { "note" };
        let _ = writeln!(
            out,
            "  {kind} {} at {:.3} s: {}",
            v.rule,
            v.time_us as f64 / 1e6,
            v.detail
        );
    }
    if c.passed() && !c.peer_failed() {
        return;
    }
    let shown = if verbose { c.trace.len() } else { 40 };
    for line in c.trace.iter().take(shown) {
        let _ = writeln!(out, "    {line}");
    }
    if c.trace.len() > shown {
        let _ = writeln!(
            out,
            "    ... {} more frames (pcap written)",
            c.trace.len() - shown
        );
    }
}

/// What each sender did on the same path, one below the other.
fn render_recovery(out: &mut String, cells: &[Cell]) {
    let mut lines: Vec<(&str, &str, &str, &str)> = cells
        .iter()
        .filter(|c| c.scenario.starts_with("recovery-"))
        .flat_map(|c| {
            let measured = c.violations.iter().filter(|v| v.rule == "measured");
            measured.map(|v| {
                let (seed, what) = v.detail.split_once(": ").unwrap_or(("", &v.detail));
                (c.scenario.as_str(), seed, c.pairing.heading(), what)
            })
        })
        .collect();
    lines.sort_unstable();
    for (name, seed, who, what) in lines {
        let _ = writeln!(out, "{name:<32} {seed:<10} {who:<12} {what}");
    }
}

fn render_summary(out: &mut String, cells: &[Cell], started: Instant) {
    for c in cells {
        for v in &c.peer_violations {
            let kind = if v.must() { "rule" } else { "note" };
            let _ = writeln!(
                out,
                "peer {kind} {} in {} [{}]: {}",
                v.rule,
                c.scenario,
                c.pairing.heading(),
                v.detail
            );
        }
    }
    for p in columns() {
        let runs: Vec<&Cell> = cells
            .iter()
            .filter(|c| c.pairing == p && c.scenario.starts_with("cfg:"))
            .collect();
        if !runs.is_empty() {
            let bad = runs.iter().filter(|c| !c.passed()).count();
            let _ = writeln!(
                out,
                "settings [{}]: {} runs, {bad} failed",
                p.heading(),
                runs.len()
            );
        }
    }
    let (ours, others): (Vec<&Cell>, Vec<&Cell>) = cells
        .iter()
        .filter(|c| !c.is_harness_failure)
        .partition(|c| c.pairing.subject_is_ours());
    let as_peer = others.iter().filter(|c| c.fictionet_failed()).count();
    let _ = writeln!(out, "\n{:.1} s", started.elapsed().as_secs_f64());
    for (who, runs) in [
        ("other stacks under test", others),
        ("Fictionet under test", ours),
    ] {
        let failed = runs.iter().filter(|c| !c.passed()).count();
        let _ = writeln!(out, "{who}: {} runs, {failed} failed", runs.len());
    }
    let _ = writeln!(out, "Fictionet as their peer: {as_peer} failed");
    let unsettled: Vec<String> = cells
        .iter()
        .filter(|c| !c.unsettled.is_empty())
        .map(|c| format!("{} [{}]", c.scenario, c.pairing.heading()))
        .collect();
    let names = if unsettled.is_empty() {
        String::new()
    } else {
        format!(": {}", unsettled.join(", "))
    };
    let _ = writeln!(
        out,
        "not settled, ours was the peer: {} runs{names}",
        unsettled.len()
    );
}

/// The other stacks at an end of `cells`.
#[must_use]
pub fn other_stacks(cells: &[Cell]) -> Vec<Kind> {
    let mut found = Vec::new();
    for kind in cells
        .iter()
        .flat_map(|c| [Some(c.pairing.subject()), c.peer])
        .flatten()
    {
        if kind != Kind::Ours && !found.contains(&kind) {
            found.push(kind);
        }
    }
    found
}

/// How a part that runs on its own came out.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ran {
    /// Fictionet did everything right.
    Passed,
    /// It did not.
    Failed,
    /// Nothing was run, and why.
    Not(String),
}

impl From<bool> for Ran {
    fn from(is_passed: bool) -> Self {
        if is_passed {
            Self::Passed
        } else {
            Self::Failed
        }
    }
}

/// The last line of the command, and whether everything asked for ran and
/// Fictionet passed: in `cells`, whatever other stacks did there, and in the
/// parts that ran on their own.
#[must_use]
pub fn closing(cells: &[Cell], parts: &[(&str, Ran)]) -> (String, bool) {
    let mut failed = Vec::new();
    if cells.iter().any(Cell::fictionet_failed) {
        failed.push("scenarios".to_owned());
    }
    let mut not_run = Vec::new();
    for (name, ran) in parts {
        match ran {
            Ran::Passed => {}
            Ran::Failed => failed.push((*name).to_owned()),
            Ran::Not(why) => not_run.push(format!("{name} ({why})")),
        }
    }
    let mut no_guest: Vec<String> = Vec::new();
    for c in cells.iter().filter(|c| c.is_harness_failure) {
        let heading = c.pairing.heading().to_owned();
        if !no_guest.contains(&heading) {
            no_guest.push(heading);
        }
    }
    let said: Vec<String> = [
        ("Fictionet did not pass", failed),
        ("the harness failed, no guest booted for", no_guest),
        ("not run", not_run),
    ]
    .into_iter()
    .filter(|(_, names)| !names.is_empty())
    .map(|(what, names)| format!("{what}: {}", names.join(", ")))
    .collect();
    if said.is_empty() {
        return ("Fictionet passed".into(), true);
    }
    (said.join("; "), false)
}

/// The table, then every failure and note with its details.
#[must_use]
pub fn render(cells: &[Cell], started: Instant, verbose: bool) -> String {
    let mut out = String::new();
    render_table(&mut out, cells);
    for c in cells
        .iter()
        .filter(|c| !c.passed() || !c.violations.is_empty() || c.peer_failed())
    {
        render_cell(&mut out, c, verbose);
    }
    render_recovery(&mut out, cells);
    render_summary(&mut out, cells, started);
    out
}
