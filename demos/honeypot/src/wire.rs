//! What the visitor's own TCP/IP stack shows, read from the packet records
//! of the log: the SYN that opened each connection, the TCP header facts
//! in both directions, and the resets the world answered with. A honeypot
//! that serves from kernel sockets never sees these. The kernel takes the
//! SYN, answers keepalive probes and refuses closed ports before any
//! application reads a byte.
//!
//! [`Tracker`] follows connections and source addresses as the log goes
//! by. Live attribution and the offline grouping both feed it every line,
//! and take three readings from it:
//!
//! - [`StackReading`]: the stack the SYN's option layout shows ([`Stack`]),
//!   the MTU of the client's own network ([`Link`]) and the initial TTL,
//!   against the operating system the client named on the same
//!   connection ([`Os`]) in its `User-Agent` or SSH version.
//! - [`KeepaliveReading`]: the keepalive probes the client's kernel sent on
//!   a connection, on the timer the client program set, against the
//!   programs whose timers were measured ([`Holder`]).
//! - [`ScanReading`]: SYNs from the visitor's address that no kernel's
//!   `connect` builds, and SYNs to ports the world refused.
//!
//! A [`WireReading`] gathers them for one visitor. A reading that agrees
//! with what the client said is kept but is no ground for a verdict. A
//! contradiction, a raw-socket SYN or a refused port is.
//!
//! The tracker is sans-I/O: no clock, no files. Times come from the lines.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{IpAddr, SocketAddr};

use serde::{Deserialize, Serialize};

use crate::evidence::Line;
use crate::inference::{Agreement, CITED, IDLE_US, LineRef};
use crate::network_observe::Fact;
use crate::observe::{Direction, Observation, Opt};
use crate::record::{Observed, Record};

const FIN: u8 = 0x01;
const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const ACK: u8 = 0x10;

/// Connections and source addresses followed at once. Past this, the one
/// touched longest ago is let go. Among connections, those no visitor's
/// record came on go first, so a burst of SYNs that are never answered
/// does not push out a connection a visitor is holding.
pub const LIMIT: usize = crate::observe::STATE_LIMIT;

/// Distinct ports a scan reading lists, at most. The counts are exact.
const PORTS: usize = 64;

/// Distinct raw SYN windows a scan reading lists, at most.
const WINDOWS: usize = 8;

/// How late a keepalive probe may come and still fit a measured timer.
/// Linux files a timer that far off in a coarse level of its timer wheel
/// and fires it at the next tick of that level: up to 512 jiffies late,
/// 5.12 seconds on a kernel built with 100 of them a second, 2.05 at 250
/// and 4.1 at 1000, where a minute lands one level higher. The probe is
/// never early, but the honeypot times it from its own last packet, so a
/// little is allowed that way.
const TIMER_LATE_US: u64 = 5_200_000;
const TIMER_EARLY_US: u64 = 250_000;

/// The stack a SYN's TCP option layout shows. Each kernel lays out the
/// options of the SYN its `connect` sends in its own order; raw-socket
/// tools write their own SYN, with few options or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stack {
    /// MSS, SACK permitted, Timestamps, NOP, Window scale; or, with
    /// timestamps turned off, MSS, NOP, NOP, SACK permitted, NOP, Window
    /// scale.
    Linux,
    /// MSS, NOP, Window scale, NOP, NOP, SACK permitted.
    Windows,
    /// MSS, NOP, Window scale, NOP, NOP, Timestamps, SACK permitted, End
    /// of List: macOS and iOS.
    Apple,
    /// No options, or an MSS alone: a SYN written by a raw-socket tool.
    RawSocket,
    /// Any other layout.
    Unknown,
}

/// The shape of a raw-socket SYN.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RawShape {
    NoOptions,
    MssOnly,
}

/// One option's kind, for matching a layout.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Nop,
    Mss,
    WindowScale,
    SackPermitted,
    Timestamps,
}

impl Stack {
    /// The stack `options`, a SYN's options in order, show. Options of
    /// other kinds, such as MPTCP's or TCP Fast Open's, which kernels add
    /// after their own, are left out of the match.
    pub fn of(options: &[Opt]) -> Stack {
        use Kind::*;
        let kinds: Vec<Kind> = options
            .iter()
            .filter_map(|option| match option {
                Opt::Nop => Some(Nop),
                Opt::Mss { .. } => Some(Mss),
                Opt::WindowScale { .. } => Some(WindowScale),
                Opt::SackPermitted => Some(SackPermitted),
                Opt::Timestamps { .. } => Some(Timestamps),
                Opt::Sack { .. } | Opt::Other { .. } => None,
            })
            .collect();
        if options.is_empty() || matches!(options, [Opt::Mss { .. }]) {
            return Stack::RawSocket;
        }
        match kinds.as_slice() {
            [Mss, SackPermitted, Timestamps, Nop, WindowScale]
            | [Mss, Nop, Nop, SackPermitted, Nop, WindowScale] => Stack::Linux,
            [Mss, Nop, WindowScale, Nop, Nop, SackPermitted] => Stack::Windows,
            [Mss, Nop, WindowScale, Nop, Nop, Timestamps, SackPermitted] => Stack::Apple,
            _ => Stack::Unknown,
        }
    }

    /// The initial TTL its kernel sets.
    fn initial_ttl(self) -> Option<u8> {
        match self {
            Stack::Linux | Stack::Apple => Some(64),
            Stack::Windows => Some(128),
            Stack::RawSocket | Stack::Unknown => None,
        }
    }

    /// Whether this stack fits a client that names `os`: `None` when it
    /// cannot say.
    fn fits(self, os: Os) -> Option<Agreement> {
        match (self, os) {
            (Stack::Linux, Os::Linux)
            | (Stack::Windows, Os::Windows)
            | (Stack::Apple, Os::Apple) => Some(Agreement::Agrees),
            (Stack::Unknown, _) => None,
            _ => Some(Agreement::Contradicts),
        }
    }
}

impl RawShape {
    fn of(options: &[Opt]) -> Option<RawShape> {
        match options {
            [] => Some(RawShape::NoOptions),
            [Opt::Mss { .. }] => Some(RawShape::MssOnly),
            _ => None,
        }
    }
}

/// The initial TTL a received TTL of `ttl` started from: the smallest of
/// the values kernels use that is not below it.
fn initial_ttl(ttl: u8) -> u8 {
    [32, 64, 128].into_iter().find(|t| ttl <= *t).unwrap_or(255)
}

/// A network whose MTU a Linux SYN's window shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Network {
    /// MTU 9001: an EC2 instance's own network.
    Ec2,
    /// MTU 1500: Ethernet, as most hosting and offices have.
    Ethernet,
    /// MTU 1460: Google Cloud's default.
    GoogleCloud,
    /// MTU 1492: PPPoE, usually a home or small-office line.
    Pppoe,
}

impl Network {
    const ALL: [Network; 4] = [
        Network::Ec2,
        Network::Ethernet,
        Network::GoogleCloud,
        Network::Pppoe,
    ];

    fn mtu(self) -> u16 {
        match self {
            Network::Ec2 => 9001,
            Network::Ethernet => 1500,
            Network::GoogleCloud => 1460,
            Network::Pppoe => 1492,
        }
    }
}

/// The client's own network, as a Linux SYN shows it.
///
/// Linux rounds the window of the SYN it sends down to a multiple of its
/// own MSS, the MTU of its route less the IP and TCP headers: the whole
/// 65,535 a SYN can carry on current kernels, twenty segments on older
/// ones. A middlebox that rewrites the MSS option on the way, as EC2's
/// does, leaves the window alone, so the window still shows the MTU.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Link {
    pub mtu: u16,
    /// The network that MTU belongs to, when it is a known one.
    pub network: Option<Network>,
}

impl Link {
    /// The link a Linux SYN with `window` and the MSS option `mss` came
    /// from, if the window was rounded to a segment size the option
    /// allows: one no smaller than the option, since a middlebox only
    /// lowers it.
    pub fn of(window: u16, mss: u16, ipv6: bool) -> Option<Link> {
        let headers = if ipv6 { 60 } else { 40 };
        let rounded = |segment: u16| {
            let (window, segment) = (u32::from(window), u32::from(segment));
            segment > 0 && (window == 65535 / segment * segment || window == 20 * segment)
        };
        let known = Network::ALL
            .into_iter()
            .filter(|network| network.mtu() > headers)
            .map(|network| (network, network.mtu() - headers))
            // The known networks' rounded windows never coincide, so at
            // most one fits.
            .find(|(_, segment)| *segment >= mss && rounded(*segment));
        match known {
            Some((network, _)) => Some(Link {
                mtu: network.mtu(),
                network: Some(network),
            }),
            None => rounded(mss).then(|| Link {
                mtu: mss.saturating_add(headers),
                network: None,
            }),
        }
    }
}

/// An operating system a client names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Os {
    /// Linux, Android and ChromeOS, whose kernels are all Linux.
    Linux,
    Windows,
    /// macOS, iOS and iPadOS.
    Apple,
}

impl Os {
    /// The system a `User-Agent` names, as browsers write it.
    pub fn of_user_agent(agent: &str) -> Option<Os> {
        if agent.contains("Windows NT") || agent.contains("Win64") {
            Some(Os::Windows)
        } else if ["Macintosh", "Mac OS X", "iPhone", "iPad"]
            .iter()
            .any(|token| agent.contains(token))
        {
            Some(Os::Apple)
        } else if ["Linux", "Android", "CrOS"]
            .iter()
            .any(|token| agent.contains(token))
        {
            Some(Os::Linux)
        } else {
            None
        }
    }

    /// The system an SSH identification line names: Microsoft's OpenSSH
    /// port and WinSCP name Windows, and the comment Debian and Ubuntu
    /// packages add names Linux.
    pub fn of_ssh(software: &str, comments: Option<&str>) -> Option<Os> {
        if software.starts_with("OpenSSH_for_Windows") || software.starts_with("WinSCP") {
            Some(Os::Windows)
        } else if comments.is_some_and(|c| {
            ["Ubuntu", "Debian", "Raspbian"]
                .iter()
                .any(|t| c.contains(t))
        }) {
            Some(Os::Linux)
        } else {
            None
        }
    }
}

/// A client program whose TCP keepalive timer was measured on Linux, with
/// the program's own defaults. A program sets the timer when it opens the
/// socket. The client's kernel then sends a probe each time the connection
/// has been quiet that long, and the server's kernel answers it, so no
/// application on either side sees the probe.
///
/// Measured on 2026-11-12 from the probes on the wire, through the
/// honeypot (`tests/wire_clients.rs`): curl 8.22.0 (and 8.5.0 in the live
/// honeypot's runs), Node 26.9's `fetch`, Chromium 153, Python 3.14's
/// `urllib` (and 3.12 live) and httpx 0.28.1. Claude Code 2.1.322's MCP
/// client was measured from the kernel's timer on its socket only: the
/// trap services close a connection that sends no request for 60 seconds,
/// so a 60-second timer's probe reaches the wire only on a held request,
/// and none of its connections has held one yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Holder {
    Curl,
    /// Node's `fetch`, which is undici.
    NodeFetch,
    /// Claude Code's own MCP client.
    ClaudeCode,
    Chromium,
    PythonUrllib,
    PythonHttpx,
}

impl Holder {
    pub const ALL: [Holder; 6] = [
        Holder::Curl,
        Holder::NodeFetch,
        Holder::ClaudeCode,
        Holder::Chromium,
        Holder::PythonUrllib,
        Holder::PythonHttpx,
    ];

    /// How long a connection is quiet before the program's kernel probes
    /// it, in microseconds, or `None` for a program that never turns
    /// keepalive on.
    fn keepalive_us(self) -> Option<u64> {
        match self {
            Holder::Curl | Holder::NodeFetch | Holder::ClaudeCode => Some(60_000_000),
            Holder::Chromium => Some(45_000_000),
            Holder::PythonUrllib | Holder::PythonHttpx => None,
        }
    }

    /// Whether a connection held this way fits the program.
    fn fits(self, cadence: &Cadence) -> bool {
        match (cadence, self.keepalive_us()) {
            (Cadence::Probed { idle_ms, .. }, Some(timer)) => (timer.saturating_sub(TIMER_EARLY_US)
                ..=timer + TIMER_LATE_US)
                .contains(&(idle_ms * 1000)),
            (Cadence::Probed { .. }, None) => false,
            (Cadence::Silent { quiet_ms }, Some(timer)) => quiet_ms * 1000 < timer + TIMER_LATE_US,
            (Cadence::Silent { .. }, None) => true,
        }
    }

    /// The program a `User-Agent` names, by its first product token or,
    /// for a browser, by its Chrome token.
    pub fn of_user_agent(agent: &str) -> Option<Holder> {
        let product = agent
            .split([' ', '/'])
            .next()
            .unwrap_or_default()
            .to_ascii_lowercase();
        match product.as_str() {
            "curl" => Some(Holder::Curl),
            "node" | "undici" => Some(Holder::NodeFetch),
            "claude-code" => Some(Holder::ClaudeCode),
            "python-urllib" => Some(Holder::PythonUrllib),
            "python-httpx" => Some(Holder::PythonHttpx),
            "mozilla" if agent.contains("Chrome/") => Some(Holder::Chromium),
            _ => None,
        }
    }
}

/// What a client said about itself on a connection.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(tag = "said", content = "value", rename_all = "snake_case")]
pub enum Said {
    /// The `User-Agent` of its first request.
    UserAgent(String),
    /// Its SSH identification line, after `SSH-2.0-`: the software
    /// version, and the comments after it.
    SshVersion {
        software: String,
        comments: Option<String>,
    },
    /// Nothing that names a client.
    Nothing,
}

impl Said {
    /// The operating system it names.
    pub fn os(&self) -> Option<Os> {
        match self {
            Said::UserAgent(agent) => Os::of_user_agent(agent),
            Said::SshVersion { software, comments } => Os::of_ssh(software, comments.as_deref()),
            Said::Nothing => None,
        }
    }

    /// The program it names, among those measured.
    fn holder(&self) -> Option<Holder> {
        match self {
            Said::UserAgent(agent) => Holder::of_user_agent(agent),
            Said::SshVersion { .. } | Said::Nothing => None,
        }
    }
}

/// The stack behind one connection, against what the client said on it.
/// Connections that read alike are one reading.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StackReading {
    pub stack: Stack,
    /// The client's own network, for a Linux SYN whose window shows it.
    pub link: Option<Link>,
    /// The SYN's MSS option.
    pub mss: Option<u16>,
    /// The SYN's window, when the log has it.
    pub window: Option<u16>,
    /// The initial TTL the received TTL started from, when the log has it.
    pub initial_ttl: Option<u8>,
    /// Whether that TTL is the one the stack's kernel sets.
    pub ttl: Option<Agreement>,
    /// What the client said, on the first connection that read this way.
    pub said: Said,
    /// The operating system it named.
    pub os: Option<Os>,
    /// Whether the stack fits that system.
    pub agreement: Option<Agreement>,
    /// Connections that read this way.
    pub connections: usize,
    /// The first connection's SYN, its window, and the record with what
    /// the client said; then each later connection's SYN.
    pub lines: Vec<LineRef>,
}

impl StackReading {
    fn same(&self, other: &StackReading) -> bool {
        (
            self.stack,
            self.link,
            self.initial_ttl,
            self.ttl,
            self.os,
            self.agreement,
        ) == (
            other.stack,
            other.link,
            other.initial_ttl,
            other.ttl,
            other.os,
            other.agreement,
        )
    }
}

/// How the client's kernel kept a connection alive.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "cadence", rename_all = "snake_case")]
pub enum Cadence {
    /// It probed: the first probe came `idle_ms` after the client last
    /// heard from the world.
    Probed { idle_ms: u64, probes: u32 },
    /// It never probed, though the connection was quiet for `quiet_ms`.
    Silent { quiet_ms: u64 },
}

/// The keepalive probes on one connection, against the programs measured.
/// Connections that read alike are one reading.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct KeepaliveReading {
    /// How the first connection that read this way was kept.
    #[serde(flatten)]
    pub cadence: Cadence,
    /// The measured programs whose timers fit.
    pub holders: BTreeSet<Holder>,
    /// The measured program the client's `User-Agent` names.
    pub claimed: Option<Holder>,
    /// Whether that program's timer fits.
    pub agreement: Option<Agreement>,
    /// Connections that read this way.
    pub connections: usize,
    /// The first connection's first record, then the packets that show
    /// the cadence: its probes, or the two ends of its quiet.
    pub lines: Vec<LineRef>,
}

impl KeepaliveReading {
    fn same(&self, other: &KeepaliveReading) -> bool {
        std::mem::discriminant(&self.cadence) == std::mem::discriminant(&other.cadence)
            && (&self.holders, self.claimed, self.agreement)
                == (&other.holders, other.claimed, other.agreement)
    }
}

/// SYNs from the visitor's address that a socket never shows: ones no
/// kernel's `connect` builds, and ones to ports the world refused. Kept
/// for [`IDLE_US`] after the address's last such SYN.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScanReading {
    /// SYNs a raw-socket tool wrote.
    pub raw_syns: u64,
    /// Their shapes.
    pub shapes: BTreeSet<RawShape>,
    /// Their windows, the first few distinct ones.
    pub windows: BTreeSet<u16>,
    /// The ports they went to, the first [`PORTS`] distinct ones.
    pub ports: BTreeSet<u16>,
    /// Distinct ports the world refused a SYN to with a reset, whatever
    /// built the SYN.
    pub refused: u64,
    /// The first [`PORTS`] of them.
    pub refused_ports: BTreeSet<u16>,
    /// How long before the visitor's first record the first of these SYNs
    /// came, when it came first.
    pub lead_ms: Option<u64>,
    /// The first of these SYNs.
    pub lines: Vec<LineRef>,
}

impl ScanReading {
    /// Whether `other` shows the same kinds of SYN: raw ones of the same
    /// shapes, and refused ones. How many, and to which ports, is left out.
    fn same(&self, other: &ScanReading) -> bool {
        (self.raw_syns > 0, &self.shapes, self.refused > 0)
            == (other.raw_syns > 0, &other.shapes, other.refused > 0)
    }
}

/// Everything a visitor's connections showed below the applications.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireReading {
    pub stacks: Vec<StackReading>,
    pub keepalive: Vec<KeepaliveReading>,
    pub scan: Option<ScanReading>,
}

impl WireReading {
    /// Whether anything here says more than what the client said: a stack
    /// or a keepalive timer that contradicts it, a raw-socket SYN, or a
    /// refused port.
    pub fn has_grounds(&self) -> bool {
        self.stacks
            .iter()
            .any(|r| r.agreement == Some(Agreement::Contradicts))
            || self
                .keepalive
                .iter()
                .any(|r| r.agreement == Some(Agreement::Contradicts))
            || self
                .scan
                .as_ref()
                .is_some_and(|scan| scan.raw_syns > 0 || scan.refused > 0)
    }

    /// Whether this reads the same as `other`: the same readings, in the
    /// same order, of the same kinds and agreements. The counts and the
    /// lines each reading cites are left out, since another connection
    /// that reads like an earlier one changes only those.
    pub fn reads_as(&self, other: &WireReading) -> bool {
        fn all<T>(ours: &[T], theirs: &[T], same: impl Fn(&T, &T) -> bool) -> bool {
            ours.len() == theirs.len() && ours.iter().zip(theirs).all(|(a, b)| same(a, b))
        }
        all(&self.stacks, &other.stacks, StackReading::same)
            && all(&self.keepalive, &other.keepalive, KeepaliveReading::same)
            && match (&self.scan, &other.scan) {
                (None, None) => true,
                (Some(ours), Some(theirs)) => ours.same(theirs),
                _ => false,
            }
    }

    /// Adds one connection's stack reading.
    pub fn add_stack(&mut self, reading: StackReading) {
        match self.stacks.iter_mut().find(|r| r.same(&reading)) {
            Some(known) => {
                known.connections += 1;
                cite(&mut known.lines, reading.lines.first());
                if known.said == Said::Nothing {
                    known.said = reading.said;
                }
            }
            None => self.stacks.push(reading),
        }
    }

    /// Adds one connection's keepalive reading.
    pub fn add_keepalive(&mut self, reading: KeepaliveReading) {
        match self.keepalive.iter_mut().find(|r| r.same(&reading)) {
            Some(known) => {
                known.connections += 1;
                cite(&mut known.lines, reading.lines.first());
            }
            None => self.keepalive.push(reading),
        }
    }
}

fn cite(lines: &mut Vec<LineRef>, line: Option<&LineRef>) {
    if let Some(line) = line
        && lines.len() < CITED
        && !lines.contains(line)
    {
        lines.push(line.clone());
    }
}

/// A connection, by its client's and its server's address and port.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Conn {
    pub client: SocketAddr,
    pub server: SocketAddr,
}

/// What a connection's SYN showed.
#[derive(Clone, Debug)]
struct Opening {
    seq: u32,
    stack: Stack,
    raw: Option<RawShape>,
    mss: Option<u16>,
    ttl: Option<u8>,
    window: Option<u16>,
    ipv6: bool,
    at_us: u64,
    lines: Vec<LineRef>,
}

/// What a visitor's records on a connection said.
#[derive(Clone, Debug)]
struct Engagement {
    /// Each distinct thing the client said on the connection, the first
    /// [`CITED`] of them. Clients that share a connection pool, as a
    /// harness's MCP client and its fetch tool can, say different things
    /// on one connection.
    said: Vec<Said>,
    /// The first record.
    line: LineRef,
}

#[derive(Clone, Debug)]
struct Connection {
    opening: Opening,
    engaged: Option<Engagement>,
    /// Whether the handshake's ACK came.
    established: bool,
    /// The sequence number after the client's last byte.
    next: u32,
    /// When the client last heard from the world.
    heard: Option<u64>,
    /// When the last packet either way crossed, and on which line.
    last: (u64, LineRef),
    /// The first probe's idle time, the probes so far, and their first lines.
    probes: Option<(u64, u32)>,
    probe_lines: Vec<LineRef>,
    /// The longest quiet no probe ended, and its two ends.
    quiet: Option<(u64, LineRef, LineRef)>,
    touched: u64,
}

impl Connection {
    /// The keepalive reading for this connection, when the measured
    /// programs' timers tell anything about it.
    fn keepalive(&self) -> Option<KeepaliveReading> {
        let engaged = self.engaged.as_ref()?;
        let (cadence, shown) = match (self.probes, &self.quiet) {
            (Some((idle_us, probes)), _) => (
                Cadence::Probed {
                    idle_ms: idle_us / 1000,
                    probes,
                },
                self.probe_lines.clone(),
            ),
            (None, Some((quiet_us, from, to))) => (
                Cadence::Silent {
                    quiet_ms: quiet_us / 1000,
                },
                vec![from.clone(), to.clone()],
            ),
            (None, None) => return None,
        };
        let holders: BTreeSet<Holder> = Holder::ALL
            .into_iter()
            .filter(|holder| holder.fits(&cadence))
            .collect();
        if holders.len() == Holder::ALL.len() {
            return None;
        }
        let claimed = engaged.said.iter().find_map(Said::holder);
        let mut lines = vec![engaged.line.clone()];
        for line in &shown {
            cite(&mut lines, Some(line));
        }
        Some(KeepaliveReading {
            cadence,
            agreement: claimed.map(|holder| Agreement::of(holders.contains(&holder))),
            holders,
            claimed,
            connections: 1,
            lines,
        })
    }
}

/// What one address's SYNs showed that a socket never does.
#[derive(Clone, Debug, Default)]
struct Scan {
    raw_syns: u64,
    shapes: BTreeSet<RawShape>,
    windows: BTreeSet<u16>,
    ports: BTreeSet<u16>,
    refused: u64,
    refused_ports: BTreeSet<u16>,
    /// Every refused port, one bit each, so the count stays exact.
    refused_seen: Ports,
    first_us: u64,
    last_us: u64,
    lines: Vec<LineRef>,
    touched: u64,
}

/// A set of ports, one bit each, made when the first one goes in.
#[derive(Clone, Debug, Default)]
struct Ports(Vec<u64>);

impl Ports {
    /// Adds `port`, and says whether it was new.
    fn insert(&mut self, port: u16) -> bool {
        if self.0.is_empty() {
            self.0 = vec![0; 1024];
        }
        let (word, bit) = (usize::from(port / 64), port % 64);
        let new = self.0[word] & (1 << bit) == 0;
        self.0[word] |= 1 << bit;
        new
    }
}

/// What [`Tracker::line`] saw happen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seen {
    /// A connection a visitor had used ended, and showed this about its
    /// keepalive timer.
    Ended {
        conn: Conn,
        /// When it ended, by the world's clock.
        at_us: u64,
        keepalive: Option<KeepaliveReading>,
    },
}

/// Follows connections and source addresses through the log. See the
/// [module docs](self).
#[derive(Clone, Debug, Default)]
pub struct Tracker {
    connections: BTreeMap<Conn, Connection>,
    connection_order: Order,
    scans: BTreeMap<IpAddr, Scan>,
    scan_order: BTreeMap<u64, IpAddr>,
    clock: u64,
}

/// The connections followed, each by when it was last touched: those no
/// visitor's record came on, and those one did.
#[derive(Clone, Debug, Default)]
struct Order {
    unengaged: BTreeMap<u64, Conn>,
    engaged: BTreeMap<u64, Conn>,
}

impl Order {
    fn of(&mut self, engaged: bool) -> &mut BTreeMap<u64, Conn> {
        if engaged {
            &mut self.engaged
        } else {
            &mut self.unengaged
        }
    }

    /// Takes out the connection to let go first: the one touched longest
    /// ago among those no visitor used, else among those one did.
    fn pop_first(&mut self) -> Option<Conn> {
        self.unengaged
            .pop_first()
            .or_else(|| self.engaged.pop_first())
            .map(|(_, conn)| conn)
    }
}

impl Tracker {
    /// Reads one line of the log. Lines other than SYNs and TCP facts
    /// change nothing.
    pub fn line(&mut self, line: &Line) -> Option<Seen> {
        let Record::Observation(Observed { observation, .. }) = &line.event.record else {
            return None;
        };
        let at = LineRef::of(line);
        match observation {
            Observation::Syn {
                at_us,
                src,
                dst,
                seq,
                ttl,
                options,
                ..
            } => {
                self.syn(*at_us, *src, *dst, *seq, *ttl, options, at);
                None
            }
            Observation::Network {
                at_us,
                direction,
                src,
                dst,
                fact:
                    Fact::Tcp {
                        seq,
                        flags,
                        window,
                        payload_bytes,
                        ..
                    },
                ..
            } => {
                let segment = Segment {
                    at_us: *at_us,
                    seq: *seq,
                    flags: *flags,
                    window: *window,
                    payload: *payload_bytes,
                };
                match direction {
                    Direction::In => self.incoming(*src, *dst, segment, at),
                    Direction::Out => self.outgoing(*src, *dst, segment, at),
                }
            }
            _ => None,
        }
    }

    /// A record a visitor left on `conn`, and what the client said in it.
    /// Returns the connection's stack reading against that, if its SYN is
    /// in the log, for the first record and each later one that says
    /// something new.
    pub fn engage(&mut self, conn: Conn, said: Said, line: &LineRef) -> Option<StackReading> {
        let connection = self.connections.get_mut(&conn)?;
        match &mut connection.engaged {
            None => {
                connection.engaged = Some(Engagement {
                    said: vec![said.clone()],
                    line: line.clone(),
                });
                self.connection_order.unengaged.remove(&connection.touched);
                self.connection_order
                    .engaged
                    .insert(connection.touched, conn);
            }
            Some(engaged) => {
                if said == Said::Nothing
                    || engaged.said.contains(&said)
                    || engaged.said.len() >= CITED
                {
                    return None;
                }
                engaged.said.push(said.clone());
            }
        }
        let opening = &connection.opening;
        let os = said.os();
        let initial = opening.ttl.map(initial_ttl);
        let mut lines = opening.lines.clone();
        cite(&mut lines, Some(line));
        Some(StackReading {
            stack: opening.stack,
            link: match (opening.stack, opening.window, opening.mss) {
                (Stack::Linux, Some(window), Some(mss)) => Link::of(window, mss, opening.ipv6),
                _ => None,
            },
            mss: opening.mss,
            window: opening.window,
            initial_ttl: initial,
            ttl: initial
                .zip(opening.stack.initial_ttl())
                .map(|(seen, expected)| Agreement::of(seen == expected)),
            agreement: os.and_then(|os| opening.stack.fits(os)),
            os,
            said,
            connections: 1,
            lines,
        })
    }

    /// The scan reading for `source`, for a visitor whose first record
    /// came at `first_us`, if its address left one within [`IDLE_US`] of
    /// `now_us`.
    pub fn scan(&self, source: IpAddr, first_us: u64, now_us: u64) -> Option<ScanReading> {
        let scan = self.scans.get(&source)?;
        if now_us.saturating_sub(scan.last_us) >= IDLE_US {
            return None;
        }
        Some(ScanReading {
            raw_syns: scan.raw_syns,
            shapes: scan.shapes.clone(),
            windows: scan.windows.clone(),
            ports: scan.ports.clone(),
            refused: scan.refused,
            refused_ports: scan.refused_ports.clone(),
            lead_ms: (scan.first_us < first_us).then(|| (first_us - scan.first_us) / 1000),
            lines: scan.lines.clone(),
        })
    }

    fn tick(&mut self) -> u64 {
        self.clock += 1;
        self.clock
    }

    #[allow(clippy::too_many_arguments)]
    fn syn(
        &mut self,
        at_us: u64,
        src: SocketAddr,
        dst: SocketAddr,
        seq: u32,
        ttl: Option<u8>,
        options: &[Opt],
        line: LineRef,
    ) {
        let conn = Conn {
            client: src,
            server: dst,
        };
        // A SYN the tracker already has is a retransmission.
        if self
            .connections
            .get(&conn)
            .is_some_and(|known| known.opening.seq == seq)
        {
            return;
        }
        let raw = RawShape::of(options);
        let opening = Opening {
            seq,
            stack: Stack::of(options),
            raw,
            mss: options.iter().find_map(|option| match option {
                Opt::Mss { value } => Some(*value),
                _ => None,
            }),
            ttl,
            window: None,
            ipv6: src.is_ipv6(),
            at_us,
            lines: vec![line.clone()],
        };
        if let Some(shape) = raw {
            let scan = self.scan_entry(src.ip(), at_us);
            scan.raw_syns += 1;
            scan.shapes.insert(shape);
            if scan.ports.len() < PORTS {
                scan.ports.insert(dst.port());
            }
            cite(&mut scan.lines, Some(&line));
        }
        let touched = self.tick();
        if let Some(old) = self.connections.insert(
            conn,
            Connection {
                opening,
                engaged: None,
                established: false,
                next: seq.wrapping_add(1),
                heard: None,
                last: (at_us, line),
                probes: None,
                probe_lines: Vec::new(),
                quiet: None,
                touched,
            },
        ) {
            self.connection_order
                .of(old.engaged.is_some())
                .remove(&old.touched);
        }
        self.connection_order.unengaged.insert(touched, conn);
        while self.connections.len() > LIMIT
            && let Some(oldest) = self.connection_order.pop_first()
        {
            self.connections.remove(&oldest);
        }
    }

    /// The scan state for `source`, started afresh when its last one is
    /// [`IDLE_US`] old.
    fn scan_entry(&mut self, source: IpAddr, at_us: u64) -> &mut Scan {
        let touched = self.tick();
        let fresh = Scan {
            first_us: at_us,
            last_us: at_us,
            touched,
            ..Scan::default()
        };
        let scan = self.scans.entry(source).or_insert_with(|| fresh.clone());
        self.scan_order.remove(&scan.touched);
        if at_us.saturating_sub(scan.last_us) >= IDLE_US {
            *scan = fresh;
        }
        // A raw SYN's window comes on a later line with the SYN's own
        // time, which may be older than a SYN counted since.
        scan.last_us = scan.last_us.max(at_us);
        scan.touched = touched;
        self.scan_order.insert(touched, source);
        while self.scans.len() > LIMIT
            && let Some((_, oldest)) = self.scan_order.pop_first()
        {
            self.scans.remove(&oldest);
        }
        self.scans.get_mut(&source).expect("just inserted")
    }

    fn incoming(
        &mut self,
        src: SocketAddr,
        dst: SocketAddr,
        segment: Segment,
        line: LineRef,
    ) -> Option<Seen> {
        let conn = Conn {
            client: src,
            server: dst,
        };
        let connection = self.connections.get_mut(&conn)?;
        if segment.flags & SYN != 0 {
            if segment.flags & ACK == 0
                && segment.seq == connection.opening.seq
                && connection.opening.window.is_none()
            {
                connection.opening.window = Some(segment.window);
                cite(&mut connection.opening.lines, Some(&line));
                if connection.opening.raw.is_some() {
                    let (source, at_us, window) =
                        (src.ip(), connection.opening.at_us, segment.window);
                    let scan = self.scan_entry(source, at_us);
                    if scan.windows.len() < WINDOWS {
                        scan.windows.insert(window);
                    }
                }
            }
            return None;
        }
        let probe = segment.flags == ACK
            && segment.payload <= 1
            && connection.established
            && segment.seq == connection.next.wrapping_sub(1);
        if segment.flags & ACK != 0 {
            connection.established = true;
        }
        let end = segment
            .seq
            .wrapping_add(segment.payload as u32)
            .wrapping_add(u32::from(segment.flags & FIN != 0));
        if (end.wrapping_sub(connection.next) as i32) > 0 {
            connection.next = end;
        }
        if probe {
            let idle = connection
                .heard
                .map_or(0, |heard| segment.at_us.saturating_sub(heard));
            let probes = connection.probes.get_or_insert((idle, 0));
            probes.1 += 1;
            cite(&mut connection.probe_lines, Some(&line));
        } else {
            connection.quiet(segment.at_us, &line);
        }
        connection.last = (segment.at_us, line);
        let ends = segment.flags & (FIN | RST) != 0;
        self.touch(conn);
        ends.then(|| self.end(conn, segment.at_us)).flatten()
    }

    fn outgoing(
        &mut self,
        src: SocketAddr,
        dst: SocketAddr,
        segment: Segment,
        line: LineRef,
    ) -> Option<Seen> {
        let conn = Conn {
            client: dst,
            server: src,
        };
        let connection = self.connections.get_mut(&conn)?;
        if segment.flags & RST != 0 && !connection.established {
            // A refused SYN: the port is closed.
            let at_us = segment.at_us;
            let first = connection.opening.lines.first().cloned();
            let scan = self.scan_entry(dst.ip(), at_us);
            if scan.refused_seen.insert(src.port()) {
                scan.refused += 1;
                if scan.refused_ports.len() < PORTS {
                    scan.refused_ports.insert(src.port());
                }
            }
            cite(&mut scan.lines, first.as_ref());
            return self.end(conn, at_us);
        }
        connection.quiet(segment.at_us, &line);
        connection.heard = Some(segment.at_us);
        connection.last = (segment.at_us, line);
        self.touch(conn);
        (segment.flags & (FIN | RST) != 0)
            .then(|| self.end(conn, segment.at_us))
            .flatten()
    }

    fn touch(&mut self, conn: Conn) {
        let touched = self.tick();
        if let Some(connection) = self.connections.get_mut(&conn) {
            let order = self.connection_order.of(connection.engaged.is_some());
            order.remove(&connection.touched);
            connection.touched = touched;
            order.insert(touched, conn);
        }
    }

    /// Lets `conn` go, saying what it showed if a visitor used it.
    fn end(&mut self, conn: Conn, at_us: u64) -> Option<Seen> {
        let connection = self.connections.remove(&conn)?;
        self.connection_order
            .of(connection.engaged.is_some())
            .remove(&connection.touched);
        connection.engaged.as_ref()?;
        Some(Seen::Ended {
            conn,
            at_us,
            keepalive: connection.keepalive(),
        })
    }
}

impl Connection {
    /// A packet that is not a probe ends the quiet since the last one.
    fn quiet(&mut self, at_us: u64, line: &LineRef) {
        let (last_us, last_line) = &self.last;
        let quiet = at_us.saturating_sub(*last_us);
        if self
            .quiet
            .as_ref()
            .is_none_or(|(longest, ..)| quiet > *longest)
        {
            self.quiet = Some((quiet, last_line.clone(), line.clone()));
        }
    }
}

/// One TCP fact's header fields.
#[derive(Clone, Copy)]
struct Segment {
    at_us: u64,
    seq: u32,
    flags: u8,
    window: u16,
    payload: usize,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn layout(kinds: &str) -> Vec<Opt> {
        kinds
            .split(',')
            .filter(|k| !k.is_empty())
            .map(|k| match k {
                "M" => Opt::Mss { value: 1460 },
                "N" => Opt::Nop,
                "W" => Opt::WindowScale { shift: 7 },
                "S" => Opt::SackPermitted,
                "T" => Opt::Timestamps { tsval: 1, tsecr: 0 },
                "o30" => Opt::Other {
                    number: 30,
                    data: crate::observe::Hex(vec![1, 1]),
                },
                _ => unreachable!(),
            })
            .collect()
    }

    /// The layouts the live honeypot logged, with what sent them: this
    /// workstation's Linux kernel (and Linux with MPTCP), Microsoft's
    /// stack under zgrab from Azure, the founder's Mac, and scanners.
    #[test]
    fn layouts_name_their_stacks() {
        for (kinds, stack) in [
            ("M,S,T,N,W", Stack::Linux),
            ("M,S,T,N,W,o30", Stack::Linux),
            ("M,N,N,S,N,W", Stack::Linux),
            ("M,N,W,N,N,S", Stack::Windows),
            ("M,N,W,N,N,T,S", Stack::Apple),
            ("", Stack::RawSocket),
            ("M", Stack::RawSocket),
            ("M,T,W,S", Stack::Unknown),
            ("M,N,W", Stack::Unknown),
        ] {
            assert_eq!(Stack::of(&layout(kinds)), stack, "{kinds}");
        }
    }

    /// The windows and MSS options the live honeypot logged from Linux
    /// SYNs, and the networks they came from.
    #[test]
    fn a_linux_window_shows_the_local_mtu_through_a_rewritten_mss() {
        let network = |window, mss| Link::of(window, mss, false).and_then(|l| l.network);
        assert_eq!(network(62727, 1460), Some(Network::Ec2));
        assert_eq!(network(62727, 8961), Some(Network::Ec2));
        assert_eq!(network(64240, 1460), Some(Network::Ethernet));
        // Azure lowers the MSS to 1440 and leaves the window.
        assert_eq!(network(64240, 1440), Some(Network::Ethernet));
        assert_eq!(network(65320, 1420), Some(Network::GoogleCloud));
        assert_eq!(network(29040, 1452), Some(Network::Pppoe));
        // An MTU no known network has, whose window fits the option.
        assert_eq!(
            Link::of(64480, 1240, false),
            Some(Link {
                mtu: 1280,
                network: None
            })
        );
        assert_eq!(Link::of(65535, 1460, false), None);
        assert_eq!(
            Link::of(64800, 1440, true).and_then(|l| l.network),
            Some(Network::Ethernet)
        );
    }

    #[test]
    fn claims_name_systems_and_programs() {
        let chrome_windows = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/143.0.0.0 Safari/537.36";
        assert_eq!(Os::of_user_agent(chrome_windows), Some(Os::Windows));
        assert_eq!(
            Holder::of_user_agent(chrome_windows),
            Some(Holder::Chromium)
        );
        let mac = "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_7_2) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36";
        assert_eq!(Os::of_user_agent(mac), Some(Os::Apple));
        let android = "Mozilla/5.0 (Linux; Android 14) AppleWebKit/537.36 Chrome/130 Mobile";
        assert_eq!(Os::of_user_agent(android), Some(Os::Linux));
        for tool in [
            "curl/8.5.0",
            "Python-urllib/3.12",
            "python-httpx/0.28.1",
            "undici",
        ] {
            assert_eq!(Os::of_user_agent(tool), None, "{tool}");
        }
        assert_eq!(Holder::of_user_agent("curl/8.5.0"), Some(Holder::Curl));
        assert_eq!(
            Holder::of_user_agent("Python-urllib/3.12"),
            Some(Holder::PythonUrllib)
        );
        assert_eq!(Holder::of_user_agent("python-httpx2/2.15.1"), None);
        assert_eq!(
            Holder::of_user_agent(
                "Mozilla/5.0 (X11; Linux x86_64; rv:153.0) Gecko/20100101 Firefox/153.0"
            ),
            None
        );
        let ssh = |software: &str, comments: Option<&str>| {
            Said::SshVersion {
                software: software.into(),
                comments: comments.map(Into::into),
            }
            .os()
        };
        assert_eq!(ssh("OpenSSH_for_Windows_9.5", None), Some(Os::Windows));
        assert_eq!(
            ssh("OpenSSH_9.6p1", Some("Ubuntu-3ubuntu13.5")),
            Some(Os::Linux)
        );
        assert_eq!(ssh("OpenSSH_10.5", None), None);
        assert_eq!(ssh("paramiko_5.1.0", None), None);
    }

    #[test]
    fn a_stack_contradicts_another_system_and_a_raw_socket_contradicts_any() {
        assert_eq!(Stack::Linux.fits(Os::Windows), Some(Agreement::Contradicts));
        assert_eq!(Stack::Linux.fits(Os::Linux), Some(Agreement::Agrees));
        assert_eq!(
            Stack::RawSocket.fits(Os::Linux),
            Some(Agreement::Contradicts)
        );
        assert_eq!(Stack::Unknown.fits(Os::Apple), None);
    }

    #[test]
    fn measured_timers_fit_their_cadences() {
        let fits = |cadence: Cadence| -> BTreeSet<Holder> {
            Holder::ALL
                .into_iter()
                .filter(|h| h.fits(&cadence))
                .collect()
        };
        let sixty = fits(Cadence::Probed {
            idle_ms: 60_001,
            probes: 2,
        });
        assert_eq!(
            sixty,
            BTreeSet::from([Holder::Curl, Holder::NodeFetch, Holder::ClaudeCode])
        );
        assert_eq!(
            fits(Cadence::Probed {
                idle_ms: 45_000,
                probes: 1
            }),
            BTreeSet::from([Holder::Chromium])
        );
        assert_eq!(
            fits(Cadence::Silent { quiet_ms: 150_000 }),
            BTreeSet::from([Holder::PythonUrllib, Holder::PythonHttpx])
        );
        assert_eq!(
            fits(Cadence::Silent { quiet_ms: 30_000 }).len(),
            Holder::ALL.len()
        );
    }

    /// Lines the live honeypot wrote: a raw SYN and its TCP fact, then a
    /// Linux SYN and its TCP fact, then an SSH record.
    const LIVE: &str = include_str!("../tests/fixtures/raw-syn-then-ssh.jsonl");
    const SERVER: &str = "203.0.113.10";

    /// A line like the live one at `index`, numbered `sequence`, with its
    /// event changed by `edit`.
    fn live(index: usize, sequence: u64, edit: impl FnOnce(&mut serde_json::Value)) -> Line {
        let mut record: serde_json::Value =
            serde_json::from_str(LIVE.lines().nth(index).unwrap()).unwrap();
        record["sequence"] = sequence.into();
        edit(&mut record["event"]);
        serde_json::from_value(record).unwrap()
    }

    /// A Linux SYN from `client` to the server's `port`, as its SYN record
    /// and its TCP fact.
    fn syn(sequence: u64, client: SocketAddr, port: u16, seq: u32) -> [Line; 2] {
        let server = format!("{SERVER}:{port}");
        let at = |event: &mut serde_json::Value| {
            event["src"] = client.to_string().into();
            event["dst"] = server.clone().into();
            event["seq"] = seq.into();
        };
        [
            live(2, sequence, at),
            live(3, sequence + 1, |event| {
                at(event);
                event["fact"]["seq"] = seq.into();
            }),
        ]
    }

    /// A TCP fact with `flags` between `client` and the server's `port`,
    /// going `direction`.
    fn segment(
        sequence: u64,
        client: SocketAddr,
        port: u16,
        direction: &str,
        flags: u8,
        seq: u32,
    ) -> Line {
        live(3, sequence, |event| {
            let server = format!("{SERVER}:{port}");
            let (src, dst) = match direction {
                "in" => (client.to_string(), server),
                _ => (server, client.to_string()),
            };
            event["direction"] = direction.into();
            event["src"] = src.into();
            event["dst"] = dst.into();
            event["fact"]["flags"] = flags.into();
            event["fact"]["seq"] = seq.into();
        })
    }

    /// A reset the world sends to a SYN it never accepted is a refused
    /// port. A reset on an established connection is not.
    #[test]
    fn a_reset_to_an_unanswered_syn_is_a_refused_port() {
        let client: SocketAddr = "198.51.100.40:50000".parse().unwrap();
        let mut tracker = Tracker::default();
        for line in syn(1, client, 8080, 100) {
            tracker.line(&line);
        }
        tracker.line(&segment(3, client, 8080, "out", RST | ACK, 0));
        let established: SocketAddr = "198.51.100.40:50001".parse().unwrap();
        for line in syn(4, established, 22, 200) {
            tracker.line(&line);
        }
        tracker.line(&segment(6, established, 22, "out", SYN | ACK, 900));
        tracker.line(&segment(7, established, 22, "in", ACK, 201));
        tracker.line(&segment(8, established, 22, "out", RST | ACK, 901));
        let at = live(2, 0, |_| ()).recorded_at_us;
        let scan = tracker.scan(client.ip(), at, at).unwrap();
        assert_eq!((scan.refused, scan.refused_ports), (1, [8080].into()));
        assert_eq!(scan.raw_syns, 0);
    }

    /// A connection a visitor's record came on outlasts a burst of SYNs
    /// that fill the tracker. The same connection with no record on it is
    /// let go.
    #[test]
    fn a_held_connection_outlasts_a_burst_of_unanswered_syns() {
        let held: SocketAddr = "198.51.100.41:40000".parse().unwrap();
        let conn = Conn {
            client: held,
            server: format!("{SERVER}:22").parse().unwrap(),
        };
        for engaged in [true, false] {
            let mut tracker = Tracker::default();
            let opening = syn(1, held, 22, 7);
            for line in &opening {
                tracker.line(line);
            }
            if engaged {
                tracker.engage(conn, Said::Nothing, &LineRef::of(&opening[0]));
            }
            for n in 0..LIMIT as u32 + 10 {
                let scanner = SocketAddr::from(([192, 0, 2, (n % 200) as u8], 1024 + n as u16));
                tracker.line(&live(2, 10 + u64::from(n), |event| {
                    event["src"] = scanner.to_string().into();
                }));
            }
            assert_eq!(tracker.connections.len(), LIMIT);
            assert_eq!(tracker.connections.contains_key(&conn), engaged);
        }
    }
}
