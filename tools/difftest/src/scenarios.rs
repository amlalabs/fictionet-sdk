//! The TCP scenarios, each a pair of applications, a link and what must
//! come out of the run, and the verdict on an outcome.

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};

use fictionet_difftest_guest::{GUEST_V4, GUEST_V6};

use crate::app::{Mode, Role, Spec};
use crate::link::{Direction, Drop, Impairment, Kind};
use crate::run::{Outcome, PeerSpec, Plan};
use crate::stack::{HostConfig, TcpOptions, TcpState};
use crate::wire::{self, Packet, Transport, flag};

/// The stack under test's Ethernet address.
pub const SUBJECT_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0x01];
/// The stack under test's IPv4 address.
pub const SUBJECT_V4: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1));
/// The stack under test's IPv6 address.
pub const SUBJECT_V6: IpAddr = IpAddr::V6(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 1));

/// The peer's address in `v6` or not.
#[must_use]
pub fn peer_ip(v6: bool) -> IpAddr {
    if v6 {
        IpAddr::from(GUEST_V6)
    } else {
        IpAddr::from(GUEST_V4)
    }
}

/// The stack under test's address in `v6` or not.
#[must_use]
pub const fn subject_ip(v6: bool) -> IpAddr {
    if v6 { SUBJECT_V6 } else { SUBJECT_V4 }
}

/// The stack under test's host settings.
#[must_use]
pub fn subject_host(seed: u64) -> HostConfig {
    HostConfig {
        mac: SUBJECT_MAC,
        addresses: vec![(SUBJECT_V4, 24), (SUBJECT_V6, 64)],
        router4: None,
        seed,
        mtu: 1500,
        tcp_sockets: crate::stack::DEFAULT_TCP_SOCKETS,
        tcp: TcpOptions::default(),
    }
}

/// An in-process peer's host settings (the guest's addresses).
#[must_use]
pub fn peer_host(seed: u64) -> HostConfig {
    HostConfig {
        mac: fictionet_difftest_guest::GUEST_MAC,
        addresses: vec![(peer_ip(false), 24), (peer_ip(true), 64)],
        router4: None,
        seed,
        mtu: 1500,
        tcp_sockets: crate::stack::DEFAULT_TCP_SOCKETS,
        tcp: TcpOptions::default(),
    }
}

/// What a run must show.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Expect {
    /// Every octet both ways, both ends clean, the connection closed.
    Clean,
    /// The stack under test's application sees a reset; the peer's ends.
    SubjectReset,
    /// The peer's application sees a reset.
    PeerReset,
    /// The stack under test's OPEN is refused (the peer resets the SYN).
    Refused,
    /// The stack under test gives up (user timeout or keep-alive) and
    /// ends CLOSED.
    SubjectGivesUp,
    /// Clean, and the stack under test sent keep-alives the peer answered.
    KeepAlives,
    /// Clean, and the stack under test went through TIME-WAIT.
    TimeWait,
    /// Clean, and the stack under test went through CLOSING (both FINs
    /// crossed).
    Simultaneous,
}

/// Where a scenario runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Peers {
    /// Linux and the in-process peers.
    All,
    /// Linux only (it needs a sysctl or socket option).
    Linux,
}

/// A TCP scenario.
#[allow(
    clippy::struct_excessive_bools,
    reason = "a scenario's switches, each named and independent"
)]
#[derive(Debug, Clone)]
pub struct Scenario {
    /// Its name.
    pub name: String,
    /// IPv6 or IPv4.
    pub v6: bool,
    /// Whether the stack under test listens (else it connects).
    pub subject_listens: bool,
    /// The stack under test's mode.
    pub subject_mode: Mode,
    /// Its socket.
    pub subject_tcp: TcpOptions,
    /// The peer's mode.
    pub peer_mode: Mode,
    /// The peer's socket.
    pub peer_tcp: TcpOptions,
    /// Linux: the MSS it announces.
    pub peer_mss: Option<u16>,
    /// Linux: keep-alives.
    pub peer_keepalive: Option<(u32, u32, u32)>,
    /// Linux: sysctls.
    pub peer_sysctls: Vec<(&'static str, &'static str)>,
    /// The peer ends with a reset.
    pub peer_close_rst: bool,
    /// The link.
    pub link: Impairment,
    /// The time limit.
    pub limit_ms: u64,
    /// What must come out.
    pub expect: Expect,
    /// Where it runs.
    pub peers: Peers,
    /// Whether the stack under test connects to a port nobody listens on.
    pub closed_port: bool,
    /// How many connections, one after another, on one stack under test.
    pub repeat: u32,
    /// The TTL (hop limit) every TCP segment of the stack under test must carry.
    pub ttl: Option<u8>,
}

impl Scenario {
    fn new(name: &str, subject_mode: Mode, peer_mode: Mode) -> Self {
        Self {
            name: name.to_owned(),
            v6: false,
            subject_listens: false,
            subject_mode,
            subject_tcp: TcpOptions::default(),
            peer_mode,
            peer_tcp: TcpOptions::default(),
            peer_mss: None,
            peer_keepalive: None,
            peer_sysctls: Vec::new(),
            peer_close_rst: false,
            link: Impairment {
                delay_us: 200,
                ..Impairment::default()
            },
            limit_ms: 20_000,
            expect: Expect::Clean,
            peers: Peers::All,
            closed_port: false,
            repeat: 1,
            ttl: None,
        }
    }

    const fn listens(mut self) -> Self {
        self.subject_listens = true;
        self
    }

    const fn v6(mut self) -> Self {
        self.v6 = true;
        self
    }

    const fn lossy(mut self, loss_ppm: u32, dup_ppm: u32, reorder_ppm: u32) -> Self {
        self.link.loss_ppm = loss_ppm;
        self.link.dup_ppm = dup_ppm;
        self.link.reorder_ppm = reorder_ppm;
        self.link.reorder_us = 3000;
        self.link.delay_us = 1000;
        self.link.spare_control = true;
        self
    }

    fn drop(mut self, direction: Direction, kind: Kind, nth: u32, count: u32) -> Self {
        self.link.drops.push(Drop {
            direction,
            kind,
            nth,
            count,
        });
        self
    }

    const fn expect(mut self, expect: Expect) -> Self {
        self.expect = expect;
        self
    }

    const fn limit(mut self, ms: u64) -> Self {
        self.limit_ms = ms;
        self
    }

    fn linux(mut self, sysctls: &[(&'static str, &'static str)]) -> Self {
        self.peers = Peers::Linux;
        self.peer_sysctls.extend_from_slice(sysctls);
        self
    }

    const fn timestamps(mut self) -> Self {
        self.subject_tcp.timestamps = true;
        self.peer_tcp.timestamps = true;
        self
    }

    /// The run of this scenario as the `index`-th, its ports from `index`.
    #[must_use]
    pub fn plan(&self, index: usize, link_seed: u64) -> Plan {
        self.plan_round(index, link_seed, 0)
    }

    /// The `round`-th of a repeated scenario's runs: a port of its own
    /// on the side that connects, the same port on a listening stack under
    /// test.
    #[must_use]
    pub fn plan_round(&self, index: usize, link_seed: u64, round: u32) -> Plan {
        let (port, sport) = if self.repeat <= 1 {
            (20_000 + (index as u16) * 4, 40_000 + (index as u16) * 4)
        } else {
            let base = (index as u16 % 5) * 1000;
            let port = if self.subject_listens {
                50_000 + base
            } else {
                50_000 + base + round as u16
            };
            (port, 56_000 + base + round as u16)
        };
        let (subject_role, peer_role) = if self.subject_listens {
            (
                Role::Listen(port),
                Role::Connect(SocketAddr::new(subject_ip(self.v6), port), sport),
            )
        } else {
            (
                Role::Connect(
                    SocketAddr::new(peer_ip(self.v6), port + u16::from(self.closed_port)),
                    sport,
                ),
                Role::Listen(port),
            )
        };
        Plan {
            subject: Spec {
                role: subject_role,
                mode: self.subject_mode,
                seed: 7 + index as u64 * 2,
                tcp: self.subject_tcp,
                close_rst: false,
            },
            peer: PeerSpec {
                role: peer_role,
                mode: self.peer_mode,
                seed: self.peer_seed(index),
                tcp: self.peer_tcp,
                mss: self.peer_mss,
                keepalive: self.peer_keepalive,
                close_rst: self.peer_close_rst,
                sysctls: self.peer_sysctls.clone(),
            },
            link: self.link.clone(),
            link_seed,
            limit_ms: self.limit_ms,
            wait_peer: !matches!(self.expect, Expect::Refused | Expect::SubjectGivesUp),
            tick_us: None,
            one_frame_per_poll: false,
        }
    }

    /// The stream the peer checks: what the stack under test sends.
    const fn peer_seed(&self, index: usize) -> u64 {
        let subject = 7 + index as u64 * 2;
        match self.subject_mode {
            Mode::Duplex(_) => subject ^ 1,
            _ => subject,
        }
    }
}

const K: u64 = 1024;

fn handshakes() -> Vec<Scenario> {
    use Direction::{In, Out};
    vec![
        Scenario::new("active-open", Mode::Source(10 * K), Mode::Sink),
        Scenario::new("passive-open", Mode::Sink, Mode::Source(10 * K)).listens(),
        Scenario::new("active-open-v6", Mode::Source(10 * K), Mode::Sink).v6(),
        Scenario::new("passive-open-v6", Mode::Sink, Mode::Source(10 * K))
            .listens()
            .v6(),
        Scenario::new("syn-lost", Mode::Source(10 * K), Mode::Sink).drop(Out, Kind::Syn, 1, 2),
        Scenario::new("synack-lost", Mode::Source(10 * K), Mode::Sink).drop(In, Kind::SynAck, 1, 1),
        Scenario::new("synack-sent-lost", Mode::Sink, Mode::Source(10 * K))
            .listens()
            .drop(Out, Kind::SynAck, 1, 1),
        Scenario::new("handshake-ack-lost", Mode::Sink, Mode::Source(10 * K)).drop(
            Out,
            Kind::PureAck,
            1,
            1,
        ),
        Scenario::new(
            "timestamps-active",
            Mode::Duplex(64 * K),
            Mode::Duplex(64 * K),
        )
        .timestamps(),
        Scenario::new(
            "timestamps-passive",
            Mode::Duplex(64 * K),
            Mode::Duplex(64 * K),
        )
        .listens()
        .timestamps(),
        Scenario::new("peer-no-timestamps", Mode::Source(64 * K), Mode::Sink)
            .linux(&[("net/ipv4/tcp_timestamps", "0")])
            .timestamps_subject_only(),
        Scenario::new("peer-no-sack", Mode::Source(256 * K), Mode::Sink)
            .lossy(20_000, 0, 0)
            .linux(&[("net/ipv4/tcp_sack", "0")]),
        Scenario::new(
            "peer-no-wscale-big-buffers",
            Mode::Duplex(512 * K),
            Mode::Duplex(512 * K),
        )
        .big_buffers()
        .linux(&[("net/ipv4/tcp_window_scaling", "0")]),
        Scenario::new("peer-mss-536", Mode::Source(64 * K), Mode::Sink).peer_mss(536),
        Scenario::new("peer-mss-536-passive", Mode::Source(64 * K), Mode::Sink)
            .listens()
            .peer_mss(536),
        Scenario::new("refused", Mode::Source(K), Mode::Sink)
            .expect(Expect::Refused)
            .refuse(),
    ]
}

fn transfers() -> Vec<Scenario> {
    vec![
        Scenario::new("bulk-out", Mode::Source(1024 * K), Mode::Sink),
        Scenario::new("bulk-in", Mode::Sink, Mode::Source(1024 * K)),
        Scenario::new("duplex", Mode::Duplex(256 * K), Mode::Duplex(256 * K)),
        Scenario::new("echo", Mode::Source(128 * K), Mode::Echo),
        Scenario::new("bulk-out-loss", Mode::Source(512 * K), Mode::Sink).lossy(20_000, 0, 0),
        Scenario::new("bulk-in-loss", Mode::Sink, Mode::Source(512 * K)).lossy(20_000, 0, 0),
        Scenario::new(
            "duplex-reorder",
            Mode::Duplex(256 * K),
            Mode::Duplex(256 * K),
        )
        .lossy(0, 0, 50_000),
        Scenario::new("duplex-gap-in", Mode::Duplex(64 * K), Mode::Duplex(64 * K)).drop(
            Direction::In,
            Kind::Data,
            2,
            1,
        ),
        Scenario::new("duplex-gap-out", Mode::Duplex(64 * K), Mode::Duplex(64 * K)).drop(
            Direction::Out,
            Kind::Data,
            2,
            1,
        ),
        Scenario::new(
            "duplex-gap-in-v6",
            Mode::Duplex(64 * K),
            Mode::Duplex(64 * K),
        )
        .v6()
        .drop(Direction::In, Kind::Data, 2, 1),
        Scenario::new("bulk-in-gap", Mode::Sink, Mode::Source(64 * K)).drop(
            Direction::In,
            Kind::Data,
            2,
            1,
        ),
        Scenario::new("duplex-dup", Mode::Duplex(256 * K), Mode::Duplex(256 * K))
            .lossy(0, 50_000, 0),
        Scenario::new(
            "duplex-all-impairments",
            Mode::Duplex(256 * K),
            Mode::Duplex(256 * K),
        )
        .lossy(10_000, 10_000, 20_000)
        .timestamps(),
        Scenario::new("bulk-v6-loss", Mode::Duplex(256 * K), Mode::Duplex(256 * K))
            .v6()
            .lossy(20_000, 0, 20_000),
        Scenario::new("big-buffers-in", Mode::Sink, Mode::Source(4096 * K)).big_buffers(),
        Scenario::new("small-rx-buffer", Mode::Sink, Mode::Source(128 * K)).subject_rx(1024),
        Scenario::new("small-peer-buffer", Mode::Source(128 * K), Mode::Sink)
            .peer_rx(2048)
            .linux(&[]),
        Scenario::new("zero-window", Mode::Source(256 * K), Mode::Hold(2000))
            .peer_rx(4096)
            .linux(&[]),
        Scenario::new("zero-window-sim", Mode::Source(256 * K), Mode::Hold(2000)).peer_rx(4096),
        Scenario::new(
            "zero-window-subject",
            Mode::Hold(2000),
            Mode::Source(256 * K),
        )
        .subject_rx(4096),
    ]
}

fn closes() -> Vec<Scenario> {
    use Direction::{In, Out};
    vec![
        Scenario::new("half-close-subject-first", Mode::Shut, Mode::Source(64 * K)),
        Scenario::new("half-close-peer-first", Mode::Source(64 * K), Mode::Shut),
        Scenario::new("simultaneous-close", Mode::Shut, Mode::Shut).expect(Expect::Simultaneous),
        Scenario::new("time-wait", Mode::Source(K), Mode::Sink).expect(Expect::TimeWait),
        Scenario::new("short-connections", Mode::Source(K), Mode::Sink).repeat(20),
        Scenario::new("short-connections-passive", Mode::Sink, Mode::Source(K))
            .listens()
            .repeat(20),
        Scenario::new("fin-lost", Mode::Source(K), Mode::Sink).drop(Out, Kind::Fin, 1, 1),
        Scenario::new("peer-fin-lost", Mode::Sink, Mode::Source(K)).drop(In, Kind::Fin, 1, 1),
        Scenario::new("peer-resets", Mode::Sink, Mode::Rst).expect(Expect::SubjectReset),
        Scenario::new(
            "peer-resets-mid-transfer",
            Mode::Source(4096 * K),
            Mode::Rst,
        )
        .expect(Expect::SubjectReset),
        Scenario::new("subject-resets", Mode::Rst, Mode::Sink).expect(Expect::PeerReset),
        Scenario::new("peer-resets-on-close", Mode::Source(64 * K), Mode::Sink)
            .peer_rst()
            .expect(Expect::SubjectReset),
    ]
}

fn timers() -> Vec<Scenario> {
    use Direction::{In, Out};
    vec![
        Scenario::new("rto-backoff", Mode::Source(16 * K), Mode::Sink)
            .drop(Out, Kind::Data, 1, 5)
            .limit(60_000),
        Scenario::new("keepalive-subject", Mode::Idle(5000), Mode::Sink)
            .keep_alive(1000)
            .expect(Expect::KeepAlives),
        Scenario::new("keepalive-peer", Mode::Sink, Mode::Idle(5000))
            .peer_keepalive((1, 1, 3))
            .linux(&[]),
        Scenario::new("keepalive-dead-peer", Mode::Idle(30_000), Mode::Sink)
            .keep_alive(1000)
            .user_timeout(5000)
            .drop(In, Kind::PureAck, 1, 1000)
            .expect(Expect::SubjectGivesUp)
            .limit(30_000),
        Scenario::new("user-timeout", Mode::Source(64 * K), Mode::Sink)
            .user_timeout(3000)
            .drop(In, Kind::PureAck, 1, 100_000)
            .expect(Expect::SubjectGivesUp)
            .limit(30_000),
    ]
}

impl Scenario {
    const fn repeat(mut self, rounds: u32) -> Self {
        self.repeat = rounds;
        self
    }

    const fn timestamps_subject_only(mut self) -> Self {
        self.subject_tcp.timestamps = true;
        self
    }

    const fn big_buffers(mut self) -> Self {
        self.subject_tcp.rx_bytes = 1 << 20;
        self.subject_tcp.tx_bytes = 1 << 20;
        self.peer_tcp.rx_bytes = 1 << 20;
        self.peer_tcp.tx_bytes = 1 << 20;
        self
    }

    const fn peer_mss(mut self, mss: u16) -> Self {
        self.peer_mss = Some(mss);
        self.peers = Peers::Linux;
        self
    }

    const fn nodelay(mut self) -> Self {
        self.subject_tcp.nagle = false;
        self
    }

    const fn subject_rx(mut self, bytes: usize) -> Self {
        self.subject_tcp.rx_bytes = bytes;
        self
    }

    const fn peer_rx(mut self, bytes: usize) -> Self {
        self.peer_tcp.rx_bytes = bytes;
        self
    }

    const fn peer_rst(mut self) -> Self {
        self.peer_close_rst = true;
        self
    }

    const fn keep_alive(mut self, ms: u64) -> Self {
        self.subject_tcp.keep_alive_ms = Some(ms);
        self
    }

    const fn peer_keepalive(mut self, k: (u32, u32, u32)) -> Self {
        self.peer_keepalive = Some(k);
        self
    }

    const fn user_timeout(mut self, ms: u64) -> Self {
        self.subject_tcp.timeout_ms = Some(ms);
        self
    }

    const fn refuse(mut self) -> Self {
        // The peer listens on another port: the stack under test's SYN
        // meets a closed port.
        self.closed_port = true;
        self
    }
}

/// Many small writes (Nagle on and off, RFC 9293 3.7.4; the sender's SWS
/// avoidance, 3.8.6.2.1), long zero windows both ways (persist and
/// reopen, 3.8.6.1), and a closed side receiving through loss.
fn more() -> Vec<Scenario> {
    vec![
        Scenario::new("small-writes-nagle", Mode::Trickle(16 * K, 10), Mode::Sink),
        Scenario::new(
            "small-writes-nodelay",
            Mode::Trickle(16 * K, 10),
            Mode::Sink,
        )
        .nodelay(),
        Scenario::new(
            "small-writes-nagle-loss",
            Mode::Trickle(32 * K, 100),
            Mode::Sink,
        )
        .lossy(20_000, 0, 0),
        Scenario::new(
            "small-writes-nodelay-v6",
            Mode::Trickle(16 * K, 100),
            Mode::Sink,
        )
        .v6()
        .nodelay(),
        Scenario::new("zero-window-long", Mode::Source(64 * K), Mode::Hold(10_000))
            .peer_rx(4096)
            .limit(40_000),
        Scenario::new(
            "zero-window-long-subject",
            Mode::Hold(10_000),
            Mode::Source(64 * K),
        )
        .subject_rx(4096)
        .limit(40_000),
        Scenario::new(
            "half-close-subject-first-loss",
            Mode::Shut,
            Mode::Source(256 * K),
        )
        .lossy(20_000, 0, 20_000),
    ]
}

/// Every TCP scenario.
#[must_use]
pub fn all() -> Vec<Scenario> {
    let mut all = handshakes();
    all.extend(transfers());
    all.extend(closes());
    all.extend(timers());
    all.extend(more());
    all
}

/// Segments the stack under test sent with the sequence number one below
/// the next one it would send, and no more than one octet: keep-alives
/// (RFC 9293 section 3.8.4).
fn subject_sent_keepalives(outcome: &Outcome) -> usize {
    let mut next: Option<u32> = None;
    let mut count = 0;
    for event in outcome
        .events
        .iter()
        .filter(|e| e.sent && e.direction == Direction::Out)
    {
        let Some(Packet::Ip(ip)) = wire::parse(&event.frame).map(|f| f.packet) else {
            continue;
        };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        let end = t.seq.wrapping_add(t.len());
        let probe = t.has(flag::ACK)
            && t.flags & (flag::SYN | flag::FIN | flag::RST) == 0
            && t.payload.len() <= 1
            && next == Some(t.seq.wrapping_add(1));
        if probe {
            count += 1;
        } else if next.is_none_or(|n| (end.wrapping_sub(n) as i32) > 0) {
            next = Some(end);
        }
    }
    count
}

const fn expected_bytes(mode: Mode) -> u64 {
    match mode {
        Mode::Source(n) | Mode::Duplex(n) | Mode::Trickle(n, _) => n,
        _ => 0,
    }
}

fn clean(scenario: &Scenario, outcome: &Outcome, problems: &mut Vec<String>) {
    let (Some(subject), Some(peer)) = (&outcome.subject, &outcome.peer) else {
        problems.push("an application never finished".into());
        return;
    };
    let echo = scenario.peer_mode == Mode::Echo;
    let subject_tx = expected_bytes(scenario.subject_mode);
    let peer_tx = if echo {
        subject_tx
    } else {
        expected_bytes(scenario.peer_mode)
    };
    if subject.err != "none" || peer.err != "none" {
        problems.push(format!(
            "ends: stack under test {}, peer {}",
            subject.err, peer.err
        ));
    }
    if subject.tx != subject_tx || subject.rx != peer_tx {
        problems.push(format!(
            "stack under test sent {} of {subject_tx}, read {} of {peer_tx}",
            subject.tx, subject.rx
        ));
    }
    if peer.rx != subject_tx || (!echo && peer.tx != peer_tx) {
        problems.push(format!(
            "peer read {} of {subject_tx}, sent {}",
            peer.rx, peer.tx
        ));
    }
    if let Some(b) = subject.bad {
        problems.push(format!("stack under test read a wrong octet at offset {b}"));
    }
    if let Some(b) = peer.bad {
        problems.push(peer_wrong_octet(b));
    }
    if !matches!(
        outcome.last_state(),
        Some(TcpState::Closed | TcpState::TimeWait)
    ) {
        problems.push(format!("ended in {:?}", outcome.last_state()));
    }
}

/// The problem of a peer whose application read a wrong octet at `offset`.
#[must_use]
pub fn peer_wrong_octet(offset: u64) -> String {
    format!("peer read a wrong octet at offset {offset}")
}

/// A TCP segment of the stack under test that left with another TTL than
/// its socket's.
fn ttl_problem(scenario: &Scenario, outcome: &Outcome) -> Option<String> {
    let ttl = scenario.ttl?;
    let wrong = outcome
        .events
        .iter()
        .filter(|e| e.sent && e.direction == Direction::Out)
        .filter_map(|e| match wire::parse(&e.frame)?.packet {
            // A reset for a segment that met no connection has no socket
            // and so the stack's own default.
            Packet::Ip(ip) if matches!(&ip.transport, Transport::Tcp(t) if !t.has(flag::RST)) => {
                Some(ip.ttl)
            }
            _ => None,
        })
        .find(|t| *t != ttl)?;
    Some(format!(
        "a TCP segment left with TTL/hop limit {wrong}, the socket's is {ttl}"
    ))
}

/// Whether the peer stalled into a zero window (the run's
/// `zero-window-stall` rule on the peer).
#[must_use]
pub fn peer_stalled(outcome: &Outcome) -> bool {
    outcome
        .violations
        .iter()
        .any(|v| v.sender == Direction::In && v.rule == "zero-window-stall")
}

/// What is wrong with `outcome` for `scenario`: empty when it passed.
#[must_use]
pub fn verdict(scenario: &Scenario, outcome: &Outcome) -> Vec<String> {
    let mut problems: Vec<String> = ttl_problem(scenario, outcome).into_iter().collect();
    problems.extend(shortfall(scenario, outcome));
    problems
}

/// What did not come out as `scenario` asks: the [`verdict`] but for the hop
/// limit, which is the sender's own whatever the other end did.
#[must_use]
pub fn shortfall(scenario: &Scenario, outcome: &Outcome) -> Vec<String> {
    let mut problems = Vec::new();
    if outcome.timed_out && outcome.still_moving {
        // Slow, not stuck: a note on the cell (see suite::cell), no verdict.
        return problems;
    }
    // A peer that stopped for good (RFC 9293 MUST-36): the hang and what
    // never arrived are its failure, not the stack under test's.
    let peer_fault = outcome.timed_out && peer_stalled(outcome);
    if outcome.timed_out && !peer_fault {
        problems.push(format!(
            "hung: limit {} ms reached in {:?}",
            scenario.limit_ms,
            outcome.last_state()
        ));
    }
    if outcome.busy_poll {
        problems
            .push("busy poll: poll_at kept asking for an immediate poll with nothing to do".into());
    }
    if let Some(e) = &outcome.open_error {
        problems.push(format!("OPEN refused by the stack: {e}"));
    }
    let subject_err = outcome.subject.as_ref().map(|r| r.err.as_str());
    let peer_err = outcome.peer.as_ref().map(|r| r.err.as_str());
    if peer_fault {
        return problems;
    }
    match scenario.expect {
        Expect::Clean | Expect::Simultaneous => clean(scenario, outcome, &mut problems),
        Expect::TimeWait => {
            clean(scenario, outcome, &mut problems);
            if !outcome.entered(TcpState::TimeWait) {
                problems.push("never entered TIME-WAIT after closing first".into());
            }
        }
        Expect::KeepAlives => {
            clean(scenario, outcome, &mut problems);
            if subject_sent_keepalives(outcome) < 3 {
                problems.push("fewer than 3 keep-alives in 5 s at a 1 s interval".into());
            }
        }
        Expect::SubjectReset => {
            if subject_err != Some("reset") {
                problems.push(format!("stack under test ended {subject_err:?}, not reset"));
            }
        }
        Expect::PeerReset => {
            if peer_err != Some("reset") {
                problems.push(format!("peer ended {peer_err:?}, not reset"));
            }
        }
        Expect::Refused => {
            if !matches!(subject_err, Some("refused" | "reset")) {
                problems.push(format!(
                    "stack under test ended {subject_err:?}, not refused"
                ));
            }
        }
        Expect::SubjectGivesUp => {
            if outcome.last_state() != Some(TcpState::Closed) {
                problems.push(format!("did not give up: ended {:?}", outcome.last_state()));
            }
        }
    }
    problems
}
