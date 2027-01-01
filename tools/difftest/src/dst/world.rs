//! One run of a [`Scenario`].
//!
//! The stack under test and its peer (another stack in-process, on a
//! simulated clock, or Linux in the guest, in real time) joined by a link that applies the scenario's chaos, outages, MTU
//! and SYN option stripping, with the network's forged segments, ICMP
//! errors and crafted UDP datagrams injected on time. Every application of
//! the stack under test runs its script; the peer's run their modes.

use std::collections::BTreeMap;
use std::net::{IpAddr, Ipv6Addr, SocketAddr};
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{GUEST_MAC, fill, mismatch};

use super::echo;
use super::edge::{Edge, EdgeLog};
use super::frames::{self, Piece, Seg};
use super::judge::TENTATIVE_US;
use super::plan::{
    Act, Chaos, Conn, Event as NetEvent, Forge, Fragments, Icmp, Net, Open, Rng, Scenario, Strip,
    TimeWaitSyn, To, Udp, When, flood_port,
};
use super::strays::Stray;
use crate::app::{App, Mode, NO_SOURCE, Report, Role, Spec};
use crate::link::Direction;
use crate::monitor::{Event, Monitor, Violation};
use crate::run::parse_report;
use crate::scenarios::{SUBJECT_MAC, peer_ip, subject_ip};
use crate::stack::{Stack, TcpSetting, TcpState};
use crate::vm::Vm;
use crate::wire::{self, Packet, Transport, flag};

/// The address the network's routers send ICMP errors from.
#[must_use]
pub fn router_ip(v6: bool) -> IpAddr {
    if v6 {
        IpAddr::from([0xfd00, 0, 0, 0, 0, 0, 0, 0xfe])
    } else {
        IpAddr::from([10, 0, 0, 254])
    }
}

/// The port the network's crafted UDP datagrams come from.
pub const UDP_SOURCE_PORT: u16 = 9;

/// The port of UDP item `i` of a scenario.
#[must_use]
pub fn udp_port(scenario: &Scenario, i: usize) -> u16 {
    let base = scenario.conns.first().map_or(40_000, |c| c.subject_port);
    base.wrapping_add(200 + i as u16)
}

/// The stream the stack under test sends on `conn` (the guest's source
/// and trickle modes read `seed + 1000` back).
#[must_use]
pub const fn subject_send_seed(conn: &Conn, linux: bool) -> u64 {
    match conn.peer.mode {
        Mode::Source(_) | Mode::Trickle(..) if linux => conn.seed + 1000,
        _ => conn.seed,
    }
}

/// The stream the stack under test must read on `conn`, if the peer sends.
#[must_use]
pub const fn subject_recv_seed(conn: &Conn, linux: bool) -> Option<u64> {
    match conn.peer.mode {
        Mode::Source(_) | Mode::Trickle(..) => Some(conn.seed),
        Mode::Duplex(_) => Some(conn.seed ^ 1),
        Mode::Echo => Some(subject_send_seed(conn, linux)),
        _ => None,
    }
}

/// What the stack under test's application on one connection did and saw.
#[allow(
    clippy::struct_excessive_bools,
    reason = "what one application saw, each an independent observation"
)]
#[derive(Debug, Clone, Default)]
pub struct SubjectSide {
    /// Its socket, once opened.
    pub socket: Option<usize>,
    /// The error its OPEN gave.
    pub open_error: Option<String>,
    /// States and when each was entered.
    pub states: Vec<(i64, TcpState)>,
    /// Octets the stack took to send.
    pub tx: u64,
    /// Octets the script asked to send.
    pub want: u64,
    /// Octets read.
    pub rx: u64,
    /// The first octet read that was not the stream's.
    pub bad: Option<u64>,
    /// Whether the peer's FIN was read.
    pub fin: bool,
    /// The state CLOSE was called in.
    pub closed_in: Option<TcpState>,
    /// Whether that CLOSE was a script action (not the close at the end).
    pub script_close: bool,
    /// The state ABORT was called in.
    pub aborted_in: Option<TcpState>,
    /// Settings the stack does not have per socket.
    pub unsupported: Vec<TcpSetting>,
    /// When the connection was over for this side.
    pub done_at: Option<i64>,
    /// When it dials again, once a dial was refused (`dials_again`).
    again_at: i64,
    pause_until: i64,
    chunk: usize,
    fired: Vec<bool>,
    scheduled: Vec<(i64, usize)>,
    ahead: crate::app::Ahead,
}

impl SubjectSide {
    /// The last state.
    #[must_use]
    pub fn state(&self) -> Option<TcpState> {
        self.states.last().map(|(_, s)| *s)
    }

    /// When an action of the script ran (µs), if its state was entered.
    #[must_use]
    pub fn ran_at(&self, when: When) -> Option<i64> {
        match when {
            When::At(t) => Some(t),
            When::OnState(state, after) => self
                .states
                .iter()
                .find(|(_, s)| *s == state)
                .map(|(t, _)| t + after),
        }
    }

    /// Notes the socket's state at `now`.
    fn record(&mut self, now: i64, state: TcpState) {
        if self.state() != Some(state) {
            self.states.push((now, state));
        }
    }

    /// Whether it ever was in `state`.
    #[must_use]
    pub fn entered(&self, state: TcpState) -> bool {
        self.states.iter().any(|(_, s)| *s == state)
    }

    /// Whether the connection was ever synchronized on this side.
    #[must_use]
    pub fn synchronized(&self) -> bool {
        self.states.iter().any(|(_, s)| {
            !matches!(
                s,
                TcpState::Closed | TcpState::Listen | TcpState::SynSent | TcpState::SynReceived
            )
        })
    }
}

/// An injection the network made, and what the wire showed at the time.
#[derive(Debug, Clone)]
pub struct Injected {
    /// When.
    pub at: i64,
    /// What.
    pub net: Net,
    /// Whether the receiver had sent an ACK without SYN on the connection
    /// by then (it had entered a synchronized state).
    pub receiver_synchronized: bool,
    /// The flags of a replayed segment.
    pub replay_flags: Option<u8>,
    /// Whether the forged sequence number lay inside the receiver's last
    /// advertised window (RSTs and SYNs).
    pub in_window: bool,
}

/// What a UDP item gave.
#[derive(Debug, Clone, Default)]
pub struct UdpSide {
    /// The datagram's octets as sent (after any checksum fix-up).
    pub payload: Vec<u8>,
    /// Other octets an overlapping fragment could leave in it.
    pub alternative: Option<Vec<u8>>,
    /// Datagrams the receiver's socket got.
    pub got: Vec<Vec<u8>>,
    /// Linux: datagrams its socket counted (the guest reports a count).
    pub linux_count: Option<u64>,
    /// The sender's refusal.
    pub refused: Option<String>,
    /// Whether the stack under test sent an ICMP port unreachable about it.
    pub port_unreachable: bool,
}

/// What a run gave.
#[allow(
    clippy::struct_excessive_bools,
    reason = "what a run gave, each an independent observation"
)]
#[derive(Debug, Default)]
pub struct Outcome {
    /// Per connection: the stack under test's side.
    pub subject: Vec<SubjectSide>,
    /// Per connection: the peer application's report.
    pub peer: Vec<Option<Report>>,
    /// Per connection: the peer's start error.
    pub peer_error: Vec<Option<String>>,
    /// Why the peer did not start at all, if it did not.
    pub peer_start: Option<String>,
    /// When the machine stopped a run in real time, and went on (`STALL_US`).
    pub stalled: Option<(i64, i64)>,
    /// The words of a guest's setup its kernel has no setting for.
    pub unknown: Vec<String>,
    /// Per connection: whether the peer's connection is over.
    pub peer_ended: Vec<bool>,
    /// Per UDP item.
    pub udp: Vec<UdpSide>,
    /// The injections made.
    pub injected: Vec<Injected>,
    /// Every frame sent and delivered.
    pub events: Vec<Event>,
    /// Lines for injected frames (for the printed trace).
    pub injected_lines: Vec<(i64, String)>,
    /// Rules frames broke.
    pub violations: Vec<Violation>,
    /// Retransmission series of the stack under test whose gaps did not grow.
    pub flat_backoff: Vec<(u32, Vec<i64>)>,
    /// Whether the stack under test busy-polled.
    pub busy_poll: bool,
    /// When it started to (the first of the run of spins).
    pub busy_poll_at: Option<i64>,
    /// What the no-hangs checker saw ([`crate::nohangs`]); `busy_poll` is
    /// whether it found the clause broken.
    pub no_hangs: crate::nohangs::Counts,
    /// Whether the limit came first.
    pub timed_out: bool,
    /// A connection that reached [`LOOP_CAP`] or [`FRAME_CAP`]; the run
    /// stopped there.
    pub flood: Option<Flood>,
    /// The turn cap that stopped the run.
    pub turn_stop: Option<TurnStop>,
    /// Scenario time at the end (µs).
    pub elapsed: i64,
    /// MTU changes, by time.
    pub mtu_changes: Vec<(i64, u16)>,
    /// Outages (start, end).
    pub outages: Vec<(i64, i64)>,
    /// Whether the peer runs in real time (Linux).
    pub real_time: bool,
    /// What a Linux peer's reassembly queues held at the end of the run,
    /// IPv4 and IPv6, in octets (`/proc/net/sockstat` FRAG, `sockstat6`
    /// FRAG6: the guest's `frags`).
    pub peer_frag_memory: Option<(u64, u64)>,
    /// The peer's listeners answer every SYN with a SYN cookie (Linux's
    /// `tcp_syncookies` at 2).
    pub syn_cookies: bool,
    /// The path MTU a Linux peer keeps whatever the network says
    /// (`ip route ... mtu lock`).
    pub peer_locked_mtu: Option<u64>,
    /// Per connection: what the round 11 middlebox did.
    pub edge: Vec<EdgeLog>,
    /// Round 14: the Neighbor Advertisements that answered the stack under
    /// test's duplicate address detection: when, and for which address.
    pub dad_answers: Vec<(i64, Ipv6Addr)>,
    /// The IP fragments the stack under test received, as received (after
    /// the round 12 network carried a segment as several frames): when,
    /// source, destination, identification, offset, data octets, More
    /// Fragments.
    pub fragments_in: Vec<InFragment>,
    /// When the stack under test's first poll of an instant left frames in
    /// its device (a receive budget, as Linux's NAPI budget): what it sent
    /// then answers frames delivered earlier, not those still waiting.
    pub rx_deferred: Vec<i64>,
    /// The same of the peer: when its run of an instant left frames in its
    /// device.
    pub peer_rx_deferred: Vec<i64>,
}

/// An IP fragment the stack under test received.
pub type InFragment = (i64, IpAddr, IpAddr, u32, u32, usize, bool);

/// Frames one connection may send (both ends together) in one run.
///
/// Past this many the run stops, before its frame log exhausts memory, and is
/// reported as stopped. A plan asks for [`super::plan::SEGMENT_CAP`] full
/// segments a direction at most.
pub const FRAME_CAP: u64 = 250_000;

/// Frames all the connections of one run may send.
///
/// A run keeps each frame twice, sent and delivered, until it is judged:
/// dozens of connections below [`FRAME_CAP`] took 17 GB (903440). Past this
/// many the run stops as at [`FRAME_CAP`].
pub const RUN_CAP: u64 = 600_000;

/// Octets in the frames all the connections of one run may send: past this
/// many the run stops as at [`RUN_CAP`].
pub const RUN_OCTET_CAP: u64 = 128 << 20;

/// Frames one connection may send (both ends together) with no new octet
/// sent or acknowledged.
///
/// A window resent whole and acknowledged segment by segment stays well
/// under this; past it the two ends are answering each other's segments.
pub const LOOP_CAP: u64 = 100_000;

/// Turns of the event loop one simulated run may take.
///
/// A turn that finds a wake already due moves the clock 1 us, so a stack
/// whose next poll is always now would take one for every microsecond up to
/// the scenario's limit. A run that moves data reaches [`RUN_CAP`] first.
pub const TURN_CAP: u64 = 5_000_000;

/// A run stopped at [`TURN_CAP`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TurnStop {
    /// When (us).
    pub at: i64,
    /// Whether the stack under test, and the peer, asked to be polled at
    /// once in the last turn.
    pub due: (bool, bool),
}

/// How long a run in real time may go without its loop, which waits 2 ms at
/// a time: past it the machine stopped the run (a signal, a suspend), and
/// every timer and answer is late by that much.
const STALL_US: i64 = 2_000_000;

/// What one connection has sent.
#[derive(Debug, Clone, Copy, Default)]
struct FrameCount {
    /// Frames from the stack under test, and from the peer.
    subject: u64,
    peer: u64,
    /// Octets in the frames of both.
    octets: u64,
    /// Frames with a new octet sent or acknowledged, and frames since the
    /// last of them.
    moved: u64,
    still: u64,
    /// The highest sequence number and ACK each end sent.
    high: [Option<(u32, u32)>; 2],
}

/// A connection that stopped the run.
#[derive(Debug, Clone, Copy)]
pub struct Flood {
    /// The connection.
    pub conn: usize,
    /// When it reached a cap (µs).
    pub at: i64,
    /// Frames the stack under test sent on it.
    pub subject: u64,
    /// Frames the peer sent on it.
    pub peer: u64,
    /// Those of both with a new octet sent or acknowledged.
    pub moved: u64,
    /// Whether it is in a loop: [`LOOP_CAP`] frames without progress, or
    /// [`FRAME_CAP`] with a tenth of them progress at most. Else it was
    /// moving its data when it reached [`FRAME_CAP`].
    pub looped: bool,
}

/// Counts a sent TCP frame against its connection; the connection's index
/// once it is in a loop.
fn count_frame(
    counts: &mut [FrameCount],
    scenario: &Scenario,
    direction: Direction,
    frame: &[u8],
) -> Option<usize> {
    let (sport, dport, _) = tcp_ports(frame)?;
    let ports = if direction == Direction::Out {
        (sport, dport)
    } else {
        (dport, sport)
    };
    // By both ports: a listener's connections share the subject's.
    let i = scenario
        .conns
        .iter()
        .position(|c| (c.subject_port, c.peer_port) == ports)
        .or_else(|| {
            scenario
                .conns
                .iter()
                .position(|c| c.subject_port == ports.0)
        })?;
    let c = &mut counts[i];
    c.octets += frame.len() as u64;
    let high = if direction == Direction::Out {
        c.subject += 1;
        &mut c.high[0]
    } else {
        c.peer += 1;
        &mut c.high[1]
    };
    c.still += 1;
    if let Some(wire::Frame {
        packet: Packet::Ip(ip),
        ..
    }) = wire::parse(frame)
        && let Transport::Tcp(t) = &ip.transport
        && !t.has(flag::RST)
    {
        let end = t.seq.wrapping_add(t.len());
        let after = |a: u32, b: u32| (a.wrapping_sub(b) as i32) > 0;
        // A SYN starts the numbers again and is no progress.
        if t.has(flag::SYN) || high.is_none() {
            *high = Some((end, t.ack));
        } else if let Some((seq, ack)) = high
            && (after(end, *seq) || after(t.ack, *ack))
        {
            if after(end, *seq) {
                *seq = end;
            }
            if after(t.ack, *ack) {
                *ack = t.ack;
            }
            c.moved += 1;
            c.still = 0;
        }
    }
    let total = c.subject + c.peer;
    (c.still >= LOOP_CAP || total >= FRAME_CAP && c.moved * 10 <= total).then_some(i)
}

/// The connection that stops the run, once one reached [`FRAME_CAP`] or all
/// together [`RUN_CAP`] or [`RUN_OCTET_CAP`]: the one with the most frames.
fn full(counts: &[FrameCount]) -> Option<usize> {
    let frames = |c: &FrameCount| c.subject + c.peer;
    let most = (0..counts.len()).max_by_key(|&i| frames(&counts[i]))?;
    let all: u64 = counts.iter().map(frames).sum();
    let octets: u64 = counts.iter().map(|c| c.octets).sum();
    (frames(&counts[most]) >= FRAME_CAP || all >= RUN_CAP || octets >= RUN_OCTET_CAP)
        .then_some(most)
}

/// The other end.
pub trait Peer {
    /// Its name in the table.
    fn name(&self) -> String;
    /// Before the clock starts: sockets that must be listening first.
    ///
    /// # Errors
    ///
    /// The peer could not be prepared.
    fn prepare(&mut self, scenario: &Scenario) -> Result<(), String>;
    /// Starts the peer's side of `conn` (an active open).
    ///
    /// # Errors
    ///
    /// The peer refused.
    fn connect(&mut self, index: usize, conn: &Conn, scenario: &Scenario) -> Result<(), String>;
    /// Gives the peer a frame.
    fn deliver(&mut self, frame: &[u8]);
    /// Runs the peer at `now`.
    fn advance(&mut self, now: i64, out: &mut Vec<Vec<u8>>);
    /// When it next needs to run (simulated peers).
    fn wake_at(&mut self, now: i64) -> Option<i64>;
    /// The report of `conn`'s application, once done.
    fn report(&mut self, index: usize) -> Option<Report>;
    /// Whether the peer is done with `conn` (reported, or never connected).
    fn ended(&mut self, index: usize, subject_synchronized: bool) -> bool;
    /// UDP datagrams its socket of item `i` got.
    fn udp_got(&mut self, index: usize) -> (Vec<Vec<u8>>, Option<u64>);
    /// Whether the peer's UDP items are all answered.
    fn udp_done(&mut self) -> bool;
    /// Frames its device holds that no poll has taken yet (simulated
    /// peers).
    fn rx_pending(&self) -> Option<usize> {
        None
    }
    /// Real time: waits for a frame up to `wait`.
    fn wait(&mut self, wait: Duration);
    /// Whether it runs in real time.
    fn real_time(&self) -> bool;
    /// The floor the test set for the size of its segments
    /// ([`Monitor::peer_min_snd_mss`]).
    fn min_snd_mss(&self) -> Option<u64> {
        None
    }
}

/// An in-process stack as the peer.
pub struct SimPeer {
    stack: Box<dyn Stack>,
    apps: Vec<Option<App>>,
    udp: BTreeMap<usize, usize>,
    got: BTreeMap<usize, Vec<Vec<u8>>>,
}

impl SimPeer {
    /// A peer on `stack`.
    #[must_use]
    pub fn new(stack: Box<dyn Stack>) -> Self {
        Self {
            stack,
            apps: Vec::new(),
            udp: BTreeMap::new(),
            got: BTreeMap::new(),
        }
    }
}

const fn spec(conn: &Conn, role: Role) -> Spec {
    Spec {
        role,
        mode: conn.peer.mode,
        seed: conn.seed,
        tcp: conn.peer.tcp,
        close_rst: conn.peer.close_rst,
    }
}

impl Peer for SimPeer {
    fn name(&self) -> String {
        match self.stack.name() {
            "fictionet" => "ours".into(),
            "smoltcp" => "smol".into(),
            other => other.into(),
        }
    }

    fn prepare(&mut self, scenario: &Scenario) -> Result<(), String> {
        self.apps = (0..scenario.conns.len()).map(|_| None).collect();
        for (i, c) in scenario.conns.iter().enumerate() {
            if c.open == Open::SubjectConnects {
                let app = App::start(self.stack.as_mut(), spec(c, Role::Listen(c.peer_port)));
                if let Some(e) = &app.open_error {
                    return Err(format!("conn {i} listen: {e}"));
                }
                self.apps[i] = Some(app);
            }
        }
        for (i, u) in scenario.udp.iter().enumerate() {
            if let Udp::Outbound { open: true, .. } = u.udp {
                let socket = self.stack.udp_socket(udp_port(scenario, i));
                self.udp.insert(i, socket);
            }
        }
        Ok(())
    }

    fn connect(&mut self, index: usize, conn: &Conn, _: &Scenario) -> Result<(), String> {
        let remote = SocketAddr::new(subject_ip(conn.v6), conn.subject_port);
        let app = App::start(
            self.stack.as_mut(),
            spec(conn, Role::Connect(remote, conn.peer_port)),
        );
        let error = app.open_error.clone();
        self.apps[index] = Some(app);
        error.map_or(Ok(()), Err)
    }

    fn deliver(&mut self, frame: &[u8]) {
        self.stack.receive(frame.to_vec());
    }

    fn rx_pending(&self) -> Option<usize> {
        self.stack.rx_pending()
    }

    fn advance(&mut self, now: i64, out: &mut Vec<Vec<u8>>) {
        self.stack.poll(now, out);
        for app in self.apps.iter_mut().flatten() {
            app.step(self.stack.as_mut(), now);
        }
        for (item, socket) in &self.udp {
            while let Some((d, _)) = self.stack.udp_recv(*socket) {
                self.got.entry(*item).or_default().push(d);
            }
        }
        self.stack.poll(now, out);
    }

    fn wake_at(&mut self, now: i64) -> Option<i64> {
        self.stack.poll_at(now)
    }

    fn report(&mut self, index: usize) -> Option<Report> {
        self.apps
            .get(index)?
            .as_ref()
            .and_then(|a| a.report().cloned())
    }

    fn ended(&mut self, index: usize, _: bool) -> bool {
        let Some(Some(app)) = self.apps.get(index) else {
            return true;
        };
        let state = self.stack.tcp_state(app.socket());
        if app.report().is_some() {
            return matches!(state, TcpState::Closed | TcpState::TimeWait);
        }
        // Never connected: still listening, or back to CLOSED from SYN-SENT
        // or SYN-RECEIVED without ever being synchronized.
        app.progress() == (0, 0) && matches!(state, TcpState::Listen | TcpState::Closed)
    }

    fn udp_got(&mut self, index: usize) -> (Vec<Vec<u8>>, Option<u64>) {
        (self.got.get(&index).cloned().unwrap_or_default(), None)
    }

    fn udp_done(&mut self) -> bool {
        true
    }

    fn wait(&mut self, _: Duration) {}

    fn real_time(&self) -> bool {
        false
    }
}

/// The Linux guest as the peer.
pub struct LinuxPeer<'a> {
    vm: &'a mut Vm,
    ids: Vec<Option<u64>>,
    reports: Vec<Option<Report>>,
    udp_ids: BTreeMap<usize, u64>,
    udp_reports: BTreeMap<usize, Report>,
    inbox: Vec<Vec<u8>>,
    timeout_ms: u64,
    /// The words of the setup this guest's kernel has no setting for.
    pub unknown: Vec<String>,
}

impl<'a> LinuxPeer<'a> {
    /// The guest `vm` as the peer.
    pub fn new(vm: &'a mut Vm) -> Self {
        vm.flush_frames();
        Self {
            vm,
            ids: Vec::new(),
            reports: Vec::new(),
            udp_ids: BTreeMap::new(),
            udp_reports: BTreeMap::new(),
            inbox: Vec::new(),
            timeout_ms: 10_000,
            unknown: Vec::new(),
        }
    }

    fn command(&self, conn: &Conn, role: Role) -> String {
        let command = crate::run::guest_command(
            &crate::run::PeerSpec {
                role,
                mode: conn.peer.mode,
                seed: conn.seed,
                tcp: conn.peer.tcp,
                mss: conn.peer.mss,
                keepalive: None,
                close_rst: conn.peer.close_rst,
                sysctls: Vec::new(),
            },
            self.timeout_ms,
        );
        self.vm.setup.socket(&command, conn.peer.mode, role)
    }

    fn ready(&mut self, id: u64, what: &str) -> Result<(), String> {
        let start = Instant::now();
        while !self.vm.ready(id) {
            if let Some(answer) = self.vm.done(id) {
                return Err(format!("{what}: {answer}"));
            }
            if start.elapsed() > Duration::from_secs(5) {
                return Err(format!("{what}: no answer"));
            }
            std::thread::sleep(Duration::from_micros(200));
        }
        Ok(())
    }
}

impl Peer for LinuxPeer<'_> {
    fn name(&self) -> String {
        "linux".into()
    }

    fn prepare(&mut self, scenario: &Scenario) -> Result<(), String> {
        self.timeout_ms = (scenario.limit / 1000) as u64;
        let timestamps = scenario
            .conns
            .first()
            .is_some_and(|c| c.peer.tcp.timestamps);
        let sysctls: [(&str, String); 11] = [
            ("net/ipv4/tcp_timestamps", u8::from(timestamps).to_string()),
            ("net/ipv4/tcp_sack", "1".into()),
            ("net/ipv4/tcp_window_scaling", "1".into()),
            ("net/ipv4/tcp_syn_retries", "6".into()),
            ("net/ipv4/tcp_synack_retries", "5".into()),
            ("net/ipv4/tcp_retries2", "15".into()),
            ("net/ipv4/tcp_ecn", "2".into()),
            ("net/ipv4/tcp_no_metrics_save", "1".into()),
            ("net/ipv4/route/flush", "1".into()),
            ("net/ipv4/icmp_ratelimit", "0".into()),
            ("net/ipv6/icmp/ratelimit", "0".into()),
        ];
        for (key, value) in sysctls {
            self.vm
                .run(
                    &format!("sysctl key={key} value={value}"),
                    Duration::from_secs(5),
                )
                .ok_or("sysctl: no answer")?;
        }
        // What this kernel does not know stays as it is, and is said.
        let setup = self.vm.setup.clone();
        self.unknown = setup.apply(self.vm, timestamps)?;
        self.ids = vec![None; scenario.conns.len()];
        self.reports = vec![None; scenario.conns.len()];
        for (i, c) in scenario.conns.iter().enumerate() {
            if c.open == Open::SubjectConnects {
                let id = self.vm.command(&self.command(c, Role::Listen(c.peer_port)));
                self.ids[i] = Some(id);
                self.ready(id, "listen")?;
            }
        }
        for (i, u) in scenario.udp.iter().enumerate() {
            let (Udp::Outbound {
                v6,
                size,
                open: true,
            }
            | Udp::Inbound {
                v6,
                size,
                open: true,
                ..
            }) = u.udp
            else {
                continue;
            };
            let seed = udp_seed(scenario, i);
            let id = self.vm.command(&format!(
                "udp recv port={} size={size} seed={seed} count=2 timeout_ms={} v6={}",
                udp_port(scenario, i),
                self.timeout_ms.min(8000),
                u8::from(v6)
            ));
            self.ready(id, "udp recv")?;
            self.udp_ids.insert(i, id);
        }
        Ok(())
    }

    fn connect(&mut self, index: usize, conn: &Conn, _: &Scenario) -> Result<(), String> {
        let remote = SocketAddr::new(subject_ip(conn.v6), conn.subject_port);
        let id = self
            .vm
            .command(&self.command(conn, Role::Connect(remote, conn.peer_port)));
        self.ids[index] = Some(id);
        Ok(())
    }

    fn deliver(&mut self, frame: &[u8]) {
        self.vm.send_frame(frame);
    }

    fn advance(&mut self, _: i64, out: &mut Vec<Vec<u8>>) {
        out.append(&mut self.inbox);
        while let Some(frame) = self.vm.recv_frame(Duration::from_micros(1)) {
            out.push(frame);
        }
        for (i, id) in self.ids.iter().enumerate() {
            if self.reports[i].is_none()
                && let Some(id) = id
                && let Some(answer) = self.vm.done(*id)
            {
                self.reports[i] = Some(parse_report(&answer));
            }
        }
        for (i, id) in &self.udp_ids {
            if !self.udp_reports.contains_key(i)
                && let Some(answer) = self.vm.done(*id)
            {
                self.udp_reports.insert(*i, parse_report(&answer));
            }
        }
    }

    fn wake_at(&mut self, _: i64) -> Option<i64> {
        None
    }

    fn report(&mut self, index: usize) -> Option<Report> {
        self.reports.get(index).cloned().flatten()
    }

    fn ended(&mut self, index: usize, subject_synchronized: bool) -> bool {
        self.ids.get(index).is_none_or(Option::is_none)
            || self.reports.get(index).is_some_and(Option::is_some)
            || !subject_synchronized
    }

    fn udp_got(&mut self, index: usize) -> (Vec<Vec<u8>>, Option<u64>) {
        (
            Vec::new(),
            self.udp_reports.get(&index).map(|r| r.rx).or_else(|| {
                // No socket on the port: nothing could be delivered.
                (!self.udp_ids.contains_key(&index)).then_some(0)
            }),
        )
    }

    fn udp_done(&mut self) -> bool {
        self.udp_ids
            .keys()
            .all(|i| self.udp_reports.contains_key(i))
    }

    fn wait(&mut self, wait: Duration) {
        if let Some(frame) = self.vm.recv_frame(wait) {
            self.inbox.push(frame);
        }
    }

    fn real_time(&self) -> bool {
        true
    }

    fn min_snd_mss(&self) -> Option<u64> {
        self.vm.setup.number("min_snd_mss", &self.unknown)
    }
}

/// The seed of UDP item `i`'s payload.
#[must_use]
pub const fn udp_seed(scenario: &Scenario, i: usize) -> u64 {
    scenario.seed.wrapping_mul(31).wrapping_add(i as u64) % 1_000_000 + 7
}

struct Flight {
    due: i64,
    order: u64,
    frame: Vec<u8>,
    /// What the log shows when it is delivered: the router's fragments
    /// show nothing but the last, which shows the packet they carry (so
    /// the monitor reads the segment its receiver reassembles).
    shown: Shown,
}

/// How a delivered frame is logged.
#[derive(Clone)]
enum Shown {
    /// As itself.
    Itself,
    /// Not at all (a router's fragment before the last).
    Nothing,
    /// As this frame (a router's last fragment: the packet whole).
    As(Vec<u8>),
}

/// The link with the scenario's impairments.
struct Link {
    chaos: Chaos,
    rng: Rng,
    order: u64,
    queues: [Vec<Flight>; 2],
    outages: Vec<(i64, i64, Option<Direction>)>,
    mtu: usize,
    strips: Vec<(u16, u16, Direction, Strip)>,
    /// ICMP errors the link's router owes: (direction, frame).
    owed: Vec<(Direction, Vec<u8>)>,
    /// Round 13: the peer's segments that lose their `TSopt` on the way
    /// to the stack under test, per connection.
    ts_strips: Vec<TsStrip>,
}

/// Round 13: `TSopt` taken off the first sending of every `every`-th
/// segment the peer sends after its SYN (RFC 7323 3.2).
#[derive(Debug, Clone)]
struct TsStrip {
    conn: usize,
    ports: (u16, u16),
    every: u32,
    seen: u32,
    sent: Vec<(u32, usize)>,
    stripped: u32,
}

/// Writes NOPs over the `TSopt` of a segment that is no SYN or RST;
/// gives whether there was one.
fn strip_tsopt(frame: &mut [u8]) -> bool {
    let Some(v) = frames::view(frames::ip_of(frame)) else {
        return false;
    };
    let at = frames::ETH + v.header;
    if frame.len() < at + 20 || frame[at + 13] & (flag::SYN | flag::RST) != 0 {
        return false;
    }
    strip_options(
        frame,
        Strip {
            timestamps: true,
            wscale: false,
            sack: false,
        },
    )
}

const fn index(d: Direction) -> usize {
    match d {
        Direction::Out => 0,
        Direction::In => 1,
    }
}

/// The other direction.
#[must_use]
pub const fn other(d: Direction) -> Direction {
    match d {
        Direction::Out => Direction::In,
        Direction::In => Direction::Out,
    }
}

/// Writes NOPs over the options `strip` names in a SYN's TCP header.
fn strip_options(frame: &mut [u8], strip: Strip) -> bool {
    let Some(v) = frames::view(frames::ip_of(frame)) else {
        return false;
    };
    let at = frames::ETH + v.header;
    if frame.len() < at + 20 {
        return false;
    }
    let data_off = usize::from(frame[at + 12] >> 4) * 4;
    let end = (at + data_off).min(frame.len());
    let mut i = at + 20;
    let mut changed = false;
    while i < end {
        match frame[i] {
            0 => break,
            1 => i += 1,
            kind => {
                let Some(&len) = frame.get(i + 1) else { break };
                let len = usize::from(len).max(2);
                let hit = (kind == 8 && strip.timestamps)
                    || (kind == 3 && strip.wscale)
                    || (kind == 4 && strip.sack);
                if hit {
                    for b in frame.iter_mut().skip(i).take(len.min(end - i)) {
                        *b = 1;
                    }
                    changed = true;
                }
                i += len;
            }
        }
    }
    if changed {
        // The TCP checksum again.
        frame[at + 16] = 0;
        frame[at + 17] = 0;
        let tcp_len = frame.len() - at;
        let check = !(wire::sum(wire::pseudo(v.src, v.dst, 6, tcp_len), &frame[at..]) as u16);
        frame[at + 16..at + 18].copy_from_slice(&check.to_be_bytes());
    }
    changed
}

pub(super) fn tcp_ports(frame: &[u8]) -> Option<(u16, u16, u8)> {
    let v = frames::view(frames::ip_of(frame))?;
    if v.protocol != 6 || v.fragment {
        return None;
    }
    let t = frames::ETH + v.header;
    let b = frame.get(t..t + 14)?;
    Some((
        u16::from_be_bytes([b[0], b[1]]),
        u16::from_be_bytes([b[2], b[3]]),
        b[13],
    ))
}

/// Whether a frame's ports, read without parsing the rest, are not `c`'s:
/// the judge's scans of one connection pass over it.
#[must_use]
pub fn of_other_ports(frame: &[u8], c: &Conn) -> bool {
    tcp_ports(frame).is_some_and(|(from, to, _)| {
        (from, to) != (c.subject_port, c.peer_port) && (from, to) != (c.peer_port, c.subject_port)
    })
}

impl Link {
    fn chaotic(&self, now: i64, frame: &[u8]) -> bool {
        // Only TCP and IP fragments of the stack's own: resolution, ICMP
        // and UDP are spared, so what is judged there is the stack's.
        now < self.chaos.until && tcp_ports(frame).is_some()
    }

    fn out_now(&self, now: i64, d: Direction) -> bool {
        self.outages
            .iter()
            .any(|(s, e, w)| now >= *s && now < *e && w.is_none_or(|w| w == d))
    }

    fn enqueue(&mut self, d: Direction, due: i64, frame: Vec<u8>) {
        self.enqueue_shown(d, due, frame, Shown::Itself);
    }

    fn enqueue_shown(&mut self, d: Direction, due: i64, frame: Vec<u8>, shown: Shown) {
        self.order += 1;
        self.queues[index(d)].push(Flight {
            due,
            order: self.order,
            frame,
            shown,
        });
    }

    fn draw(&mut self, ppm: u32) -> bool {
        ppm > 0 && self.rng.next() % 1_000_000 < u64::from(ppm)
    }

    /// Strips configured SYN options from `frame` if it is a SYN without ACK
    /// matching a connection's strip rule in direction `d`.
    fn strip_syn(&self, d: Direction, frame: &mut [u8]) {
        if let Some((sport, dport, flags)) = tcp_ports(frame)
            && flags & (flag::SYN | flag::ACK) == flag::SYN
        {
            for &(from, to, way, strip) in &self.strips {
                if way == d && from == sport && to == dport {
                    strip_options(frame, strip);
                }
            }
        }
    }

    /// Puts `frame` on the link going `d` at `now`; gives whether it was lost.
    #[allow(clippy::too_many_lines, reason = "each thing the link does, in order")]
    fn send(&mut self, d: Direction, now: i64, mut frame: Vec<u8>) -> bool {
        // Only a SYN without ACK: its receiver then sees no offer, and its
        // SYN,ACK offers nothing back (RFC 7323 2.2, 3.2; RFC 2018 2), so
        // both ends agree the options are off.
        self.strip_syn(d, &mut frame);
        if d == Direction::In
            && let Some((sport, dport, flags)) = tcp_ports(&frame)
            && flags & (flag::SYN | flag::RST) == 0
            && let Some(st) = self
                .ts_strips
                .iter_mut()
                .find(|st| st.ports == (sport, dport))
        {
            let p = frames::ip_of(&frame);
            let key = frames::view(p).map_or((0, 0), |v| {
                let t = v.header;
                let seq = u32::from_be_bytes([p[t + 4], p[t + 5], p[t + 6], p[t + 7]]);
                (seq, p.len() - t)
            });
            if !st.sent.contains(&key) {
                st.sent.push(key);
                st.seen += 1;
                if st.seen % st.every.max(1) == 0 && strip_tsopt(&mut frame) {
                    st.stripped += 1;
                }
            }
        }
        if tcp_ports(&frame).is_some() && self.out_now(now, d) {
            return true;
        }
        let packet = frames::ip_of(&frame);
        if packet.len() > self.mtu
            && let Some(v) = frames::view(packet)
        {
            if v.src.is_ipv4() && !v.df {
                let macs = (frame[6..12].to_vec(), frame[..6].to_vec());
                let mut src = [0u8; 6];
                let mut dst = [0u8; 6];
                src.copy_from_slice(&macs.0);
                dst.copy_from_slice(&macs.1);
                let pieces = frames::refragment_v4(packet, self.mtu);
                let last = pieces.len().saturating_sub(1);
                for (k, piece) in pieces.into_iter().enumerate() {
                    let f = frames::ethernet(src, dst, &piece);
                    let shown = if k == last {
                        Shown::As(frame.clone())
                    } else {
                        Shown::Nothing
                    };
                    self.enqueue_shown(d, now + self.chaos.delay_us, f, shown);
                }
                return false;
            }
            let v6 = v.src.is_ipv6();
            let (kind, rest) = if v6 {
                ((2, 0), self.mtu as u32)
            } else {
                ((3, 4), self.mtu as u32)
            };
            let icmp = frames::icmp_error(router_ip(v6), v.src, kind, rest, packet);
            let mut src = [0u8; 6];
            let mut dst = [0u8; 6];
            src.copy_from_slice(&frame[..6]);
            dst.copy_from_slice(&frame[6..12]);
            self.owed
                .push((other(d), frames::ethernet(src, dst, &icmp)));
            return true;
        }
        let chaotic = self.chaotic(now, &frame);
        if chaotic && self.draw(self.chaos.loss_ppm) {
            return true;
        }
        let mut due = now + self.chaos.delay_us;
        if chaotic && self.chaos.jitter_us > 0 {
            due += (self.rng.next() % (self.chaos.jitter_us as u64 + 1)) as i64;
        }
        if chaotic && self.draw(self.chaos.hold_ppm) {
            due += self.chaos.hold_us;
        }
        if chaotic && self.draw(self.chaos.dup_ppm) {
            self.enqueue(d, due + 1, frame.clone());
        }
        self.enqueue(d, due, frame);
        false
    }

    /// The frames due by `now` going `d`, each with how it is logged.
    fn due(&mut self, d: Direction, now: i64) -> Vec<(Vec<u8>, Shown)> {
        let q = &mut self.queues[index(d)];
        q.sort_by_key(|f| (f.due, f.order));
        let n = q.iter().take_while(|f| f.due <= now).count();
        q.drain(..n).map(|f| (f.frame, f.shown)).collect()
    }

    fn next_due(&self) -> Option<i64> {
        self.queues.iter().flatten().map(|f| f.due).min()
    }
}

/// What the wire showed of one direction of a connection.
#[derive(Debug, Clone, Default)]
pub(super) struct WireSide {
    snd_max: Option<u32>,
    last: Option<(u32, u32, u16)>,
    synchronized: bool,
    pub(super) frames: Vec<Vec<u8>>,
}

fn wire_side(events: &[Event], d: Direction, sport: u16, dport: u16) -> WireSide {
    let mut w = WireSide::default();
    for e in events.iter().filter(|e| e.sent && e.direction == d) {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = f.packet else { continue };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        if (t.sport, t.dport) != (sport, dport) {
            continue;
        }
        let end = t.seq.wrapping_add(t.len());
        if w.snd_max.is_none_or(|m| (end.wrapping_sub(m) as i32) > 0) {
            w.snd_max = Some(end);
        }
        if t.has(flag::ACK) && !t.has(flag::SYN) && !t.has(flag::RST) {
            w.synchronized = true;
        }
        w.last = Some((t.seq, t.ack, t.window));
        w.frames.push(e.frame.clone());
    }
    w
}

/// How long after its script ends an application waits for its connection
/// to come up and its writes to be taken before it closes anyway.
pub const FINISH_US: i64 = 60_000_000;

/// How long an application waits before it dials again (`dials_again`).
const DIAL_AGAIN_US: i64 = 10_000;

/// Whether an application whose dial was refused with `error` at `now` dials
/// again: its host's IPv6 address is still under duplicate address detection,
/// so there is no source for the connection yet (RFC 4862 5.4; `connect` on
/// Linux gives `EADDRNOTAVAIL`). Every other refusal is the dial's result.
fn dials_again(conn: &Conn, now: i64, error: &str) -> bool {
    conn.v6 && now < TENTATIVE_US && error == NO_SOURCE
}

/// The stack under test's applications.
struct Apps<'s> {
    scenario: &'s Scenario,
    sides: Vec<SubjectSide>,
    linux: bool,
    /// What every read reads into.
    buffer: Vec<u8>,
}

impl Apps<'_> {
    fn new(scenario: &Scenario, linux: bool) -> Apps<'_> {
        Apps {
            scenario,
            sides: scenario
                .conns
                .iter()
                .map(|c| SubjectSide {
                    chunk: 65_536,
                    fired: vec![false; c.actions.len()],
                    ..SubjectSide::default()
                })
                .collect(),
            linux,
            buffer: vec![0; 65_536],
        }
    }

    fn act(&mut self, stack: &mut dyn Stack, i: usize, act: Act, now: i64) {
        let side = &mut self.sides[i];
        let Some(socket) = side.socket else { return };
        let state = stack.tcp_state(socket);
        match act {
            Act::Send(n) => {
                if side.closed_in.is_none() && side.aborted_in.is_none() {
                    side.want += n;
                }
            }
            Act::PauseRead(ms) => side.pause_until = now + (ms as i64) * 1000,
            Act::ReadChunk(k) => side.chunk = k.max(1),
            Act::Close => {
                if side.closed_in.is_none() && side.aborted_in.is_none() {
                    side.closed_in = Some(state);
                    side.script_close = true;
                    stack.tcp_close(socket);
                }
            }
            Act::Abort => {
                if side.aborted_in.is_none() {
                    side.aborted_in = Some(state);
                    stack.tcp_abort(socket);
                }
            }
            Act::Set(s) => {
                if !stack.tcp_set(socket, s) {
                    side.unsupported.push(s);
                }
            }
        }
    }

    fn open(&mut self, stack: &mut dyn Stack, i: usize, now: i64) {
        let conn = &self.scenario.conns[i];
        let socket = stack.tcp_socket(&conn.tcp);
        let result = match conn.open {
            Open::SubjectListens => stack.tcp_listen(socket, conn.subject_port),
            _ => stack.tcp_connect(
                socket,
                SocketAddr::new(peer_ip(conn.v6), conn.peer_port),
                conn.subject_port,
            ),
        };
        let side = &mut self.sides[i];
        if let Err(e) = &result
            && dials_again(conn, now, e)
        {
            side.again_at = now + DIAL_AGAIN_US;
            return;
        }
        side.socket = Some(socket);
        side.open_error = result.err();
    }

    fn write(&mut self, stack: &mut dyn Stack, i: usize) {
        let seed = subject_send_seed(&self.scenario.conns[i], self.linux);
        let side = &mut self.sides[i];
        let Some(socket) = side.socket else { return };
        // Octets the stack took and then dropped with a connection it
        // returned to LISTEN were never sent: the application writes them
        // again, to the listener's next connection.
        side.tx = side.tx.saturating_sub(stack.tcp_abandoned(socket));
        if side.aborted_in.is_some() || side.closed_in.is_some() {
            return;
        }
        while side.tx < side.want {
            let n = (side.want - side.tx).min(16_384) as usize;
            let taken = stack.tcp_send(socket, side.ahead.octets(seed, side.tx, n));
            if taken == 0 {
                return;
            }
            side.tx += taken as u64;
        }
    }

    fn read(&mut self, stack: &mut dyn Stack, i: usize, now: i64) {
        let expect = subject_recv_seed(&self.scenario.conns[i], self.linux);
        let finishing = now >= self.scenario.finish_at;
        let side = &mut self.sides[i];
        let Some(socket) = side.socket else { return };
        if now < side.pause_until && !finishing {
            return;
        }
        let buffer = &mut self.buffer[..side.chunk.min(65_536)];
        loop {
            match stack.tcp_recv(socket, buffer) {
                crate::stack::Received::Data(n) => {
                    if side.bad.is_none() {
                        let at =
                            expect.map_or(Some(0), |seed| mismatch(seed, side.rx, &buffer[..n]));
                        if let Some(at) = at {
                            side.bad = Some(side.rx + at as u64);
                        }
                    }
                    side.rx += n as u64;
                    if !finishing && side.chunk < 65_536 {
                        return;
                    }
                }
                crate::stack::Received::Finished => {
                    side.fin = true;
                    return;
                }
                crate::stack::Received::Nothing | crate::stack::Received::Invalid => return,
            }
        }
    }

    /// Runs every application at `now` (after a poll).
    #[allow(
        clippy::too_many_lines,
        reason = "every application's script, connection by connection"
    )]
    fn step(&mut self, stack: &mut dyn Stack, now: i64) {
        let scripting = now < self.scenario.finish_at;
        for i in 0..self.sides.len() {
            let conn = &self.scenario.conns[i];
            if self.sides[i].socket.is_none() {
                if now >= conn.open_at.max(self.sides[i].again_at) {
                    self.open(stack, i, now);
                } else {
                    continue;
                }
            }
            let Some(socket) = self.sides[i].socket else {
                continue;
            };
            let state = stack.tcp_state(socket);
            self.sides[i].record(now, state);
            if scripting {
                for (k, a) in conn.actions.iter().enumerate() {
                    if self.sides[i].fired[k] {
                        continue;
                    }
                    match a.when {
                        When::At(t) if now >= t => {
                            self.sides[i].fired[k] = true;
                            self.act(stack, i, a.act, now);
                        }
                        When::OnState(s, delay) => {
                            if let Some((t, _)) =
                                self.sides[i].states.iter().find(|(_, x)| *x == s).copied()
                            {
                                if now >= t + delay {
                                    self.sides[i].fired[k] = true;
                                    self.act(stack, i, a.act, now);
                                } else if !self.sides[i].scheduled.iter().any(|(_, j)| *j == k) {
                                    self.sides[i].scheduled.push((t + delay, k));
                                }
                            }
                        }
                        When::At(_) => {}
                    }
                }
            }
            self.write(stack, i);
            self.read(stack, i, now);
            let side = &mut self.sides[i];
            if !scripting && side.closed_in.is_none() && side.aborted_in.is_none() {
                // The end of the script closes once the connection is up
                // (or over) and the writes are in, or after a minute.
                let state = stack.tcp_state(socket);
                let up = !matches!(
                    state,
                    TcpState::Listen | TcpState::SynSent | TcpState::SynReceived
                );
                let drained = side.tx >= side.want || state == TcpState::Closed;
                if (up && drained) || now >= self.scenario.finish_at + FINISH_US {
                    side.closed_in = Some(stack.tcp_state(socket));
                    stack.tcp_close(socket);
                }
            }
            let state = stack.tcp_state(socket);
            side.record(now, state);
            if side.done_at.is_none()
                && !scripting
                && (side.closed_in.is_some() || side.aborted_in.is_some())
                && matches!(state, TcpState::Closed | TcpState::TimeWait)
            {
                side.done_at = Some(now);
            }
        }
    }

    fn next_wake(&self, now: i64) -> Option<i64> {
        let mut t: Vec<i64> = Vec::new();
        for (i, side) in self.sides.iter().enumerate() {
            let conn = &self.scenario.conns[i];
            if side.socket.is_none() {
                t.push(conn.open_at.max(side.again_at));
            }
            if side.pause_until > now {
                t.push(side.pause_until);
            }
            for (k, a) in conn.actions.iter().enumerate() {
                if !side.fired[k]
                    && let When::At(at) = a.when
                {
                    t.push(at);
                }
            }
            t.extend(
                side.scheduled
                    .iter()
                    .filter(|(_, k)| !side.fired[*k])
                    .map(|(at, _)| *at),
            );
        }
        t.push(self.scenario.finish_at);
        t.push(self.scenario.finish_at + FINISH_US);
        t.into_iter().filter(|x| *x > now).min()
    }

    fn done(&self) -> bool {
        self.sides.iter().all(|s| s.done_at.is_some())
    }
}

/// The fragment identification of UDP item `i`'s datagram (IPv4 keeps
/// its low 16 bits).
#[must_use]
pub const fn udp_fragment_id(scenario: &Scenario, i: usize) -> u32 {
    (scenario.seed as u32) ^ (i as u32).wrapping_mul(0x9e37)
}

/// Round 14: where an inbound UDP datagram addressed `to` goes: its IP
/// destination and its link destination.
#[must_use]
pub fn astray_dst(to: To, v6: bool) -> (IpAddr, [u8; 6]) {
    match (to, v6) {
        (To::Own, _) => (subject_ip(v6), SUBJECT_MAC),
        (To::Other, false) => (IpAddr::from([10, 0, 0, 77]), SUBJECT_MAC),
        (To::Other, true) => (IpAddr::from([0xfd00, 0, 0, 0, 0, 0, 0, 0x77]), SUBJECT_MAC),
        (To::Broadcast, false) => (IpAddr::from([255, 255, 255, 255]), [0xff; 6]),
        (To::Broadcast, true) => (
            IpAddr::from([0xff02, 0, 0, 0, 0, 0, 0, 1]),
            [0x33, 0x33, 0, 0, 0, 1],
        ),
        (To::Multicast, false) => (
            IpAddr::from([239, 1, 2, 3]),
            [0x01, 0x00, 0x5e, 0x01, 0x02, 0x03],
        ),
        (To::Multicast, true) => (
            IpAddr::from([0xff1e, 0, 0, 0, 0, 0, 1, 2]),
            [0x33, 0x33, 0, 1, 0, 2],
        ),
        (To::LinkBroadcast, _) => (subject_ip(v6), [0xff; 6]),
    }
}

/// Round 14: the Neighbor Advertisement a node holding `target` sends.
///
/// It answers another node's duplicate address detection (RFC 4862 5.4.3,
/// RFC 4861 7.2.4: to all-nodes, Override set, Solicited clear, hop limit
/// 255, with its link-layer address).
#[must_use]
pub fn dad_answer(target: Ipv6Addr) -> Vec<u8> {
    const HOLDER_MAC: [u8; 6] = [0x02, 0, 0, 0, 0, 0x99];
    let src = IpAddr::from([0xfe80, 0, 0, 0, 0, 0, 0, 0x99]);
    let dst = IpAddr::from([0xff02, 0, 0, 0, 0, 0, 0, 1]);
    let mut body = target.octets().to_vec();
    body.extend_from_slice(&[2, 1]);
    body.extend_from_slice(&HOLDER_MAC);
    let mut packet = frames::icmp_error(src, dst, (136, 0), 0x2000_0000, &body);
    packet[7] = 255;
    frames::ethernet(HOLDER_MAC, [0x33, 0x33, 0, 0, 0, 1], &packet)
}

/// The target of a duplicate address detection Neighbor Solicitation (from
/// the unspecified address, RFC 4862 5.4.2) in `frame`.
fn dad_target(frame: &[u8]) -> Option<Ipv6Addr> {
    let f = wire::parse(frame)?;
    let Packet::Ip(ip) = f.packet else {
        return None;
    };
    let Transport::Icmp {
        kind: 135, body, ..
    } = ip.transport
    else {
        return None;
    };
    if ip.src != IpAddr::from(Ipv6Addr::UNSPECIFIED) {
        return None;
    }
    let t: [u8; 16] = body.get(4..20)?.try_into().ok()?;
    Some(Ipv6Addr::from(t))
}

pub(super) fn ip_frame_for(to_subject: bool, packet: &[u8]) -> Vec<u8> {
    if to_subject {
        frames::ethernet(GUEST_MAC, SUBJECT_MAC, packet)
    } else {
        frames::ethernet(SUBJECT_MAC, GUEST_MAC, packet)
    }
}

/// Frames to send with how long after the item's time each goes, the
/// payload, and the payload an overlapping fragment could leave.
type UdpFrames = (Vec<(i64, Vec<u8>)>, Vec<u8>, Option<Vec<u8>>);

/// A fragment plan applied: the pieces, when each goes (us, piece index)
/// in sending order, and the payload other overlapping octets could leave.
pub(crate) type FragmentSchedule = (Vec<Piece>, Vec<(i64, usize)>, Option<Vec<u8>>);

/// The UDP datagram of item `i` cut into the frames the network sends, each
/// with how long after the item's time it goes; also its payload and the
/// payload an overlapping fragment could leave.
fn udp_frames(scenario: &Scenario, i: usize, to_subject: bool) -> UdpFrames {
    let Udp::Inbound {
        v6,
        to,
        size,
        checksum,
        fragments: plan,
        ..
    } = scenario.udp[i].udp
    else {
        return (Vec::new(), Vec::new(), None);
    };
    let (src, dst) = if to_subject {
        (peer_ip(v6), astray_dst(to, v6).0)
    } else {
        (subject_ip(v6), peer_ip(v6))
    };
    let ip_frame_for = |to_subject: bool, packet: &[u8]| {
        if to_subject {
            frames::ethernet(GUEST_MAC, astray_dst(to, v6).1, packet)
        } else {
            ip_frame_for(false, packet)
        }
    };
    let mut payload = vec![0u8; size];
    fill(udp_seed(scenario, i), 0, &mut payload);
    let datagram = frames::udp(
        (src, UDP_SOURCE_PORT),
        (dst, udp_port(scenario, i)),
        &payload,
        checksum,
    );
    let payload = datagram[8..].to_vec();
    let Some(plan) = plan else {
        let packet = frames::ip_packet(src, dst, 17, &datagram, frames::Ip4::default());
        return (vec![(0, ip_frame_for(to_subject, &packet))], payload, None);
    };
    let id = udp_fragment_id(scenario, i);
    let (pieces, schedule, alternative) = fragment_schedule(&datagram, &plan);
    let packets = frames::fragments(src, dst, 17, id, &pieces);
    let out = schedule
        .iter()
        .map(|&(at, k)| (at, ip_frame_for(to_subject, &packets[k])))
        .collect();
    (out, payload, alternative)
}

/// The pieces fragment plan `plan` cuts `datagram` (the UDP header and
/// payload) into, and when each goes (us after the item's time, with the
/// piece's index), in sending order; also the payload an overlapping
/// fragment with other octets could leave. The run sends these; the judge
/// replays them (`judge::copies`).
#[allow(
    clippy::too_many_lines,
    reason = "the fragment plan applied step by step"
)]
pub(crate) fn fragment_schedule(datagram: &[u8], plan: &Fragments) -> FragmentSchedule {
    let mut pieces = frames::cut(datagram, plan.size);
    let mut alternative = None;
    let mut overlap_at = None;
    if let Some((k, same)) = plan.overlap {
        // An extra fragment from the middle of piece `k` (in 8-octet
        // units) past its end into the next, or, for the last piece, from
        // before it: it overlaps, and is never an exact copy of one piece.
        let k = k.min(pieces.len() - 1);
        let p = &pieces[k];
        let total = datagram.len();
        let half = (p.data.len() / 2 / 8) * 8;
        let (start, end) = if k + 1 < pieces.len() {
            (p.offset + half, (p.offset + p.data.len() + 8).min(total))
        } else {
            (p.offset.saturating_sub(8), total)
        };
        let mut data = datagram[start..end].to_vec();
        if !same {
            // Other octets in the payload only: the UDP header stays.
            for (at, b) in (start..end).zip(data.iter_mut()) {
                if at >= 8 {
                    *b ^= 0x5a;
                }
            }
            let mut alt = datagram.to_vec();
            alt[start..end].copy_from_slice(&data);
            alternative = Some(alt[8..].to_vec());
        }
        if end > start {
            pieces.push(Piece {
                offset: start,
                data,
                more: end < total,
            });
            overlap_at = Some(pieces.len() - 1);
        }
    }
    if plan.odd_middle && pieces.len() > 1 {
        let k = (plan.size % (pieces.len() - 1)).min(pieces.len() - 2);
        if pieces[k].more && pieces[k].data.len() > 1 {
            pieces[k].data.pop();
        }
    }
    let count = pieces.len();
    let mut order: Vec<usize> = (0..count).collect();
    match plan.order {
        0 => {}
        1 => order.reverse(),
        s => {
            let mut r = Rng::new(s);
            for j in (1..count).rev() {
                let k = (r.next() % (j as u64 + 1)) as usize;
                order.swap(j, k);
            }
        }
    }
    // The overlapping fragment never arrives last: after the datagram is
    // whole it would only begin another reassembly (RFC 5722 4 discards
    // during reassembly).
    if let Some(ov) = overlap_at
        && order.last() == Some(&ov)
        && order.len() > 1
    {
        let n = order.len();
        order.swap(n - 1, n - 2);
    }
    if let Some(m) = plan.missing {
        let m = m.min(count - 1);
        order.retain(|k| *k != m);
    }
    if let Some(d) = plan.duplicate {
        let d = d.min(count - 1);
        if order.contains(&d) {
            order.push(d);
        }
    }
    let late = plan.late.map(|(k, delay)| (k.min(count - 1), delay));
    let schedule = order
        .iter()
        .enumerate()
        .map(|(n, k)| {
            let at = n as i64 * 50 + late.filter(|(l, _)| l == k).map_or(0, |(_, d)| d);
            (at, *k)
        })
        .collect();
    (pieces, schedule, alternative)
}

/// Runs `scenario` with `subject` against `peer`.
pub fn run(scenario: &Scenario, subject: &mut dyn Stack, peer: &mut dyn Peer) -> Outcome {
    run_within(scenario, subject, peer, TURN_CAP)
}

/// Runs `scenario`, in `turn_cap` turns at most when the time is simulated.
#[allow(clippy::too_many_lines, reason = "the one event loop of a run")]
fn run_within(
    scenario: &Scenario,
    subject: &mut dyn Stack,
    peer: &mut dyn Peer,
    turn_cap: u64,
) -> Outcome {
    let real = peer.real_time();
    let linux = real;
    let mut out = Outcome {
        peer: vec![None; scenario.conns.len()],
        peer_error: vec![None; scenario.conns.len()],
        peer_start: None,
        stalled: None,
        unknown: Vec::new(),
        peer_ended: vec![false; scenario.conns.len()],
        udp: vec![UdpSide::default(); scenario.udp.len()],
        real_time: real,
        ..Outcome::default()
    };
    let mut apps = Apps::new(scenario, linux);
    let mut link = Link {
        chaos: scenario.chaos,
        rng: Rng::new(scenario.seed ^ 0x51_7cc1_b727_220a),
        order: 0,
        queues: [Vec::new(), Vec::new()],
        outages: Vec::new(),
        mtu: usize::from(scenario.mtu),
        strips: scenario
            .conns
            .iter()
            .filter_map(|c| {
                c.strip.map(|(d, s)| {
                    let ports = if d == Direction::Out {
                        (c.subject_port, c.peer_port)
                    } else {
                        (c.peer_port, c.subject_port)
                    };
                    (ports.0, ports.1, d, s)
                })
            })
            .collect(),
        owed: Vec::new(),
        ts_strips: scenario
            .conns
            .iter()
            .enumerate()
            .filter_map(|(i, c)| {
                c.extra.ts_strip.map(|every| TsStrip {
                    conn: i,
                    ports: (c.peer_port, c.subject_port),
                    every: u32::from(every),
                    seen: 0,
                    sent: Vec::new(),
                    stripped: 0,
                })
            })
            .collect(),
    };
    if let Err(e) = peer.prepare(scenario) {
        out.peer_start = Some(e.clone());
        for slot in &mut out.peer_error {
            *slot = Some(e.clone());
        }
        return out;
    }
    // The UDP sockets of the stack under test that take inbound datagrams.
    let mut subject_udp: BTreeMap<usize, usize> = BTreeMap::new();
    let mut udp_started = vec![false; scenario.udp.len()];
    let mut peer_at: Vec<i64> = scenario.conns.iter().map(|c| c.peer_at).collect();
    let mut peer_started: Vec<bool> = scenario
        .conns
        .iter()
        .map(|c| !matches!(c.open, Open::SubjectListens | Open::Simultaneous))
        .collect();
    let mut events_done = vec![false; scenario.events.len()];
    let mut edge = Edge::new(scenario);
    // Round 11: the SYN to a side in TIME-WAIT (when due, whether sent),
    // and the SYNs to a listener (how many sent).
    let mut tw_due: Vec<Option<i64>> = vec![None; scenario.conns.len()];
    let mut tw_sent = vec![false; scenario.conns.len()];
    let mut flood_sent = vec![0usize; scenario.conns.len()];
    // Frames sent per connection: (stack under test, peer).
    let mut frame_counts = vec![FrameCount::default(); scenario.conns.len()];
    let mut flooded: Option<usize> = None;
    let mut pending_udp: Vec<(i64, usize, Vec<u8>, bool)> = Vec::new();
    let mut pings = super::pings::requests(scenario, !real)
        .into_iter()
        .peekable();
    let mut strays = scenario.strays.iter().peekable();
    let clock = Instant::now();
    let mut turns: u64 = 0;
    let mut now: i64 = 0;
    let mut no_hangs = crate::nohangs::Checker::default();
    let mut ended_at: Option<i64> = None;
    loop {
        if real {
            let next = clock.elapsed().as_micros() as i64;
            if next - now > STALL_US {
                out.stalled = Some((now, next));
                break;
            }
            now = next;
        }
        // The network's events.
        for (k, e) in scenario.events.iter().enumerate() {
            if events_done[k] || e.at > now {
                continue;
            }
            events_done[k] = true;
            inject(scenario, e, now, &mut link, &mut out);
        }
        while let Some(stray) = strays.next_if(|x| x.at <= now) {
            stray_in(scenario, stray, now, &mut link, &mut out);
        }
        // UDP items.
        for (i, item) in scenario.udp.iter().enumerate() {
            if udp_started[i] || item.at > now {
                continue;
            }
            udp_started[i] = true;
            match item.udp {
                Udp::Inbound { open, .. } => {
                    if open && !real {
                        let socket = subject.udp_socket(udp_port(scenario, i));
                        subject_udp.insert(i, socket);
                    }
                    let (frames, payload, alt) = udp_frames(scenario, i, !real);
                    out.udp[i].payload = payload;
                    out.udp[i].alternative = alt;
                    for (after, f) in frames {
                        pending_udp.push((now + after, i, f, !real));
                    }
                }
                Udp::Outbound { v6, size, .. } => {
                    let socket = subject.udp_socket(udp_port(scenario, i) + 1000);
                    let mut data = vec![0u8; size];
                    fill(udp_seed(scenario, i), 0, &mut data);
                    let to = SocketAddr::new(peer_ip(v6), udp_port(scenario, i));
                    if let Err(e) = subject.udp_send(socket, &data, to) {
                        out.udp[i].refused = Some(e);
                    }
                    out.udp[i].payload = data;
                }
            }
        }
        pending_udp.sort_by_key(|p| p.0);
        while pending_udp.first().is_some_and(|p| p.0 <= now) {
            let (_, i, f, to_subject) = pending_udp.remove(0);
            let d = if to_subject {
                Direction::In
            } else {
                Direction::Out
            };
            out.injected_lines
                .push((now, format!("udp item {i}: {}", summary(&f))));
            link.enqueue(d, now, f);
        }
        while let Some((_, f)) = pings.next_if(|(at, _)| *at <= now) {
            let d = if real { Direction::Out } else { Direction::In };
            out.injected_lines
                .push((now, format!("ping: {}", summary(&f))));
            link.enqueue(d, now, f);
        }
        // Round 11: SYNs to a side in TIME-WAIT, and to a listener.
        for (i, c) in scenario.conns.iter().enumerate() {
            if let Some(tw) = c.extra.time_wait_syn
                && !tw_sent[i]
            {
                if tw_due[i].is_none() {
                    tw_due[i] = time_wait_entered(&apps.sides[i], tw).map(|t| t + tw.after_us);
                }
                if tw_due[i].is_some_and(|t| now >= t) {
                    tw_sent[i] = true;
                    let state = apps.sides[i]
                        .socket
                        .map_or(TcpState::Closed, |k| subject.tcp_state(k));
                    time_wait_syn(scenario, i, tw, now, state, &mut link, &mut out, &mut edge);
                }
            }
            if let Some(f) = c.extra.syn_flood {
                while flood_sent[i] < usize::from(f.count) && now >= flood_at(c, f, flood_sent[i]) {
                    flood_syn(
                        scenario,
                        i,
                        flood_sent[i],
                        now,
                        &mut link,
                        &mut out,
                        &mut edge,
                    );
                    flood_sent[i] += 1;
                }
            }
        }
        // Peers' active opens.
        for (i, c) in scenario.conns.iter().enumerate() {
            if !peer_started[i] && now >= peer_at[i] {
                let result = peer.connect(i, c, scenario);
                if let Err(e) = &result
                    && dials_again(c, now, e)
                {
                    peer_at[i] = now + DIAL_AGAIN_US;
                    continue;
                }
                peer_started[i] = true;
                out.peer_error[i] = result.err();
            }
        }
        // The peer.
        for (mut frame, shown) in link.due(Direction::Out, now) {
            log_delivered(&mut out, now, Direction::Out, &frame, shown);
            edge.inbound(Direction::Out, &mut frame);
            peer.deliver(&frame);
        }
        let mut sent = Vec::new();
        peer.advance(now, &mut sent);
        if peer.rx_pending().is_some_and(|n| n > 0) {
            out.peer_rx_deferred.push(now);
        }
        for mut frame in sent {
            let dropped = edge.outbound(Direction::In, now, &mut frame);
            if let Some(i) = count_frame(&mut frame_counts, scenario, Direction::In, &frame) {
                flooded.get_or_insert(i);
            }
            log(&mut out, now, Direction::In, true, &frame);
            let lost = dropped || link.send(Direction::In, now, frame);
            mark(&mut out, lost);
        }
        // The stack under test.
        for (mut frame, shown) in link.due(Direction::In, now) {
            log_delivered(&mut out, now, Direction::In, &frame, shown);
            edge.inbound(Direction::In, &mut frame);
            // Round 12: the network may carry it as more than one frame.
            for f in edge.carry_in(now, frame) {
                if let Some(wire::Frame {
                    packet: Packet::Ip(ip),
                    ..
                }) = wire::parse(&f)
                    && let Some((offset, more, id)) = ip.fragment
                {
                    out.fragments_in
                        .push((now, ip.src, ip.dst, id, offset, ip.data_len, more));
                }
                subject.receive(f);
            }
        }
        let mut sent = Vec::new();
        subject.poll(now, &mut sent);
        if subject.rx_pending().is_some_and(|n| n > 0) {
            out.rx_deferred.push(now);
        }
        apps.step(subject, now);
        for (i, socket) in &subject_udp {
            while let Some((d, _)) = subject.udp_recv(*socket) {
                out.udp[*i].got.push(d);
            }
        }
        subject.poll(now, &mut sent);
        let quiet = sent.is_empty();
        for mut frame in sent {
            let dropped = edge.outbound(Direction::Out, now, &mut frame);
            if let Some(i) = count_frame(&mut frame_counts, scenario, Direction::Out, &frame) {
                flooded.get_or_insert(i);
            }
            log(&mut out, now, Direction::Out, true, &frame);
            // Round 14: a duplicate address detection answered.
            if scenario.dad_conflict
                && let Some(target) = dad_target(&frame)
                && !out.dad_answers.iter().any(|(_, a)| *a == target)
            {
                out.dad_answers.push((now, target));
                link.owed.push((Direction::In, dad_answer(target)));
            }
            let lost = dropped || link.send(Direction::Out, now, frame);
            mark(&mut out, lost);
        }
        for (d, frame) in std::mem::take(&mut link.owed) {
            out.injected_lines
                .push((now, format!("router: {}", summary(&frame))));
            link.enqueue(d, now, frame);
        }
        no_hangs.moved(now, !quiet, subject.poll_at(now));
        if no_hangs.counts.hung() && !out.busy_poll {
            out.busy_poll = true;
            out.busy_poll_at = no_hangs.counts.hung_at();
        }
        // Done?
        let mut all = apps.done()
            && events_done.iter().all(|d| *d)
            && udp_started.iter().all(|s| *s)
            && peer_started.iter().all(|s| *s)
            && pending_udp.is_empty()
            && pings.peek().is_none()
            && strays.peek().is_none()
            && peer.udp_done();
        for i in 0..scenario.conns.len() {
            let sync = apps.sides[i].synchronized() || apps.sides[i].entered(TcpState::SynReceived);
            out.peer_ended[i] = peer.ended(i, sync);
            all &= out.peer_ended[i];
            all &= tw_sent[i] || tw_due[i].is_none();
            all &= scenario.conns[i]
                .extra
                .syn_flood
                .is_none_or(|f| flood_sent[i] == usize::from(f.count));
        }
        if all && ended_at.is_none() {
            ended_at = Some(now);
        }
        if ended_at.is_some_and(|t| now - t >= 300_000) {
            break;
        }
        if let Some(conn) = flooded.or_else(|| full(&frame_counts)) {
            let c = frame_counts[conn];
            out.flood = Some(Flood {
                conn,
                at: now,
                subject: c.subject,
                peer: c.peer,
                moved: c.moved,
                looped: flooded.is_some(),
            });
            break;
        }
        if now >= scenario.limit {
            out.timed_out = true;
            break;
        }
        let wakes = (subject.poll_at(now), peer.wake_at(now));
        turns += 1;
        if !real && turns >= turn_cap {
            let due = |wake: Option<i64>| wake.is_some_and(|t| t <= now);
            out.turn_stop = Some(TurnStop {
                at: now,
                due: (due(wakes.0), due(wakes.1)),
            });
            break;
        }
        let mut next = [
            wakes.0,
            wakes.1,
            link.next_due(),
            apps.next_wake(now),
            ended_at.map(|t| t + 300_000),
            Some(scenario.limit),
            pending_udp.iter().map(|p| p.0).min(),
            pings.peek().map(|p| p.0),
            strays.peek().map(|x| x.at),
            scenario
                .events
                .iter()
                .zip(&events_done)
                .filter(|(_, d)| !**d)
                .map(|(e, _)| e.at)
                .min(),
            scenario
                .udp
                .iter()
                .zip(&udp_started)
                .filter(|(_, s)| !**s)
                .map(|(u, _)| u.at)
                .min(),
            peer_at
                .iter()
                .zip(&peer_started)
                .filter(|(_, s)| !**s)
                .map(|(at, _)| *at)
                .min(),
            tw_due
                .iter()
                .zip(&tw_sent)
                .filter(|(_, s)| !**s)
                .filter_map(|(t, _)| *t)
                .min(),
            scenario
                .conns
                .iter()
                .enumerate()
                .filter_map(|(i, c)| {
                    let f = c.extra.syn_flood?;
                    (flood_sent[i] < usize::from(f.count)).then(|| flood_at(c, f, flood_sent[i]))
                })
                .min(),
        ]
        .into_iter()
        .flatten()
        .min()
        .unwrap_or(scenario.limit);
        if real {
            let wait = (next - now).clamp(0, 2000);
            peer.wait(Duration::from_micros(wait as u64));
        } else {
            if next <= now {
                next = now + if out.busy_poll { 1000 } else { 1 };
            }
            now = next;
        }
    }
    out.no_hangs = no_hangs.counts;
    for (i, report) in out.peer.iter_mut().enumerate().take(scenario.conns.len()) {
        *report = peer.report(i);
    }
    for i in 0..scenario.udp.len() {
        if let Udp::Outbound { .. } = scenario.udp[i].udp {
            let (got, count) = peer.udp_got(i);
            out.udp[i].got = got;
            out.udp[i].linux_count = count;
        } else if real {
            let (_, count) = peer.udp_got(i);
            out.udp[i].linux_count = count;
        }
    }
    // The stack under test's states at the end.
    for side in &mut apps.sides {
        if let Some(socket) = side.socket {
            let state = subject.tcp_state(socket);
            if side.state() != Some(state) {
                side.states.push((now, state));
            }
        }
    }
    out.subject = apps.sides;
    out.edge = edge.logs();
    for st in &link.ts_strips {
        if let Some(log) = out.edge.get_mut(st.conn) {
            log.ts_stripped = st.stripped;
        }
    }
    out.elapsed = now;
    out.outages = link.outages.iter().map(|(s, e, _)| (*s, *e)).collect();
    out.port_unreachables(scenario);
    let mut monitor = Monitor::default();
    monitor.peer_min_snd_mss = peer.min_snd_mss();
    for (c, log) in scenario.conns.iter().zip(&out.edge) {
        for (at, seq, _) in log.overlap4.iter().chain(&log.overlap6) {
            monitor
                .may_drop
                .push((*at, c.peer_port, c.subject_port, *seq));
        }
    }
    // The subject's ends the user timeout closed (no FIN or RST of their
    // own: the monitor sees a reset or FIN itself).
    for (c, side) in scenario.conns.iter().zip(&out.subject) {
        if let Some(&(at, TcpState::Closed)) = side.states.last() {
            monitor.closed.push((c.subject_port, c.peer_port, at));
        }
    }
    out.events = crate::reassemble::segments(std::mem::take(&mut out.events));
    monitor.check(&out.events);
    out.flat_backoff = monitor.flat_backoff(subject_ip(false));
    out.flat_backoff
        .extend(monitor.flat_backoff(subject_ip(true)));
    out.violations = monitor.violations;
    out
}

impl Outcome {
    /// Marks the UDP items the stack under test answered with an ICMP port
    /// unreachable (quoting the item's destination port).
    fn port_unreachables(&mut self, scenario: &Scenario) {
        for e in self
            .events
            .iter()
            .filter(|e| e.sent && e.direction == Direction::Out)
        {
            let Some(f) = wire::parse(&e.frame) else {
                continue;
            };
            let Packet::Ip(ip) = f.packet else { continue };
            let Transport::Icmp {
                kind, code, body, ..
            } = ip.transport
            else {
                continue;
            };
            let v6 = ip.src.is_ipv6();
            if !((v6 && kind == 1 && code == 4) || (!v6 && kind == 3 && code == 3)) {
                continue;
            }
            // body: 4 unused octets, then the quoted IP packet.
            let quoted = body.get(4..).unwrap_or(&[]);
            let Some(v) = frames::view(quoted) else {
                continue;
            };
            let mut at = v.header;
            if v6 && v.protocol == 44 {
                at += 8;
            }
            let Some(p) = quoted.get(at + 2..at + 4) else {
                continue;
            };
            let dport = u16::from_be_bytes([p[0], p[1]]);
            for (i, udp) in self.udp.iter_mut().enumerate().take(scenario.udp.len()) {
                if udp_port(scenario, i) == dport {
                    udp.port_unreachable = true;
                }
            }
        }
    }
}

fn summary(frame: &[u8]) -> String {
    wire::parse(frame)
        .map(|f| wire::summary(&f))
        .unwrap_or_default()
}

fn log(out: &mut Outcome, now: i64, direction: Direction, sent: bool, frame: &[u8]) {
    out.events.push(Event {
        time_us: now,
        direction,
        sent,
        frame: frame.to_vec(),
        dropped: false,
    });
}

/// Whether a frame going `direction` is for its receiver's card: to its
/// address or to a group. A card takes no other (IEEE 802.3 4.2.4.1.2).
fn for_the_card(direction: Direction, frame: &[u8]) -> bool {
    let card = match direction {
        Direction::In => SUBJECT_MAC,
        Direction::Out => GUEST_MAC,
    };
    frame
        .get(..6)
        .is_some_and(|to| to[0] & 1 == 1 || to == card)
}

fn log_delivered(out: &mut Outcome, now: i64, direction: Direction, frame: &[u8], shown: Shown) {
    // To another address: the receiver's card never took it, so no rule may
    // hold the receiver to it (300032: FreeRTOS-Plus-TCP sends data to its
    // own link address, and no ACK answers it).
    if !for_the_card(direction, frame) {
        return;
    }
    match shown {
        Shown::Itself => log(out, now, direction, false, frame),
        Shown::Nothing => {}
        Shown::As(whole) => log(out, now, direction, false, &whole),
    }
}

fn mark(out: &mut Outcome, lost: bool) {
    if let Some(e) = out.events.last_mut() {
        e.dropped = lost;
    }
}

/// The ICMP type and code of `icmp` for the family.
pub(super) const fn icmp_code(icmp: Icmp, v6: bool) -> ((u8, u8), u32) {
    match (icmp, v6) {
        (Icmp::Unreachable(code), false) => ((3, code), 0),
        (Icmp::Unreachable(0), true) => ((1, 0), 0),
        (Icmp::Unreachable(1), true) => ((1, 3), 0),
        (Icmp::Unreachable(2), true) => ((4, 1), 40 + 6),
        (Icmp::Unreachable(3), true) => ((1, 4), 0),
        (Icmp::Unreachable(13), true) => ((1, 1), 0),
        (Icmp::Unreachable(_), true) => ((1, 5), 0),
        (Icmp::TooBig(mtu), false) => ((3, 4), mtu as u32),
        (Icmp::TooBig(mtu), true) => ((2, 0), mtu as u32),
        (Icmp::TimeExceeded, false) => ((11, 0), 0),
        (Icmp::TimeExceeded, true) => ((3, 0), 0),
        (Icmp::ParameterProblem, false) => ((12, 0), 0),
        (Icmp::ParameterProblem, true) => ((4, 0), 6),
        (Icmp::SourceQuench, _) => ((4, 0), 0),
    }
}

/// The segment `forge` makes between `ports` (from, to), and whether it lies
/// in the receiver's window, as the wire showed what the two sides sent. None
/// before both spoke, and for what is not made from their numbers.
pub(super) fn forged(
    forge: Forge,
    (sport, dport): (u16, u16),
    sender: &WireSide,
    receiver: &WireSide,
) -> Option<(Seg, bool)> {
    let rcv_nxt = sender.snd_max?;
    let (_, _, window) = receiver.last?;
    let snd_max = receiver.snd_max.unwrap_or(0);
    let window_octets = u32::from(window).max(1);
    let mut in_window = false;
    let mut seg = Seg {
        sport,
        dport,
        ack: snd_max,
        window: 1024,
        ..Seg::default()
    };
    match forge {
        Forge::RstExact => {
            seg.seq = rcv_nxt;
            seg.flags = flag::RST | flag::ACK;
            in_window = true;
        }
        Forge::RstInWindow(off) => {
            seg.seq = rcv_nxt.wrapping_add(1 + off % window_octets);
            seg.flags = flag::RST | flag::ACK;
            in_window = true;
        }
        Forge::RstBelow => {
            seg.seq = rcv_nxt.wrapping_sub(0x4000_0000);
            seg.flags = flag::RST | flag::ACK;
        }
        Forge::RstAbove => {
            seg.seq = rcv_nxt.wrapping_add(0x6000_0000);
            seg.flags = flag::RST | flag::ACK;
        }
        Forge::Syn => {
            seg.seq = rcv_nxt.wrapping_add(1 + window_octets / 2);
            seg.flags = flag::SYN;
            seg.ack = 0;
            in_window = true;
        }
        Forge::AckUnsent | Forge::AckOpen { unsent: true } => {
            seg.seq = rcv_nxt;
            seg.ack = snd_max.wrapping_add(100_000);
            seg.flags = flag::ACK;
        }
        Forge::AckOpen { unsent: false } => {
            seg.seq = rcv_nxt;
            seg.ack = snd_max.wrapping_sub(1 << 30);
            seg.flags = flag::ACK;
        }
        Forge::TimeWaitSyn(_) | Forge::FloodSyn(_) | Forge::Replay(_) => return None,
    }
    Some((seg, in_window))
}

/// Sends `stray`, unless the wire has not shown yet what it is made from.
/// The record of the wire leaves it out, so that no rule takes it for a
/// packet of its connection.
fn stray_in(scenario: &Scenario, stray: &Stray, now: i64, link: &mut Link, out: &mut Outcome) {
    let c = &scenario.conns[stray.conn];
    let d = stray.toward;
    let side = |way| {
        let (from, to) = if way == Direction::In {
            (c.peer_port, c.subject_port)
        } else {
            (c.subject_port, c.peer_port)
        };
        wire_side(&out.events, way, from, to)
    };
    let Some(frame) = stray.frame(c, &side(other(d)), &side(d)) else {
        return;
    };
    out.injected_lines.push((
        now,
        format!("stray at conn {}: {}", stray.conn, summary(&frame)),
    ));
    link.enqueue_shown(d, now, frame, Shown::Nothing);
}

#[allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one arm per kind of network event"
)]
fn inject(scenario: &Scenario, e: &NetEvent, now: i64, link: &mut Link, out: &mut Outcome) {
    match e.net {
        Net::Outage(d, len) => {
            link.outages.push((now, now + len, d));
        }
        Net::Mtu(m) => {
            // "IPv6 requires that every link in the Internet have an MTU of
            // 1280 octets or greater" (RFC 8200 5), UDP's too.
            link.mtu = usize::from(m).max(if scenario.any_v6() { 1280 } else { 68 });
            out.mtu_changes.push((now, m));
        }
        Net::Icmp(i, d, icmp) => {
            let Some(c) = scenario.conns.get(i) else {
                return;
            };
            if c.v6 && icmp == Icmp::SourceQuench {
                return;
            }
            let (sport, dport) = if d == Direction::Out {
                (c.subject_port, c.peer_port)
            } else {
                (c.peer_port, c.subject_port)
            };
            let w = wire_side(&out.events, d, sport, dport);
            let Some(last) = w.frames.last() else { return };
            let packet = frames::ip_of(last).to_vec();
            let Some(v) = frames::view(&packet) else {
                return;
            };
            let (kind, rest) = icmp_code(icmp, c.v6);
            let icmp_packet = frames::icmp_error(router_ip(c.v6), v.src, kind, rest, &packet);
            let mut src = [0u8; 6];
            let mut dst = [0u8; 6];
            src.copy_from_slice(&last[..6]);
            dst.copy_from_slice(&last[6..12]);
            let frame = frames::ethernet(src, dst, &icmp_packet);
            out.injected_lines
                .push((now, format!("icmp conn {i}: {}", summary(&frame))));
            let receiver = wire_side(&out.events, d, sport, dport);
            out.injected.push(Injected {
                at: now,
                net: e.net,
                receiver_synchronized: receiver.synchronized,
                replay_flags: None,
                in_window: false,
            });
            link.enqueue(other(d), now, frame);
        }
        Net::Forge(i, d, forge) => {
            let Some(c) = scenario.conns.get(i) else {
                return;
            };
            // `d` is the direction of the forged segment: In toward the
            // stack under test (as if from the peer).
            let (sport, dport) = if d == Direction::In {
                (c.peer_port, c.subject_port)
            } else {
                (c.subject_port, c.peer_port)
            };
            let sender = wire_side(&out.events, d, sport, dport);
            let receiver = wire_side(&out.events, other(d), dport, sport);
            if matches!(forge, Forge::AckOpen { .. }) && !receiver.synchronized {
                return;
            }
            let mut replay_flags = None;
            let (frame, in_window) = if let Forge::Replay(back) = forge {
                if receiver.last.is_none() {
                    return;
                }
                let n = sender.frames.len();
                let Some(old) = sender.frames.get(n - (back as usize).min(n)) else {
                    return;
                };
                let mut old = old.clone();
                // A middlebox stripping SYN options strips replayed SYNs too;
                // `wire_side` logs frames before `link.send` strips them.
                link.strip_syn(d, &mut old);
                replay_flags = tcp_ports(&old).map(|p| p.2);
                (old, false)
            } else {
                let Some((seg, in_window)) = forged(forge, (sport, dport), &sender, &receiver)
                else {
                    return;
                };
                let (src, dst) = if d == Direction::In {
                    (peer_ip(c.v6), subject_ip(c.v6))
                } else {
                    (subject_ip(c.v6), peer_ip(c.v6))
                };
                let t = frames::tcp(src, dst, &seg);
                let packet = frames::ip_packet(src, dst, 6, &t, frames::Ip4::default());
                (ip_frame_for(d == Direction::In, &packet), in_window)
            };
            let how = if replay_flags.is_some() {
                "replay"
            } else {
                "forge"
            };
            out.injected_lines
                .push((now, format!("{how} conn {i}: {}", summary(&frame))));
            out.injected.push(Injected {
                at: now,
                net: e.net,
                receiver_synchronized: receiver.synchronized,
                replay_flags,
                in_window,
            });
            link.enqueue(d, now, frame);
        }
    }
}

/// When the side `tw` is toward entered TIME-WAIT, as the stack under
/// test's states show it: its own TIME-WAIT, or the peer's (the stack under
/// test went from LAST-ACK to CLOSED: its FIN was acknowledged after the
/// peer's).
fn time_wait_entered(side: &SubjectSide, tw: TimeWaitSyn) -> Option<i64> {
    if tw.toward == Direction::In {
        return side
            .states
            .iter()
            .find(|(_, s)| *s == TcpState::TimeWait)
            .map(|(t, _)| *t);
    }
    let p = side
        .states
        .iter()
        .position(|(_, s)| *s == TcpState::LastAck)?;
    side.states[p..]
        .iter()
        .find(|(_, s)| *s == TcpState::Closed)
        .map(|(t, _)| *t)
}

/// SYN options: MSS, SACK-permitted, window scale 7, and a `TSopt` when
/// `tsval` is given.
fn syn_options(v6: bool, tsval: Option<u32>) -> Vec<u8> {
    let mss: u16 = if v6 { 1220 } else { 1460 };
    let mut o = vec![2, 4];
    o.extend_from_slice(&mss.to_be_bytes());
    o.extend_from_slice(&[1, 1, 4, 2, 1, 3, 3, 7]);
    if let Some(v) = tsval {
        o.extend_from_slice(&[1, 1, 8, 10]);
        o.extend_from_slice(&v.to_be_bytes());
        o.extend_from_slice(&[0, 0, 0, 0]);
    }
    o
}

/// Round 11: the SYN to the side in TIME-WAIT on connection `i`'s 4-tuple,
/// as if from the other side reopening it ([`TimeWaitSyn`]).
#[allow(
    clippy::too_many_arguments,
    reason = "the run's state it reads and writes"
)]
fn time_wait_syn(
    scenario: &Scenario,
    i: usize,
    tw: TimeWaitSyn,
    now: i64,
    state: TcpState,
    link: &mut Link,
    out: &mut Outcome,
    edge: &mut Edge,
) {
    let c = &scenario.conns[i];
    let d = tw.toward;
    let (sport, dport, src, dst) = if d == Direction::In {
        (c.peer_port, c.subject_port, peer_ip(c.v6), subject_ip(c.v6))
    } else {
        (c.subject_port, c.peer_port, subject_ip(c.v6), peer_ip(c.v6))
    };
    let sender = wire_side(&out.events, d, sport, dport);
    let Some(snd_max) = sender.snd_max else {
        return;
    };
    let seq = if tw.higher {
        snd_max.wrapping_add(tw.delta)
    } else {
        snd_max.wrapping_sub(tw.delta)
    };
    let last_ts = last_tsval(&sender.frames);
    let tsval = if tw.timestamps {
        last_ts.map(|v| v.wrapping_add(1000))
    } else {
        None
    };
    let seg = Seg {
        sport,
        dport,
        seq,
        flags: flag::SYN,
        window: 65_535,
        options: syn_options(c.v6, tsval),
        ..Seg::default()
    };
    let t = frames::tcp(src, dst, &seg);
    let packet = frames::ip_packet(src, dst, 6, &t, frames::Ip4::default());
    let frame = ip_frame_for(d == Direction::In, &packet);
    out.injected_lines
        .push((now, format!("time-wait syn conn {i}: {}", summary(&frame))));
    out.injected.push(Injected {
        at: now,
        net: Net::Forge(i, d, Forge::TimeWaitSyn(tw.higher)),
        receiver_synchronized: true,
        replay_flags: None,
        in_window: false,
    });
    edge.log_mut(i).time_wait_syn = Some((now, seq, tsval.is_some(), state));
    link.enqueue(d, now, frame);
}

/// When the `k`-th SYN of connection `c`'s flood goes.
fn flood_at(c: &Conn, f: super::plan::SynFlood, k: usize) -> i64 {
    let first = (c.peer_at - f.lead_us).max(c.open_at + 1);
    let span = (c.peer_at - first).max(0);
    first + span * k as i64 / i64::from(f.count.max(1))
}

/// Round 11: the `k`-th SYN to connection `i`'s listener from another port
/// of the peer's address ([`super::plan::SynFlood`]).
fn flood_syn(
    scenario: &Scenario,
    i: usize,
    k: usize,
    now: i64,
    link: &mut Link,
    out: &mut Outcome,
    edge: &mut Edge,
) {
    let c = &scenario.conns[i];
    let (src, dst) = (peer_ip(c.v6), subject_ip(c.v6));
    let sport = flood_port(i, k);
    let seq = (link.rng.next() >> 32) as u32;
    let tsval = c.tcp.timestamps.then(|| (link.rng.next() >> 32) as u32);
    let seg = Seg {
        sport,
        dport: c.subject_port,
        seq,
        flags: flag::SYN,
        window: 65_535,
        options: syn_options(c.v6, tsval),
        ..Seg::default()
    };
    let t = frames::tcp(src, dst, &seg);
    let packet = frames::ip_packet(src, dst, 6, &t, frames::Ip4::default());
    let frame = ip_frame_for(true, &packet);
    out.injected_lines
        .push((now, format!("flood syn conn {i}: {}", summary(&frame))));
    out.injected.push(Injected {
        at: now,
        net: Net::Forge(i, Direction::In, Forge::FloodSyn(sport)),
        receiver_synchronized: false,
        replay_flags: None,
        in_window: false,
    });
    edge.log_mut(i).flood.push((now, sport, seq));
    link.enqueue(Direction::In, now, frame);
}

/// Checks the octets of every data segment on the wire against the
/// stream its sender's application wrote: a sender that puts other octets
/// at a sequence number than the stream's.
///
/// A side's ISN is the one the other side acknowledged (ACK = ISN + 1): a
/// SYN,ACK no one acknowledges, such as a listener's SYN cookie answering
/// a forged SYN on the 4-tuple (RFC 4987 3.6: a new cookie for each SYN),
/// does not move the stream (DST fan-out 2026-11-30, 13847687). Nor does one
/// a reset answers: its ACK refuses the SYN,ACK (RFC 9293 3.10.7.3;
/// 300204042905, ours>lwip).
///
/// An Echo program sends back what it read: a stream without the urgent
/// octets it was not given is right (`echo::without_urgent`).
///
/// Gives the first of each side of each connection, with the connection.
#[must_use]
#[allow(
    clippy::too_many_lines,
    reason = "the ISN each side acknowledged and the octets on it, together"
)]
pub fn stream_rule(scenario: &Scenario, out: &Outcome) -> Vec<(usize, Violation)> {
    let mut found: Vec<(usize, Violation)> = Vec::new();
    let mut isn: BTreeMap<(u16, u16), u32> = BTreeMap::new();
    let mut offered: BTreeMap<(u16, u16), Vec<u32>> = BTreeMap::new();
    let mut sent_end: BTreeMap<(u16, u16), u32> = BTreeMap::new();
    // The highest ACK each side was sent.
    let mut acked: BTreeMap<(u16, u16), u32> = BTreeMap::new();
    for e in out.events.iter().filter(|e| e.sent) {
        let Some(f) = wire::parse(&e.frame) else {
            continue;
        };
        let Packet::Ip(ip) = f.packet else { continue };
        let Transport::Tcp(t) = ip.transport else {
            continue;
        };
        if t.has(flag::ACK) {
            let back = (t.dport, t.sport);
            let theirs = t.ack.wrapping_sub(1);
            if !t.has(flag::RST) && offered.get(&back).is_some_and(|o| o.contains(&theirs)) {
                isn.insert(back, theirs);
                offered.remove(&back);
                acked.remove(&back);
            }
            if acked
                .get(&back)
                .is_none_or(|a| (t.ack.wrapping_sub(*a) as i32) > 0)
            {
                acked.insert(back, t.ack);
            }
        }
        if t.has(flag::SYN) {
            offered.entry((t.sport, t.dport)).or_default().push(t.seq);
        }
        if t.payload.is_empty() || !t.checksum_ok {
            continue;
        }
        let Some(start) = isn.get(&(t.sport, t.dport)) else {
            continue;
        };
        let end = t.seq.wrapping_add(t.payload.len() as u32);
        let prev = sent_end.get(&(t.sport, t.dport)).copied();
        let old = prev.is_some_and(|h| (end.wrapping_sub(h) as i32) <= 0);
        if !old {
            sent_end.insert((t.sport, t.dport), end);
        }
        // A keep-alive may carry one garbage octet below SND.NXT (RFC 1122
        // 4.2.3.6), only with nothing outstanding (RFC 9293 3.8.4, MUST-26):
        // an octet not acknowledged is data to its receiver.
        let taken = acked
            .get(&(t.sport, t.dport))
            .is_some_and(|a| (a.wrapping_sub(end) as i32) >= 0);
        if old && taken && t.payload.len() == 1 {
            continue;
        }
        let Some((i, c)) = scenario.conns.iter().enumerate().find(|(_, c)| {
            (c.subject_port, c.peer_port) == (t.sport, t.dport)
                || (c.peer_port, c.subject_port) == (t.sport, t.dport)
        }) else {
            continue;
        };
        if found
            .iter()
            .any(|(k, v)| (*k, v.sender) == (i, e.direction))
        {
            continue;
        }
        let from_subject = e.direction == Direction::Out;
        let seed = if from_subject {
            Some(subject_send_seed(c, out.real_time))
        } else {
            match c.peer.mode {
                Mode::Source(_) | Mode::Trickle(..) => Some(c.seed),
                Mode::Duplex(_) => Some(c.seed ^ 1),
                Mode::Echo => Some(subject_send_seed(c, out.real_time)),
                _ => None,
            }
        };
        let Some(seed) = seed else { continue };
        let offset = u64::from(t.seq.wrapping_sub(start.wrapping_add(1)));
        if offset > u64::from(u32::MAX / 2) {
            continue;
        }
        if let Some(at) = mismatch(seed, offset, &t.payload) {
            found.push((i, Violation::new("stream-octets", e.direction, e.time_us, format!(
                    "octet {} of the stream sent on port {} is not the one the application wrote (RFC 9293 3.4: each octet has one sequence number)",
                    offset + at as u64,
                    t.sport
                ))));
        }
    }
    found.retain(|(i, v)| {
        v.sender == Direction::Out || echo::without_urgent(scenario, out, *i).is_none()
    });
    found
}

/// The last `TSval` among `frames` (a side's TCP segments as sent), a RST's
/// left out: its `TSval` may be anything (Fictionet's is zero; RFC 7323 5.2
/// does not check a RST's), and a `TSopt` "newer" than it need not be.
fn last_tsval(frames: &[Vec<u8>]) -> Option<u32> {
    frames
        .iter()
        .rev()
        .find_map(|f| match wire::parse(f)?.packet {
            Packet::Ip(ip) => match ip.transport {
                Transport::Tcp(t) if !t.has(flag::RST) => t.options.timestamps.map(|(v, _)| v),
                _ => None,
            },
            _ => None,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_dad_solicitation_is_answered_by_a_valid_advertisement_for_its_target() {
        let target: Ipv6Addr = "fd00::1".parse().unwrap();
        // The stack under test's NS from the unspecified address to the
        // solicited-node group (RFC 4862 5.4.2).
        let ns = frames::icmp_error(
            IpAddr::from(Ipv6Addr::UNSPECIFIED),
            "ff02::1:ff00:1".parse().unwrap(),
            (135, 0),
            0,
            &target.octets(),
        );
        let frame = frames::ethernet(SUBJECT_MAC, [0x33, 0x33, 0xff, 0, 0, 1], &ns);
        assert_eq!(dad_target(&frame), Some(target));
        let na = dad_answer(target);
        let f = wire::parse(&na).expect("parses");
        let Packet::Ip(ip) = f.packet else {
            panic!("not IP")
        };
        assert_eq!(ip.ttl, 255, "ND hop limit (RFC 4861 7.1.2)");
        let Transport::Icmp {
            kind,
            code,
            body,
            checksum_ok,
        } = ip.transport
        else {
            panic!("not ICMPv6")
        };
        assert!(checksum_ok);
        assert_eq!((kind, code), (136, 0));
        assert_eq!(body[0] & 0x20, 0x20, "Override");
        assert_eq!(body[0] & 0x40, 0, "not Solicited");
        assert_eq!(&body[4..20], &target.octets());
        // A solicitation from an assigned address is no DAD.
        let ns2 = frames::icmp_error(
            subject_ip(true),
            "ff02::1:ff00:1".parse().unwrap(),
            (135, 0),
            0,
            &target.octets(),
        );
        let frame = frames::ethernet(SUBJECT_MAC, [0x33, 0x33, 0xff, 0, 0, 1], &ns2);
        assert_eq!(dad_target(&frame), None);
    }

    #[test]
    fn a_run_is_not_over_before_every_peer_has_opened() {
        // 1412000004569 (ours>ours): the listener gave up at 133 ms, the run
        // was over, and the peer's OPEN at 143 ms was cut off in duplicate
        // address detection, which read as a SYN never sent.
        use super::super::plan::{Act, Action, Extra, When, generate};
        use super::super::{Pairing, PeerKind, run_sim};
        use crate::suite::Kind;
        let mut s = generate(8_000_001, 0, &crate::dst::plan::DrawSettings::default());
        s.conns.truncate(1);
        s.events.clear();
        s.udp.clear();
        s.chaos.loss_ppm = 0;
        let c = &mut s.conns[0];
        c.v6 = true;
        c.open = Open::SubjectListens;
        c.open_at = 0;
        c.peer_at = 400_000;
        c.peer.mode = Mode::Sink;
        c.extra = Extra::default();
        c.strip = None;
        c.actions = vec![Action {
            when: When::At(50_000),
            act: Act::Abort,
        }];
        let pairing = Pairing {
            subject: Kind::Ours,
            peer: PeerKind::Sim(Kind::Ours),
        };
        let (out, _) = run_sim(&s, pairing, &crate::dst::Shared::default());
        let from_peer = |e: &&Event| e.sent && e.direction == Direction::In;
        let syn = out.events.iter().filter(from_peer).any(|e| {
            matches!(wire::parse(&e.frame).map(|f| f.packet),
                Some(Packet::Ip(ip)) if matches!(&ip.transport,
                    Transport::Tcp(t) if t.has(flag::SYN)))
        });
        assert!(syn, "over at {} us", out.elapsed);
    }

    #[test]
    fn a_dial_during_duplicate_address_detection_is_made_again() {
        use super::super::plan::{Extra, generate};
        use super::super::{Pairing, PeerKind, run_sim};
        use crate::suite::Kind;
        let mut s = generate(8_000_001, 0, &crate::dst::plan::DrawSettings::default());
        s.conns.truncate(1);
        s.events.clear();
        s.udp.clear();
        s.chaos.loss_ppm = 0;
        let c = &mut s.conns[0];
        c.v6 = true;
        c.open = Open::SubjectConnects;
        c.open_at = 100_000;
        c.peer.mode = Mode::Sink;
        c.extra = Extra::default();
        c.strip = None;
        c.actions.clear();
        let pairing = Pairing {
            subject: Kind::Ours,
            peer: PeerKind::Sim(Kind::Ours),
        };
        let (out, _) = run_sim(&s, pairing, &crate::dst::Shared::default());
        assert_eq!(out.subject[0].open_error, None);
        assert!(out.subject[0].synchronized());

        let mut c = s.conns[0].clone();
        assert!(dials_again(&c, TENTATIVE_US - 1, NO_SOURCE));
        assert!(!dials_again(&c, TENTATIVE_US, NO_SOURCE));
        assert!(!dials_again(&c, 0, "InvalidState"));
        c.v6 = false;
        assert!(!dials_again(&c, 0, NO_SOURCE));
    }

    #[test]
    fn astray_datagrams_go_to_their_ip_and_link_destinations() {
        assert_eq!(astray_dst(To::Own, false), (subject_ip(false), SUBJECT_MAC));
        assert_eq!(astray_dst(To::Other, true).1, SUBJECT_MAC);
        assert_ne!(astray_dst(To::Other, true).0, subject_ip(true));
        assert_eq!(
            astray_dst(To::LinkBroadcast, false),
            (subject_ip(false), [0xff; 6])
        );
        assert!(astray_dst(To::Multicast, true).0.is_multicast());
        assert!(astray_dst(To::Multicast, false).0.is_multicast());
    }

    #[test]
    fn the_time_wait_syns_tsval_follows_the_last_segment_that_is_no_reset() {
        // Round 12, 12000891 and 12010004 (ours>ours): the side's RST,
        // its last segment, carried TSval 0; a TSval 1000 above it was
        // older than the side's last real one (RFC 6191 drops that SYN).
        let src: IpAddr = "10.0.0.2".parse().unwrap();
        let dst: IpAddr = "10.0.0.1".parse().unwrap();
        let frame = |flags: u8, tsval: u32| {
            let seg = Seg {
                sport: 2,
                dport: 1,
                seq: 5,
                flags,
                options: [
                    &[1, 1, 8, 10][..],
                    &tsval.to_be_bytes(),
                    &7u32.to_be_bytes(),
                ]
                .concat(),
                ..Seg::default()
            };
            let t = frames::tcp(src, dst, &seg);
            frames::ethernet(
                [2; 6],
                [1; 6],
                &frames::ip_packet(src, dst, 6, &t, frames::Ip4::default()),
            )
        };
        let sent = [frame(flag::ACK, 843_153_104), frame(flag::RST, 0)];
        assert_eq!(last_tsval(&sent), Some(843_153_104));
    }

    #[test]
    #[allow(clippy::too_many_lines, reason = "the link and four segments")]
    fn the_link_takes_tsopt_off_the_first_sending_of_every_nth_peer_segment() {
        // Round 13: every 2nd segment the peer sends after its SYN loses
        // its TSopt, the first time it goes only; a resend keeps it.
        let mut link = Link {
            chaos: Chaos {
                delay_us: 0,
                jitter_us: 0,
                loss_ppm: 0,
                dup_ppm: 0,
                hold_ppm: 0,
                hold_us: 0,
                until: 0,
            },
            rng: Rng::new(1),
            order: 0,
            queues: [Vec::new(), Vec::new()],
            outages: Vec::new(),
            mtu: 1500,
            strips: Vec::new(),
            owed: Vec::new(),
            ts_strips: vec![TsStrip {
                conn: 0,
                ports: (2, 1),
                every: 2,
                seen: 0,
                sent: Vec::new(),
                stripped: 0,
            }],
        };
        let src: IpAddr = "10.0.0.2".parse().unwrap();
        let dst: IpAddr = "10.0.0.1".parse().unwrap();
        let mut options = vec![1, 1, 8, 10];
        options.extend_from_slice(&[0, 0, 0, 9, 0, 0, 0, 4]);
        for seq in [1, 101, 201, 101] {
            let seg = Seg {
                sport: 2,
                dport: 1,
                seq,
                ack: 1,
                flags: flag::ACK,
                window: 100,
                payload: vec![3; 100],
                options: options.clone(),
            };
            let packet = frames::ip_packet(
                src,
                dst,
                6,
                &frames::tcp(src, dst, &seg),
                frames::Ip4::default(),
            );
            assert!(!link.send(Direction::In, 0, frames::ethernet([2; 6], [1; 6], &packet)));
        }
        let stamped: Vec<(u32, bool)> = link
            .due(Direction::In, 0)
            .into_iter()
            .map(|(f, _)| {
                let Some(wire::Frame {
                    packet: Packet::Ip(ip),
                    ..
                }) = wire::parse(&f)
                else {
                    panic!("an IP frame");
                };
                let Transport::Tcp(t) = ip.transport else {
                    panic!("TCP");
                };
                (t.seq, t.options.timestamps.is_some())
            })
            .collect();
        assert_eq!(
            stamped,
            vec![(1, true), (101, false), (201, true), (101, true)]
        );
        assert_eq!(link.ts_strips[0].stripped, 1);
    }

    #[test]
    fn replayed_syn_still_loses_stripped_options() {
        let link = Link {
            chaos: Chaos {
                delay_us: 0,
                jitter_us: 0,
                loss_ppm: 0,
                dup_ppm: 0,
                hold_ppm: 0,
                hold_us: 0,
                until: 0,
            },
            rng: Rng::new(1),
            order: 0,
            queues: [Vec::new(), Vec::new()],
            outages: Vec::new(),
            mtu: 1500,
            strips: vec![(
                2,
                1,
                Direction::In,
                Strip {
                    timestamps: false,
                    wscale: true,
                    sack: true,
                },
            )],
            owed: Vec::new(),
            ts_strips: Vec::new(),
        };
        let src: IpAddr = "10.0.0.2".parse().unwrap();
        let dst: IpAddr = "10.0.0.1".parse().unwrap();
        // MSS(1460) + WS(0) + SACK-permitted + NOPs.
        let options = vec![2, 4, 5, 180, 1, 3, 3, 0, 4, 2, 1, 1];
        let seg = Seg {
            sport: 2,
            dport: 1,
            seq: 100,
            ack: 0,
            flags: flag::SYN,
            window: 7517,
            payload: Vec::new(),
            options,
        };
        let packet = frames::ip_packet(
            src,
            dst,
            6,
            &frames::tcp(src, dst, &seg),
            frames::Ip4::default(),
        );
        let original = frames::ethernet([2; 6], [1; 6], &packet);
        let mut replayed = original.clone();
        link.strip_syn(Direction::In, &mut replayed);
        let parse_opts = |f: &[u8]| {
            let Some(wire::Frame {
                packet: Packet::Ip(ip),
                ..
            }) = wire::parse(f)
            else {
                panic!("an IP frame");
            };
            let Transport::Tcp(t) = ip.transport else {
                panic!("TCP");
            };
            (t.options.wscale, t.options.sack_permitted, t.options.mss)
        };
        assert_eq!(parse_opts(&replayed), (None, false, Some(1460)));
        // Control: without a strip rule in this direction, options remain.
        let mut unstripped = original;
        link.strip_syn(Direction::Out, &mut unstripped);
        assert_eq!(parse_opts(&unstripped), (Some(0), true, Some(1460)));
    }

    /// A TCP frame of connection 0 of `s`.
    fn tcp_frame(s: &Scenario, direction: Direction, seq: u32, ack: u32, len: usize) -> Vec<u8> {
        let c = &s.conns[0];
        let (src, dst, sport, dport) = if direction == Direction::Out {
            (
                subject_ip(false),
                peer_ip(false),
                c.subject_port,
                c.peer_port,
            )
        } else {
            (
                peer_ip(false),
                subject_ip(false),
                c.peer_port,
                c.subject_port,
            )
        };
        let t = frames::tcp(
            src,
            dst,
            &Seg {
                sport,
                dport,
                seq,
                ack,
                flags: flag::ACK,
                window: 1,
                payload: vec![0; len],
                options: Vec::new(),
            },
        );
        let ip = frames::ip_packet(src, dst, 6, &t, frames::Ip4::default());
        frames::ethernet([2; 6], [1; 6], &ip)
    }

    /// A peer that asks to be polled at once, always, and does nothing.
    struct Spinning;

    impl Peer for Spinning {
        fn name(&self) -> String {
            "spinning".into()
        }
        fn prepare(&mut self, _: &Scenario) -> Result<(), String> {
            Ok(())
        }
        fn connect(&mut self, _: usize, _: &Conn, _: &Scenario) -> Result<(), String> {
            Ok(())
        }
        fn deliver(&mut self, _: &[u8]) {}
        fn advance(&mut self, _: i64, _: &mut Vec<Vec<u8>>) {}
        fn wake_at(&mut self, now: i64) -> Option<i64> {
            Some(now)
        }
        fn report(&mut self, _: usize) -> Option<Report> {
            None
        }
        fn ended(&mut self, _: usize, _: bool) -> bool {
            false
        }
        fn udp_got(&mut self, _: usize) -> (Vec<Vec<u8>>, Option<u64>) {
            (Vec::new(), None)
        }
        fn udp_done(&mut self) -> bool {
            true
        }
        fn wait(&mut self, _: Duration) {}
        fn real_time(&self) -> bool {
            false
        }
    }

    #[test]
    fn a_run_whose_peer_always_asks_to_be_polled_at_once_is_stopped_and_reported() {
        let mut s = super::super::plan::generate(1, 0, &crate::dst::plan::DrawSettings::default());
        s.conns.truncate(1);
        s.events.clear();
        s.udp.clear();
        s.finish_at = s.limit;
        let mut subject = crate::suite::Kind::Ours.make(
            &crate::scenarios::subject_host(1),
            &crate::suite::Turns::default(),
        );
        s.conns[0].tcp.rx_bytes = crate::stack::DEFAULT_TCP_BYTES.0;
        s.conns[0].tcp.tx_bytes = crate::stack::DEFAULT_TCP_BYTES.1;
        let out = run_within(&s, subject.as_mut(), &mut Spinning, 1000);
        let stop = out.turn_stop.expect("stopped");
        assert!(stop.due.1 && !stop.due.0);
        let judged = super::super::judge::judge(&s, &out);
        assert_eq!(judged.findings.len(), 1);
        assert_eq!(judged.findings[0].rule, super::super::judge::STOPPED);
    }

    #[test]
    fn many_connections_below_the_cap_stop_the_run_together() {
        let of = |subject| FrameCount {
            subject,
            ..FrameCount::default()
        };
        assert_eq!(full(&[]), None);
        assert_eq!(full(&[of(3), of(FRAME_CAP)]), Some(1));
        let below = vec![of(RUN_CAP / 6 - 1); 5];
        assert_eq!(full(&below), None);
        let mut together = below;
        together.push(of(RUN_CAP / 6 + 5));
        assert_eq!(full(&together), Some(5));
        let long = FrameCount {
            octets: RUN_OCTET_CAP,
            ..FrameCount::default()
        };
        assert_eq!(full(&[of(3), long]), Some(0));
    }

    #[test]
    fn a_frame_to_another_card_is_not_logged_as_delivered() {
        let mut out = Outcome::default();
        let to = |mac: [u8; 6]| frames::ethernet([2; 6], mac, &[0; 40]);
        let card = SUBJECT_MAC;
        for (mac, logged) in [
            (card, 1),
            (GUEST_MAC, 1),
            ([0x33, 0x33, 0, 0, 0, 1], 2),
            ([0xff; 6], 3),
        ] {
            log_delivered(&mut out, 5, Direction::In, &to(mac), Shown::Itself);
            assert_eq!(out.events.len(), logged, "{mac:x?}");
        }
    }

    #[test]
    fn a_connection_moving_an_octet_a_segment_is_no_flood_and_an_ack_loop_is() {
        // 300002338389: a 1-octet send buffer and 972,505 octets to send.
        let mut s =
            super::super::plan::generate(8_000_001, 0, &crate::dst::plan::DrawSettings::from_env());
        s.conns.truncate(1);
        s.conns[0].v6 = false;
        let mut counts = vec![FrameCount::default()];
        let mut flooded = None;
        for k in 0..600_000u32 {
            let data = tcp_frame(&s, Direction::Out, k, 7, 1);
            let ack = tcp_frame(&s, Direction::In, 7, k + 1, 0);
            flooded = flooded
                .or_else(|| count_frame(&mut counts, &s, Direction::Out, &data))
                .or_else(|| count_frame(&mut counts, &s, Direction::In, &ack));
        }
        assert_eq!(flooded, None);
        // Control: two ends answering each other's segments.
        let mut counts = vec![FrameCount::default()];
        let out = tcp_frame(&s, Direction::Out, 100, 7, 0);
        let back = tcp_frame(&s, Direction::In, 7, 90, 0);
        let flooded = (0..600_000).find_map(|_| {
            count_frame(&mut counts, &s, Direction::Out, &out)
                .or_else(|| count_frame(&mut counts, &s, Direction::In, &back))
        });
        assert_eq!(flooded, Some(0));
    }
}
