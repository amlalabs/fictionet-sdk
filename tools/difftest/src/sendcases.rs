//! The sending path, from a crafted receiver.
//!
//! The stack under test opens a connection to the harness and sends a
//! stream; the harness plays the receiving end with segments it writes
//! itself, as packetdrill does: it offers the MSS, window scale, SACK and
//! timestamps a case asks for, loses chosen segments, shrinks and closes
//! its window, sends duplicate, reordered, partial and impossible ACKs,
//! and stops answering. What the stack sends is judged three ways: the
//! stream must arrive whole and right, each case's own check (quoting the
//! RFC text it holds the sender to), and every rule [`crate::monitor`]
//! checks on every frame. Runs on the in-process stacks on a simulated
//! clock, and on Linux in the guest (column `linux`) as the reference.

mod idle;
mod prr;
mod recovery;

use std::collections::BTreeMap;
use std::net::{IpAddr, SocketAddr};
use std::time::{Duration, Instant};

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4, fill, mismatch};

use crate::link::Direction;
use crate::monitor::{Event, Monitor, Violation};
use crate::probe::{HARNESS_IP, arp_reply, arp_request_for_harness, tcp_to};
use crate::scenarios::{SUBJECT_MAC, peer_host};
use crate::stack::{Congestion, Received, Stack, TcpOptions, TcpState};
use crate::suite::{Cell, Kind, Options, Pairing, Turns};
use crate::vm::Vm;
use crate::wire::{self, Segment, Tcp, flag};

/// The harness's ISN.
const OUR_ISN: u32 = 3_000_000_000;
/// The stream the stack under test sends.
const SEED: u64 = 11;
/// How long the harness runs between looks at what came, in microseconds.
const STEP_US: i64 = 1000;

/// What the harness offers in its SYN,ACK.
#[derive(Debug, Clone, Copy)]
pub struct Open {
    /// The MSS option (`None`: no option, so 536 for IPv4).
    pub mss: Option<u16>,
    /// The window scale option (`None`: none).
    pub wscale: Option<u8>,
    /// SACK-permitted.
    pub sack: bool,
    /// Timestamps (and the stack under test is asked to offer them).
    pub ts: bool,
    /// The receive window it offers, in octets.
    pub window: u32,
    /// What of the handshake is lost.
    pub lost: Handshake,
    /// How long the SYN,ACK takes after the SYN, in microseconds.
    pub answer_us: i64,
    /// ECN (RFC 3168 section 6.1.1): the harness agrees when the stack's
    /// SYN asks (ECE and CWR set), and Linux is asked to ask.
    pub ecn: bool,
}

const OPEN: Open = Open {
    mss: Some(1460),
    wscale: None,
    sack: false,
    ts: false,
    window: 65535,
    lost: Handshake::Whole,
    answer_us: 0,
    ecn: false,
};

/// What of the handshake the link loses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Handshake {
    /// Nothing.
    Whole,
    /// The stack's first SYN: the harness answers only its second.
    Syn,
    /// The harness's first SYN,ACK, lost on the way.
    SynAck,
}

/// The harness's ECN state (RFC 3168 section 6.1).
#[derive(Debug, Clone, Copy, Default)]
pub struct Ecn {
    /// Agreed in the handshake.
    pub agreed: bool,
    /// The harness's ACKs carry ECN-Echo now.
    pub echo: bool,
    /// Some ACK the harness sent carried ECN-Echo.
    pub echoed: bool,
}

/// When [`bulk`]'s ACKs carry ECN-Echo (with ECN agreed).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Echo {
    /// Never.
    Never,
    /// From each segment lost by `lose` on, every ACK until the stack's
    /// CWR arrives (RFC 3168 section 6.1.3), as from a receiver whose path
    /// marks congestion as it drops.
    FromLoss,
}

/// What the stack under test's application sends.
#[derive(Debug, Clone, Copy)]
pub struct Send {
    /// Octets in all; then CLOSE.
    pub total: u64,
    /// At most this many octets a call.
    pub chunk: usize,
    /// A call every this many microseconds (0: as fast as the buffer
    /// takes them).
    pub every_us: i64,
    /// Nagle's algorithm.
    pub nagle: bool,
    /// The send buffer.
    pub tx_bytes: usize,
}

const SEND: Send = Send {
    total: 64 * 1024,
    chunk: 16384,
    every_us: 0,
    nagle: true,
    tx_bytes: 65535,
};

type Script = fn(&mut Remote<'_>) -> Result<(), String>;

/// How a case runs on Linux.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OnLinux {
    /// Not at all.
    Never,
    /// Once.
    Once,
    /// For each of `--seeds` seeds, to be read beside the others.
    EachSeed,
}

/// A case: the connection, the application and the harness's script.
pub struct Case {
    /// Its name.
    pub name: &'static str,
    /// What the harness offers.
    pub open: Open,
    /// What the application sends.
    pub send: Send,
    /// Whether the stack's ISS must lie just below 2^32, so the stream
    /// wraps the sequence space (in-process stacks whose ISS a host seed
    /// can put there).
    pub wrap: bool,
    /// Whether it runs on Linux too.
    pub linux: OnLinux,
    /// The script: the receiving end.
    pub script: Script,
    /// Whether the harness draws at random (losses): in-process, the
    /// case runs once for each of `--seeds` seeds.
    pub seeds: bool,
    /// The sender's congestion control (`None`: its default).
    pub congestion: Option<Congestion>,
    /// The largest packet of the sender's link (in-process stacks).
    pub mtu: usize,
}

/// The connection as the harness sees it, and its frames.
pub trait Wire {
    /// Gives the stack under test a frame.
    fn send(&mut self, frame: Vec<u8>);
    /// Logs a frame the harness sent that the link lost.
    fn lose(&mut self, frame: Vec<u8>);
    /// Lets `us` microseconds pass; gives the stack's segments to `port`.
    fn run(&mut self, us: i64, port: u16) -> Vec<Tcp>;
    /// The time, in microseconds from the start.
    fn now(&self) -> i64;
    /// Every frame either way so far, in the order the wire had them.
    fn events(&self) -> &[Event];
    /// The same, given away.
    fn take_events(&mut self) -> Vec<Event>;
    /// How the application ended, once it did.
    fn app_end(&mut self) -> Option<String>;
    /// The connection's state, in-process.
    fn state(&self) -> Option<TcpState>;
    /// Whether the stack runs in real time (frames may be on the way).
    fn real_time(&self) -> bool;
}

/// The application on an in-process stack: writes the stream, closes,
/// reads to the end.
struct Writer {
    socket: usize,
    send: Send,
    tx: u64,
    next_at: i64,
    closed: bool,
    connected: bool,
    end: Option<String>,
}

impl Writer {
    fn step(&mut self, stack: &mut dyn Stack, now: i64) {
        if self.end.is_some() {
            return;
        }
        let state = stack.tcp_state(self.socket);
        if !self.connected {
            self.connected = !matches!(
                state,
                TcpState::Closed | TcpState::SynSent | TcpState::Listen | TcpState::SynReceived
            );
            if !self.connected {
                return;
            }
        }
        if self.tx < self.send.total && now >= self.next_at {
            let mut chunk = vec![0u8; self.send.chunk];
            loop {
                let n = (self.send.total - self.tx).min(self.send.chunk as u64) as usize;
                fill(SEED, self.tx, &mut chunk[..n]);
                let taken = stack.tcp_send(self.socket, &chunk[..n]);
                self.tx += taken as u64;
                if taken == 0 || self.tx == self.send.total || self.send.every_us > 0 {
                    break;
                }
            }
            if self.send.every_us > 0 {
                self.next_at = now + self.send.every_us;
            }
        }
        if self.tx == self.send.total && !self.closed {
            self.closed = true;
            stack.tcp_close(self.socket);
        }
        let mut sink = [0u8; 4096];
        loop {
            match stack.tcp_recv(self.socket, &mut sink) {
                Received::Data(_) => {}
                Received::Finished => {
                    if self.closed {
                        self.end = Some("none".into());
                    }
                    break;
                }
                Received::Nothing | Received::Invalid => break,
            }
        }
        if self.end.is_none() && stack.tcp_state(self.socket) == TcpState::Closed {
            self.end = Some(if self.closed && self.tx == self.send.total {
                "closed".into()
            } else {
                "reset".into()
            });
        }
    }

    fn wake_at(&self) -> Option<i64> {
        (self.connected && self.tx < self.send.total && self.send.every_us > 0)
            .then_some(self.next_at)
    }
}

/// An in-process stack under test.
pub struct SimWire {
    stack: Box<dyn Stack>,
    writer: Writer,
    now: i64,
    events: Vec<Event>,
    /// Frames the stack sent in answer to one the harness gave it, not yet
    /// handed to the harness.
    pending: Vec<Vec<u8>>,
}

impl SimWire {
    /// A host of `kind` on seed `seed`, its application connecting from
    /// `port` to the harness's `harness` port; a C stack's host waits for
    /// its turn in `turns`.
    #[must_use]
    pub fn new(
        kind: Kind,
        seed: u64,
        (port, harness): (u16, u16),
        case: &Case,
        turns: &Turns,
    ) -> Self {
        let (open, app) = (&case.open, &case.send);
        let options = TcpOptions {
            tx_bytes: app.tx_bytes,
            nagle: app.nagle,
            timestamps: open.ts,
            congestion: case.congestion.unwrap_or(Congestion::Reno),
            ..TcpOptions::default()
        };
        let mut config = peer_host(seed).on_link(case.mtu);
        config.tcp = options;
        let mut stack = kind.make(&config, turns);
        let mut out = Vec::new();
        stack.poll(0, &mut out);
        stack.receive(arp_reply());
        stack.poll(0, &mut out);
        let socket = stack.tcp_socket(&options);
        let remote = SocketAddr::new(IpAddr::from(HARNESS_IP), harness);
        let _ = stack.tcp_connect(socket, remote, port);
        Self {
            stack,
            writer: Writer {
                socket,
                send: *app,
                tx: 0,
                next_at: 0,
                closed: false,
                connected: false,
                end: None,
            },
            now: 0,
            events: Vec::new(),
            pending: Vec::new(),
        }
    }

    fn log(&mut self, direction: Direction, frame: &[u8]) {
        for sent in [true, false] {
            self.events.push(Event {
                time_us: self.now,
                direction,
                sent,
                frame: frame.to_vec(),
                dropped: false,
            });
        }
    }
}

impl Wire for SimWire {
    /// The stack takes each frame alone, and sends what it sends in
    /// answer before the next arrives, as over a wire: the monitor reads
    /// every frame delivered before a frame sent as taken before it.
    fn send(&mut self, frame: Vec<u8>) {
        self.log(Direction::In, &frame);
        self.stack.receive(frame);
        let mut out = Vec::new();
        self.stack.poll(self.now, &mut out);
        for frame in out {
            self.log(Direction::Out, &frame);
            if arp_request_for_harness(&frame) {
                self.stack.receive(arp_reply());
            } else {
                self.pending.push(frame);
            }
        }
    }

    fn lose(&mut self, frame: Vec<u8>) {
        self.events.push(lost(self.now, frame));
    }

    fn run(&mut self, us: i64, port: u16) -> Vec<Tcp> {
        let end = self.now + us;
        let mut got: Vec<Tcp> = self
            .pending
            .drain(..)
            .filter_map(|f| tcp_to(&f, port))
            .collect();
        if !got.is_empty() {
            self.now += 1;
            return got;
        }
        while self.now < end {
            let mut out = Vec::new();
            self.stack.poll(self.now, &mut out);
            self.writer.step(self.stack.as_mut(), self.now);
            self.stack.poll(self.now, &mut out);
            let mut fed = false;
            for frame in out {
                self.log(Direction::Out, &frame);
                if arp_request_for_harness(&frame) {
                    self.stack.receive(arp_reply());
                    fed = true;
                } else if let Some(t) = tcp_to(&frame, port) {
                    got.push(t);
                }
            }
            if !got.is_empty() && !fed {
                // The harness answers what came before time moves on.
                self.now += 1;
                return got;
            }
            let next = if fed {
                self.now
            } else {
                let mut next = self.stack.poll_at(self.now).unwrap_or(end).min(end);
                if let Some(w) = self.writer.wake_at() {
                    next = next.min(w.max(self.now));
                }
                next
            };
            self.now = next.max(self.now + 20);
        }
        got
    }

    fn now(&self) -> i64 {
        self.now
    }

    fn events(&self) -> &[Event] {
        &self.events
    }

    fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }

    fn app_end(&mut self) -> Option<String> {
        self.writer.end.clone()
    }

    fn state(&self) -> Option<TcpState> {
        Some(self.stack.tcp_state(self.writer.socket))
    }

    fn real_time(&self) -> bool {
        false
    }
}

/// Linux in the guest as the stack under test.
pub struct LinuxWire<'a> {
    vm: &'a mut Vm,
    start: Instant,
    events: Vec<Event>,
    id: u64,
    end: Option<String>,
    /// The harness's port: frames of other connections (an earlier case's
    /// still open) are not this case's.
    port: u16,
    /// Segments that came before a frame the harness sent, not yet given.
    early: Vec<Tcp>,
}

impl LinuxWire<'_> {
    /// Logs a frame from the guest if it is this case's (or ARP), and
    /// answers ARP; gives its TCP segment.
    fn arrived(&mut self, frame: &[u8]) -> Option<Tcp> {
        let ours = tcp_to(frame, self.port);
        let arp = arp_request_for_harness(frame);
        if ours.is_none() && !arp {
            return None;
        }
        let now = self.now();
        for sent in [true, false] {
            self.events.push(Event {
                time_us: now,
                direction: Direction::Out,
                sent,
                frame: frame.to_vec(),
                dropped: false,
            });
        }
        if arp {
            self.vm.send_frame(&arp_reply());
        }
        ours
    }
}

/// A frame from the harness the link lost.
const fn lost(time_us: i64, frame: Vec<u8>) -> Event {
    Event {
        time_us,
        direction: Direction::In,
        sent: true,
        frame,
        dropped: true,
    }
}

impl Wire for LinuxWire<'_> {
    fn lose(&mut self, frame: Vec<u8>) {
        let now = self.now();
        self.events.push(lost(now, frame));
    }

    /// What the guest sent before this frame is logged first: the
    /// monitor reads the frames in the order the log has them.
    fn send(&mut self, frame: Vec<u8>) {
        while let Some(early) = self.vm.recv_frame(Duration::from_micros(1)) {
            if let Some(t) = self.arrived(&early) {
                self.early.push(t);
            }
        }
        let now = self.now();
        for sent in [true, false] {
            self.events.push(Event {
                time_us: now,
                direction: Direction::In,
                sent,
                frame: frame.clone(),
                dropped: false,
            });
        }
        self.vm.send_frame(&frame);
    }

    fn run(&mut self, us: i64, _: u16) -> Vec<Tcp> {
        let mut got = std::mem::take(&mut self.early);
        if !got.is_empty() {
            return got;
        }
        let deadline = Instant::now() + Duration::from_micros(us as u64);
        while let Some(left) = deadline.checked_duration_since(Instant::now()) {
            let Some(frame) = self.vm.recv_frame(left) else {
                continue;
            };
            if let Some(t) = self.arrived(&frame) {
                got.push(t);
            }
        }
        got
    }

    fn now(&self) -> i64 {
        self.start.elapsed().as_micros() as i64
    }

    fn events(&self) -> &[Event] {
        &self.events
    }

    fn take_events(&mut self) -> Vec<Event> {
        std::mem::take(&mut self.events)
    }

    fn app_end(&mut self) -> Option<String> {
        if self.end.is_none()
            && let Some(answer) = self.vm.done(self.id)
        {
            self.end = Some(crate::run::parse_report(&answer).err);
        }
        self.end.clone()
    }

    fn state(&self) -> Option<TcpState> {
        None
    }

    fn real_time(&self) -> bool {
        true
    }
}

/// The harness's end of the connection.
pub struct Remote<'w> {
    w: &'w mut dyn Wire,
    /// The harness's port.
    pub ours: u16,
    /// The stack's port.
    pub theirs: u16,
    /// The harness's next sequence number.
    pub snd_nxt: u32,
    /// The stack's ISN.
    pub their_isn: u32,
    /// What the harness offered.
    pub open: Open,
    /// The stack's own initial window in segments, where it isn't RFC 5681's.
    pub own_initial_window: Option<u64>,
    /// What the application sends.
    pub send: Send,
    /// Negotiated: timestamps, SACK, window scaling (the harness's shift).
    pub ts_on: bool,
    /// SACK negotiated.
    pub sack_on: bool,
    /// The shift of the harness's own window field, when scaling is on.
    pub our_shift: Option<u8>,
    ts_recent: u32,
    /// How many of the two octets of padding come before the timestamps.
    pub pads_before: usize,
    /// In-order octets taken.
    pub got: u64,
    ooo: BTreeMap<u64, u64>,
    fin_at: Option<u64>,
    /// The furthest octet offset the stack sent.
    pub highest: u64,
    /// The first wrong octet.
    pub bad: Option<u64>,
    /// Every segment the stack sent the harness, and when.
    pub log: Vec<(i64, Tcp)>,
    /// When the harness sent each of its ACKs: (time, ACK, window).
    pub acks: Vec<(i64, u32, u32)>,
    /// The harness's FIN went, at this sequence number.
    pub our_fin: Option<u32>,
    /// The stack acknowledged the harness's FIN.
    pub our_fin_acked: bool,
    /// Segments taken in by [`Remote::flush`], not yet given.
    backlog: Vec<Tcp>,
    /// The state of the harness's own random draws (random losses).
    rng: u64,
    /// The run's seed.
    seed: u64,
    /// The harness's ACKs lost at random in a row, up to now.
    acks_lost_in_row: u32,
    /// ECN, as the harness keeps it.
    pub ecn: Ecn,
    /// What the case could not exercise on this stack (a note, not a
    /// failure).
    pub notes: Vec<(&'static str, String)>,
}

const fn seq_lt(a: u32, b: u32) -> bool {
    (a.wrapping_sub(b) as i32) < 0
}

impl Remote<'_> {
    /// The time.
    #[must_use]
    pub fn now(&self) -> i64 {
        self.w.now()
    }

    /// The offset in the stream of sequence number `seq`.
    #[must_use]
    pub const fn off(&self, seq: u32) -> u64 {
        seq.wrapping_sub(self.their_isn.wrapping_add(1)) as u64
    }

    /// The sequence number of stream offset `off`.
    #[must_use]
    pub const fn seq(&self, off: u64) -> u32 {
        self.their_isn.wrapping_add(1).wrapping_add(off as u32)
    }

    /// RCV.NXT: past the in-order text and the FIN when it is in order.
    #[must_use]
    pub fn rcv_nxt(&self) -> u32 {
        let fin = u32::from(self.fin_at == Some(self.got));
        self.seq(self.got).wrapping_add(fin)
    }

    /// Whether the stack's FIN came, in order.
    #[must_use]
    pub fn fin_in(&self) -> bool {
        self.fin_at == Some(self.got)
    }

    fn options(&self, sack: &[(u32, u32)]) -> Vec<u8> {
        let mut o = Vec::new();
        if self.ts_on {
            let val = (self.w.now() / 1000) as u32 + 1;
            o.resize(self.pads_before, 1);
            o.extend_from_slice(&[8, 10]);
            o.extend_from_slice(&val.to_be_bytes());
            o.extend_from_slice(&self.ts_recent.to_be_bytes());
            o.resize(12, 1);
        }
        if self.sack_on && !sack.is_empty() {
            let n = sack.len().min(if self.ts_on { 3 } else { 4 });
            o.extend_from_slice(&[1, 1, 5, (2 + 8 * n) as u8]);
            for (l, r) in &sack[..n] {
                o.extend_from_slice(&l.to_be_bytes());
                o.extend_from_slice(&r.to_be_bytes());
            }
        }
        o
    }

    /// The window field for `bytes`.
    #[must_use]
    pub fn field(&self, bytes: u32) -> u16 {
        let shifted = self.our_shift.map_or(bytes, |s| bytes >> s);
        shifted.min(65535) as u16
    }

    /// Sends a segment from the harness.
    pub fn segment(&mut self, flags: u8, seq: u32, ack: u32, window: u32, payload: usize) {
        let frame = self.frame(flags, seq, ack, window, payload);
        self.w.send(frame);
    }

    /// Sends a segment from the harness marked Congestion Experienced in
    /// its IP header (RFC 3168 section 5), as a router would mark it.
    pub fn segment_ce(&mut self, flags: u8, seq: u32, ack: u32, window: u32, payload: usize) {
        let mut frame = self.frame(flags, seq, ack, window, payload);
        wire::mark_ce(&mut frame);
        self.w.send(frame);
    }

    /// A segment from the harness that the link loses.
    pub fn segment_lost(&mut self, flags: u8, seq: u32, ack: u32, window: u32, payload: usize) {
        let frame = self.frame(flags, seq, ack, window, payload);
        self.w.lose(frame);
    }

    fn frame(&mut self, flags: u8, seq: u32, ack: u32, window: u32, payload: usize) -> Vec<u8> {
        let sack = if flags & flag::SYN == 0 {
            self.blocks()
        } else {
            Vec::new()
        };
        self.frame_with(flags, seq, ack, window, payload, &sack)
    }

    fn frame_with(
        &mut self,
        flags: u8,
        seq: u32,
        ack: u32,
        window: u32,
        payload: usize,
        sack: &[(u32, u32)],
    ) -> Vec<u8> {
        let flags = if self.ecn.agreed && self.ecn.echo && flags & flag::ACK != 0 {
            flags | flag::ECE
        } else {
            flags
        };
        let segment = Segment {
            sport: self.ours,
            dport: self.theirs,
            seq,
            ack,
            flags,
            window: self.field(window),
            options: self.options(sack),
            payload: vec![b'h'; payload],
            bad_checksum: false,
        };
        if flags & flag::ACK != 0 {
            self.acks.push((self.w.now(), ack, window));
            self.ecn.echoed |= flags & flag::ECE != 0;
        }
        wire::build_tcp4((SUBJECT_MAC, GUEST_MAC), HARNESS_IP, GUEST_V4, &segment)
    }

    /// A pure ACK of `ack` with a window of `window` octets.
    pub fn ack_with(&mut self, ack: u32, window: u32) {
        self.segment(flag::ACK, self.snd_nxt, ack, window, 0);
    }

    /// A pure ACK of everything in order, with a window of `window`.
    pub fn ack(&mut self, window: u32) {
        self.ack_with(self.rcv_nxt(), window);
    }

    /// The SACK blocks for what is held out of order, most recent first
    /// (RFC 2018 section 4: the first block holds the latest segment; the
    /// harness puts the highest first, as it is the latest in its runs).
    #[must_use]
    pub fn blocks(&self) -> Vec<(u32, u32)> {
        self.ooo
            .iter()
            .rev()
            .map(|(s, e)| (self.seq(*s), self.seq(*e)))
            .collect()
    }

    /// Takes a segment's text into the stream.
    pub fn take(&mut self, t: &Tcp) {
        // RFC 3168 section 6.1.3: the receiver sets ECN-Echo "until it
        // receives a CWR packet (a packet with the CWR flag set)".
        if t.has(flag::CWR) && !t.has(flag::SYN) {
            self.ecn.echo = false;
        }
        let start = self.off(t.seq);
        let end = start + t.payload.len() as u64;
        if !t.payload.is_empty() {
            if self.bad.is_none()
                && let Some(at) = mismatch(SEED, start, &t.payload)
            {
                self.bad = Some(start + at as u64);
            }
            if end > self.got {
                self.ooo
                    .insert(start, end.max(*self.ooo.get(&start).unwrap_or(&0)));
            }
        }
        if t.has(flag::FIN) {
            self.fin_at = Some(end);
        }
        // Merge what is now in order.
        while let Some((&s, &e)) = self.ooo.iter().next() {
            if s > self.got {
                break;
            }
            self.ooo.remove(&s);
            self.got = self.got.max(e);
        }
        // Merge touching runs.
        let runs: Vec<(u64, u64)> = self.ooo.iter().map(|(s, e)| (*s, *e)).collect();
        self.ooo.clear();
        for (s, e) in runs {
            match self.ooo.iter_mut().next_back() {
                Some((_, last)) if *last >= s => *last = (*last).max(e),
                _ => {
                    self.ooo.insert(s, e);
                }
            }
        }
    }

    /// Forgets the text held out of order (a receiver reneging on what it
    /// selectively acknowledged, RFC 2018 section 8).
    pub fn renege(&mut self) {
        self.ooo.clear();
    }

    /// Lets `us` pass; gives what the stack sent, taking nothing.
    pub fn wait_raw(&mut self, us: i64) -> Vec<Tcp> {
        let mut segments = std::mem::take(&mut self.backlog);
        let new = self.w.run(us, self.ours);
        self.record(&new);
        segments.extend(new);
        segments
    }

    /// Takes in what the stack sent so far without letting time pass;
    /// the next [`Remote::wait_raw`] gives it.
    pub fn flush(&mut self) {
        let new = self.w.run(0, self.ours);
        self.record(&new);
        self.backlog.extend(new);
    }

    fn record(&mut self, segments: &[Tcp]) {
        let now = self.w.now();
        for t in segments {
            if let Some((val, _)) = t.options.timestamps {
                self.ts_recent = val;
            }
            if !t.payload.is_empty() {
                let end = self.off(t.seq) + t.payload.len() as u64;
                self.highest = self.highest.max(end);
            }
            if let Some(fin) = self.our_fin
                && t.has(flag::ACK)
                && !seq_lt(t.ack, fin.wrapping_add(1))
            {
                self.our_fin_acked = true;
            }
            self.log.push((now, t.clone()));
        }
    }

    /// Lets `us` pass, taking everything the stack sent.
    pub fn wait(&mut self, us: i64) -> Vec<Tcp> {
        let segments = self.wait_raw(us);
        for t in &segments {
            self.take(t);
        }
        segments
    }

    /// The harness's FIN, acknowledging everything in order.
    pub fn fin(&mut self, window: u32) {
        let seq = self.snd_nxt;
        self.segment(flag::FIN | flag::ACK, seq, self.rcv_nxt(), window, 0);
        self.our_fin = Some(seq);
        self.snd_nxt = seq.wrapping_add(1);
    }

    /// Waits for a SYN from the stack, 3 s at most.
    fn next_syn(&mut self) -> Result<Tcp, String> {
        for _ in 0..300 {
            if let Some(t) = self
                .wait_raw(10_000)
                .into_iter()
                .find(|t| t.has(flag::SYN) && !t.has(flag::ACK))
            {
                return Ok(t);
            }
        }
        Err("no SYN from the stack in 3 s".into())
    }

    /// Waits for the SYN, answers it with what the case offers, and takes
    /// the handshake's ACK. With `lost` the first SYN gets no answer, or
    /// the first SYN,ACK is lost on the way: the stack sends its SYN again
    /// either way.
    ///
    /// # Errors
    ///
    /// No SYN within 3 s.
    pub fn accept(&mut self) -> Result<(), String> {
        if self.open.lost == Handshake::Syn {
            self.next_syn()?;
        }
        let mut syn = self.next_syn()?;
        if self.open.lost == Handshake::SynAck {
            let frame = self.syn_ack(&syn);
            self.w.lose(frame);
            syn = self.next_syn()?;
        }
        let frame = self.syn_ack(&syn);
        let due = self.now() + self.open.answer_us;
        while self.now() < due {
            self.wait_raw(due - self.now());
        }
        self.w.send(frame);
        self.snd_nxt = OUR_ISN.wrapping_add(1);
        let scaling = self.open.wscale.is_some() && syn.options.wscale.is_some();
        if scaling {
            self.our_shift = self.open.wscale;
        }
        Ok(())
    }

    /// The SYN,ACK for `syn`, with what the case offers; learns what the
    /// SYN agreed.
    fn syn_ack(&mut self, syn: &Tcp) -> Vec<u8> {
        self.their_isn = syn.seq;
        self.theirs = syn.sport;
        self.ts_on = self.open.ts && syn.options.timestamps.is_some();
        self.sack_on = self.open.sack && syn.options.sack_permitted;
        // RFC 3168 section 6.1.1: an ECN-setup SYN has ECE and CWR set;
        // the ECN-setup SYN-ACK has ECE set and CWR clear.
        let asked = syn.has(flag::ECE) && syn.has(flag::CWR);
        self.ecn.agreed = self.open.ecn && asked;
        if self.open.ecn && !asked {
            let note = "the stack's SYN did not ask for ECN (RFC 3168 6.1.1: ECE and CWR set), so the case's ECN requirement was not exercised".to_string();
            if !self.notes.iter().any(|(_, n)| *n == note) {
                self.notes.push(("not-exercised", note));
            }
        }
        let scaling = self.open.wscale.is_some() && syn.options.wscale.is_some();
        let mut o = Vec::new();
        if let Some(mss) = self.open.mss {
            o.push(2);
            o.push(4);
            o.extend_from_slice(&mss.to_be_bytes());
        }
        if scaling && let Some(s) = self.open.wscale {
            o.extend_from_slice(&[1, 3, 3, s]);
        }
        if self.sack_on {
            o.extend_from_slice(&[1, 1, 4, 2]);
        }
        if self.ts_on {
            let val = (self.w.now() / 1000) as u32 + 1;
            o.extend_from_slice(&[1, 1, 8, 10]);
            o.extend_from_slice(&val.to_be_bytes());
            o.extend_from_slice(&syn.options.timestamps.map_or(0, |t| t.0).to_be_bytes());
        }
        let ecn = if self.ecn.agreed { flag::ECE } else { 0 };
        let segment = Segment {
            sport: self.ours,
            dport: self.theirs,
            seq: OUR_ISN,
            ack: syn.seq.wrapping_add(1),
            flags: flag::SYN | flag::ACK | ecn,
            // A SYN's window is never scaled (RFC 7323 section 2.2).
            window: self.open.window.min(65535) as u16,
            options: o,
            payload: Vec::new(),
            bad_checksum: false,
        };
        wire::build_tcp4((SUBJECT_MAC, GUEST_MAC), HARNESS_IP, GUEST_V4, &segment)
    }

    /// Whether the application ended, and how.
    pub fn app_end(&mut self) -> Option<String> {
        self.w.app_end()
    }

    /// A draw that comes true `ppm` times in a million (as the link's).
    pub fn draw(&mut self, ppm: u32) -> bool {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        (self.rng % 1_000_000) < u64::from(ppm)
    }

    /// An ACK, lost on the way `policy.ack_loss_ppm` times in a million,
    /// and never more than `policy.ack_loss_run` in a row.
    pub fn ack_maybe_lost(&mut self, ack: u32, window: u32, policy: &Policy) {
        let ppm = policy.ack_loss_ppm;
        if ppm > 0 && self.acks_lost_in_row < policy.ack_loss_run && self.draw(ppm) {
            self.acks_lost_in_row += 1;
            self.segment_lost(flag::ACK, self.snd_nxt, ack, window, 0);
        } else {
            self.acks_lost_in_row = 0;
            self.ack_with(ack, window);
        }
    }
}

/// How [`bulk`] receives.
#[derive(Debug, Clone, Copy)]
pub struct Policy {
    /// The window it offers, in octets.
    pub window: u32,
    /// Data segments (first transmissions, from 1) lost on arrival.
    pub lose: &'static [u32],
    /// An ACK for every this many data segments (else after 50 ms).
    pub every: u32,
    /// Each ACK this many times.
    pub copies: u32,
    /// ACKs in pairs, the later first.
    pub swap: bool,
    /// Each segment acknowledged half first.
    pub partial: bool,
    /// Every this many ACKs, one more acknowledging one octet past the
    /// stream's FIN, beyond anything the stack can send (0: never).
    pub unsent_every: u32,
    /// Those ACKs acknowledge 1000 octets past what the stack has sent
    /// at that moment instead (in real time, past the right edge offered,
    /// as more may be on the way).
    pub unsent_near: bool,
    /// Hold every ACK this many microseconds.
    pub delay_us: i64,
    /// Data segments (any transmission) lost at random, per million.
    pub loss_ppm: u32,
    /// The harness's ACKs lost at random, per million.
    pub ack_loss_ppm: u32,
    /// The most ACKs in a row lost at random: each run of losses makes a
    /// correct sender back its timer off once more (RFC 6298 5.5), so the
    /// case's time budget covers only a bounded run.
    pub ack_loss_run: u32,
    /// Of every this many data segments (first transmissions), only the
    /// first 700 octets are taken, as a receiver trims what it has no
    /// room for (0: never).
    pub trim_every: u32,
    /// When its ACKs carry ECN-Echo.
    pub echo: Echo,
}

/// The default receiver: a 64 KiB window, nothing lost, an ACK a segment.
pub const RECEIVE: Policy = Policy {
    window: 65535,
    lose: &[],
    every: 1,
    copies: 1,
    swap: false,
    partial: false,
    unsent_every: 0,
    unsent_near: false,
    delay_us: 0,
    loss_ppm: 0,
    ack_loss_ppm: 0,
    ack_loss_run: u32::MAX,
    trim_every: 0,
    echo: Echo::Never,
};

/// An ACK [`bulk`] owes.
#[derive(Debug, Clone, Copy)]
enum Owed {
    /// Of this sequence number.
    At(u32),
    /// Of 1000 octets past what the stack has sent when it goes.
    PastSent,
}

/// Queues the ACKs [`bulk`] owes now: the half-way one first with
/// `policy.partial`, and one past anything sent every
/// `policy.unsent_every`.
fn ack_for(
    r: &Remote<'_>,
    policy: &Policy,
    sent_acks: u32,
    last_partial: &mut u64,
    queue: &mut Vec<(i64, Owed, u32)>,
) {
    let at = r.now() + policy.delay_us;
    if policy.partial && r.got > *last_partial + 1 {
        // Half of the last segment first (an ACK inside a segment).
        let half = r.seq(r.got - (r.got - *last_partial) / 2);
        queue.push((at, Owed::At(half), policy.window));
    }
    *last_partial = r.got;
    queue.push((at, Owed::At(r.rcv_nxt()), policy.window));
    if policy.unsent_every > 0 && sent_acks.is_multiple_of(policy.unsent_every) {
        // Past the FIN: beyond anything the stack can have sent, whatever
        // it sent since the harness last looked.
        let past = if policy.unsent_near {
            Owed::PastSent
        } else {
            Owed::At(r.seq(r.send.total + 2))
        };
        queue.push((at, past, policy.window));
    }
}

/// Receives the whole stream by `policy` until both FINs are acknowledged
/// (or `limit_ms` passes).
///
/// # Errors
///
/// The stack reset, or the stream did not end in time.
#[allow(
    clippy::too_many_lines,
    reason = "one receive loop: losses, partial, duplicate, reordered and impossible ACKs"
)]
pub fn bulk(r: &mut Remote<'_>, policy: &Policy, limit_ms: i64) -> Result<(), String> {
    let start = r.now();
    let mut index = 0u32;
    let mut unacked = 0u32;
    let mut since: Option<i64> = None;
    let mut held: Option<u32> = None;
    let mut sent_acks = 0u32;
    let mut queue: Vec<(i64, Owed, u32)> = Vec::new();
    let mut last_partial = 0u64;
    let mut frontier = r.highest;
    // Text the script took and did not acknowledge is acknowledged now.
    if r.acks
        .last()
        .is_none_or(|(_, ack, _)| seq_lt(*ack, r.rcv_nxt()))
    {
        r.ack(policy.window);
    }
    loop {
        if r.now() - start > limit_ms * 1000 {
            return Err(format!(
                "the stream did not end in {limit_ms} ms: {} of {} octets in order",
                r.got, r.send.total
            ));
        }
        if r.fin_in() && r.our_fin_acked {
            return Ok(());
        }
        let segments = r.wait_raw(STEP_US);
        for t in &segments {
            if t.has(flag::RST) {
                return Err("the stack reset the connection".into());
            }
            if t.payload.is_empty() && !t.has(flag::FIN) {
                continue;
            }
            let end = r.off(t.seq) + t.payload.len() as u64;
            let first = !t.payload.is_empty() && r.off(t.seq) >= frontier;
            frontier = frontier.max(end);
            if first {
                index += 1;
                if policy.lose.contains(&index) {
                    r.ecn.echo |= policy.echo == Echo::FromLoss;
                    continue;
                }
            }
            if policy.loss_ppm > 0 && r.draw(policy.loss_ppm) {
                continue;
            }
            if first
                && policy.trim_every > 0
                && index.is_multiple_of(policy.trim_every)
                && t.payload.len() > 700
            {
                let mut part = t.clone();
                part.payload.truncate(700);
                part.flags &= !flag::FIN;
                r.take(&part);
            } else {
                r.take(t);
            }
            unacked += 1;
            since.get_or_insert_with(|| r.now());
            // An ACK a segment, as it arrives (RFC 5681 4.2: "A TCP
            // receiver SHOULD send an immediate duplicate ACK when an
            // out-of-order segment arrives").
            if unacked >= policy.every {
                unacked = 0;
                since = None;
                sent_acks += 1;
                ack_for(r, policy, sent_acks, &mut last_partial, &mut queue);
            }
        }
        if unacked > 0 && since.is_some_and(|s| r.now() - s >= 50_000) {
            unacked = 0;
            since = None;
            sent_acks += 1;
            ack_for(r, policy, sent_acks, &mut last_partial, &mut queue);
        }
        let now = r.now();
        let ready: Vec<(i64, Owed, u32)> = queue.iter().filter(|q| q.0 <= now).copied().collect();
        queue.retain(|q| q.0 > now);
        for (_, owed, window) in ready {
            let ack = match owed {
                Owed::At(ack) => ack,
                Owed::PastSent => {
                    r.flush();
                    // In real time more may be on the way: past the edge.
                    let sent = if r.w.real_time() {
                        r.highest.max(r.got + u64::from(window))
                    } else {
                        r.highest
                    };
                    r.seq(sent + 1000)
                }
            };
            for _ in 0..policy.copies.max(1) {
                if policy.swap {
                    match held.take() {
                        Some(h) => {
                            r.ack_maybe_lost(ack, window, policy);
                            r.ack_maybe_lost(h, window, policy);
                        }
                        None => held = Some(ack),
                    }
                } else {
                    r.ack_maybe_lost(ack, window, policy);
                }
            }
        }
        if let Some(h) = held
            && queue.is_empty()
            && unacked == 0
            && segments.is_empty()
        {
            held = None;
            r.ack_with(h, policy.window);
        }
        if r.fin_in() && r.our_fin.is_none() && queue.is_empty() {
            r.fin(policy.window);
        }
    }
}

/// Data segments the stack sent at or after `from_us`: (time, segment).
fn data_after(r: &Remote<'_>, from_us: i64) -> Vec<(i64, Tcp)> {
    r.log
        .iter()
        .filter(|(t, s)| *t >= from_us && !s.payload.is_empty())
        .cloned()
        .collect()
}

/// How many times the octet at offset `off` was sent as the first octet
/// of a data segment.
fn sends_of(r: &Remote<'_>, off: u64) -> usize {
    let seq = r.seq(off);
    r.log
        .iter()
        .filter(|(_, s)| s.seq == seq && !s.payload.is_empty())
        .count()
}

/// The offset of the `n`-th first transmission (from 1) in the log.
fn nth_first(r: &Remote<'_>, n: u32) -> Option<u64> {
    let mut highest = 0u64;
    let mut count = 0;
    for (_, s) in &r.log {
        if s.payload.is_empty() {
            continue;
        }
        let start = r.off(s.seq);
        let end = start + s.payload.len() as u64;
        if end > highest && start >= highest {
            count += 1;
            if count == n {
                return Some(start);
            }
            highest = end;
        }
    }
    None
}

/// Takes and acknowledges what comes with the window's right edge held
/// at offset `edge`, until the stack has sent up to `upto`, or sends
/// nothing new for 500 ms (the sender's SWS avoidance may hold a last
/// short segment, RFC 9293 3.8.6.2.1), or `limit_ms` passes.
fn fill_to(r: &mut Remote<'_>, upto: u64, edge: u64, limit_ms: i64) {
    let start = r.now();
    let mut moved = r.now();
    while r.highest < upto
        && r.now() - start < limit_ms * 1000
        && (r.highest == 0 || r.now() - moved < 500_000)
    {
        let before = r.got;
        r.wait(STEP_US);
        if r.got > before {
            moved = r.now();
            let window = edge.saturating_sub(r.got) as u32;
            r.ack(window);
        }
    }
    // What else goes at the same moment.
    r.wait(STEP_US);
}

fn plain(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(r, &RECEIVE, 20_000)
}

/// A window of 65535 << 14 octets: the largest RFC 7323 allows (section
/// 2.3: under 2^30).
fn window_2_30(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            window: 65535 << 14,
            ..RECEIVE
        },
        30_000,
    )
}

/// A window of one unit of scale 14 (16 KiB).
fn window_one_unit(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            window: 1 << 14,
            ..RECEIVE
        },
        30_000,
    )
}

/// RFC 9293 3.8.6: the window shrinks (the right edge moves left) with
/// data out. "A TCP receiver SHOULD NOT shrink the window ... However, a
/// sending TCP peer MUST be robust against window shrinking ... (MUST-34).
/// ... the sender SHOULD NOT send new data (SHLD-15), but SHOULD
/// retransmit normally the old unacknowledged data between SND.UNA and
/// SND.UNA+SND.WND (SHLD-16)." The monitor's "window-now" rule holds the
/// stack to the shrunk edge; then the window opens and the stream ends.
fn window_shrink(r: &mut Remote<'_>) -> Result<(), String> {
    // Let the window open by ACKs until the stack has 32 KiB out.
    let start = r.now();
    while r.highest < 32 * 1024 && r.now() - start < 5_000_000 {
        let before = r.got;
        r.wait(STEP_US);
        if r.got > before {
            let half = r.seq(r.got / 2);
            r.ack_with(half, 65535);
        }
    }
    // A pause with no ACK, so nothing the stack sent before the shrink
    // is still on the way to the harness when it goes.
    for _ in 0..50 {
        r.wait(STEP_US);
    }
    // Acknowledge 4 KiB more, offering 4 KiB past it: the edge moves left.
    let una = r.got / 2 + 4096;
    let edge = una + 4096;
    if edge >= r.highest {
        return Err(format!("only {} octets out: could not shrink", r.highest));
    }
    r.ack_with(r.seq(una), 4096);
    for _ in 0..300 {
        r.wait_raw(STEP_US);
    }
    r.ack_with(r.seq(una), 4096);
    for _ in 0..300 {
        r.wait_raw(STEP_US);
    }
    bulk(r, &RECEIVE, 30_000)
}

/// Whether `t` probes a window of zero: an octet or a FIN, as RFC 9293
/// 3.8.6.1 has it, or an empty segment one below RCV.NXT, which the
/// receiver answers with its window too (3.10.7.4: "If an incoming segment
/// is not acceptable, an acknowledgment should be sent in reply"). Linux
/// probes so (`tcp_xmit_probe_skb`), and so does Fictionet
/// (rfc/tcp/DEVIATIONS.md, "A closed window is probed with an empty
/// segment"). An ACK at RCV.NXT asks for nothing and is none.
pub(crate) const fn is_probe(t: &Tcp, rcv_nxt: u32) -> bool {
    !t.payload.is_empty()
        || t.has(flag::FIN)
        || t.flags & (flag::ACK | flag::SYN | flag::RST) == flag::ACK
            && t.seq == rcv_nxt.wrapping_sub(1)
}

/// Fills the window, then holds it at zero for `zero_ms`, answering every
/// probe with the window still zero; then a window update (an ACK alone,
/// RFC 9293 3.8.6.2.1) or, when `lost_update`, the next probe's answer
/// opens it. RFC 9293 3.8.6.1: "The sending TCP peer must regularly
/// transmit at least one octet of new data (if available), or retransmit
/// to the receiving TCP peer even if the send window is zero, in order to
/// "probe" the window. ... Probing of zero (offered) windows MUST be
/// supported (MUST-36). ... The transmitting host SHOULD send
/// the first zero-window probe when a zero window has existed for the
/// retransmission timeout period (SHLD-29) ... and SHOULD increase
/// exponentially the interval between successive probes (SHLD-30)."
/// RFC 1122 4.2.2.17: "As long as the receiving TCP continues to send
/// acknowledgments in response to the probe segments, the sending TCP
/// MUST allow the connection to stay open."
///
/// A probe may also be empty, at SND.UNA - 1 ([`is_probe`]).
fn zero_window(r: &mut Remote<'_>, zero_ms: i64, lost_update: bool) -> Result<(), String> {
    let window = r.open.window;
    shut_at_edge(r, window);
    let closed_at = r.now();
    let mut probes = 0;
    while r.now() - closed_at < zero_ms * 1000 {
        let segments = r.wait_raw(STEP_US);
        if segments.iter().any(|t| t.has(flag::RST)) {
            return Err("the stack reset the connection while its probes were answered".into());
        }
        let rcv_nxt = r.rcv_nxt();
        if segments.iter().any(|t| is_probe(t, rcv_nxt)) {
            probes += 1;
        }
        if segments
            .iter()
            .any(|t| !t.payload.is_empty() || t.has(flag::FIN) || t.seq != rcv_nxt)
        {
            // A probe's octet is past a zero window: not taken (RFC 9293
            // 3.10.7.4: "If the RCV.WND is zero, no segments will be
            // acceptable, but special allowance should be made to accept
            // valid ACKs"); "If an incoming segment is not acceptable, an
            // acknowledgment should be sent in reply": the window is
            // still shut.
            r.ack(0);
        }
    }
    // The first probe after one RTO (1 s at the start, RFC 6298 2.1), the
    // next after two more: one in 3 s, two in 8 s.
    let wanted = if zero_ms >= 8_000 { 2 } else { 1 };
    let few = (probes < wanted).then(|| format!(
        "{probes} zero-window probes in {zero_ms} ms of a zero window (RFC 9293 3.8.6.1 MUST-35: probe the window)"
    ));
    if lost_update {
        // The update is lost: only the next probe's answer opens it.
        let start = r.now();
        loop {
            if r.now() - start > 60_000_000 {
                return Err("no probe in 60 s after the window update was lost".into());
            }
            let rcv_nxt = r.rcv_nxt();
            let segments = r.wait(STEP_US);
            if segments
                .iter()
                .any(|t| !t.payload.is_empty() || t.has(flag::FIN) || t.seq != rcv_nxt)
            {
                r.ack(window);
                break;
            }
        }
    } else {
        r.ack(window);
    }
    let opened = r.now();
    let resumed = loop {
        if r.now() - opened > 2_000_000 {
            break false;
        }
        let segments = r.wait_raw(STEP_US);
        let data = segments
            .iter()
            .any(|t| !t.payload.is_empty() || t.has(flag::FIN));
        // What came is received (and acknowledged) by the receive loop.
        r.backlog.extend(segments);
        if data {
            break true;
        }
    };
    if !resumed {
        return Err("the window opened and no data went for 2 s (RFC 9293 3.8.6.2.1: send when the usable window allows)".into());
    }
    bulk(r, &Policy { window, ..RECEIVE }, 60_000)?;
    few.map_or(Ok(()), Err)
}

/// Fills the window of `window` octets and shuts it at its edge: offering
/// zero before the stack reached it would shrink it (RFC 9293 3.8.6,
/// SHLD-14). A stack holding back a short last piece sends it by the
/// override timeout (3.8.6.2.1).
fn shut_at_edge(r: &mut Remote<'_>, window: u32) {
    fill_to(r, u64::from(window), u64::from(window), 5_000);
    let start = r.now();
    while r.highest < u64::from(window) && r.now() - start < 5_000_000 {
        let before = r.got;
        r.wait(STEP_US);
        if r.got > before {
            r.ack(window.saturating_sub(r.got as u32));
        }
    }
    r.ack(0);
}

/// The window shuts while data is out: the harness takes the first half
/// of what was sent, loses the rest, and acknowledges the half with a zero
/// window, then keeps it shut for 6 s and opens it. What was lost must go
/// again (RFC 9293 3.8.6: "SHOULD retransmit normally the old
/// unacknowledged data between SND.UNA and SND.UNA+SND.WND"; RFC 6298
/// 5.4 on the timer), and every octet must arrive.
fn zero_window_in_flight(r: &mut Remote<'_>) -> Result<(), String> {
    let window = r.open.window;
    let half = u64::from(window / 2);
    let start = r.now();
    let mut moved = r.now();
    // Take the first half and acknowledge it as it comes, the right edge
    // held where the SYN,ACK put it; lose the rest.
    while r.highest < u64::from(window) && r.now() - start < 5_000_000 && r.now() - moved < 500_000
    {
        let before = (r.got, r.highest);
        let segments = r.wait_raw(STEP_US);
        for t in &segments {
            if !t.payload.is_empty() && r.off(t.seq) < half {
                r.take(t);
            }
        }
        if (r.got, r.highest) != before {
            moved = r.now();
        }
        if r.got > before.0 && r.got < half {
            r.ack(window - r.got as u32);
        }
    }
    r.ack(0);
    let closed = r.now();
    while r.now() - closed < 6_000_000 {
        let segments = r.wait_raw(STEP_US);
        if segments.iter().any(|t| t.has(flag::RST)) {
            return Err("the stack reset the connection while the window was shut".into());
        }
        if segments
            .iter()
            .any(|t| !t.payload.is_empty() || t.has(flag::FIN))
        {
            r.ack(0);
        }
    }
    r.ack(window);
    bulk(r, &Policy { window, ..RECEIVE }, 60_000)
}

/// The update rule's stale segment, as FreeRTOS-Plus-TCP sent it: the
/// harness has 1000 octets of its own in flight that are lost, so its ACKs
/// carry a SEG.SEQ ahead of the stack's RCV.NXT (acceptable, in the
/// window), setting SND.WL1 there. Then it resends the lost text at the
/// old sequence number with a newer ACK and a 2 KiB window. RFC 9293
/// 3.10.7.4: "If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <- SEG.ACK
/// ... If SND.UNA =< SEG.ACK =< SND.NXT, the send window should be
/// updated. If (SND.WL1 < SEG.SEQ or (SND.WL1 = SEG.SEQ and SND.WL2 =<
/// SEG.ACK)), set SND.WND <- SEG.WND ...": the resend is too old to update
/// the window, so the edge stays where the peer put it, and nothing may
/// go past it (3.8.6).
fn stale_window_update(r: &mut Remote<'_>) -> Result<(), String> {
    let window = 8192;
    let lost_at = r.snd_nxt;
    let ahead = lost_at.wrapping_add(1000);
    // The text, lost on the way.
    let ack = r.rcv_nxt();
    r.segment_lost(flag::ACK | flag::PSH, lost_at, ack, window, 1000);
    r.snd_nxt = ahead;
    let start = r.now();
    while r.got < 24 * 1024 && r.now() - start < 5_000_000 {
        let segments = r.wait(STEP_US);
        if segments.iter().any(|t| !t.payload.is_empty()) {
            let ack = r.rcv_nxt();
            r.ack_with(ack, window);
        }
    }
    // The resend: at the old SEG.SEQ, a newer ACK, a smaller window.
    for _ in 0..3 {
        r.wait(STEP_US);
    }
    let ack = r.rcv_nxt();
    r.segment(flag::ACK | flag::PSH, lost_at, ack, 2048, 1000);
    for _ in 0..200 {
        r.wait(STEP_US);
    }
    // Now in order again: SEG.SEQ = the stack's RCV.NXT.
    bulk(r, &Policy { window, ..RECEIVE }, 30_000)
}

/// RFC 9293 3.8.6.2.1 / 3.10.7.4: window updates alone (ACKs that only
/// move the right edge) must be taken, and never overrun. The harness
/// holds its ACK while it offers 2, then 4, 8 and 16 KiB of window.
fn window_updates(r: &mut Remote<'_>) -> Result<(), String> {
    let mut window = 2048;
    fill_to(r, 2048, 2048, 3_000);
    let ack = r.rcv_nxt();
    for _ in 0..4 {
        r.ack_with(ack, window);
        for _ in 0..100 {
            r.wait(STEP_US);
        }
        window *= 2;
    }
    bulk(r, &Policy { window, ..RECEIVE }, 30_000)
}

/// The receiver stops answering for 6 s (every segment lost), then
/// answers again. RFC 6298 5.5: "The host MUST set RTO <- RTO * 2 ("back
/// off the timer")"; RFC 5681 3.1: after the timeout cwnd is at most one
/// segment (the monitor's "loss-window"); every octet must arrive.
fn blackout(r: &mut Remote<'_>) -> Result<(), String> {
    fill_to(r, 8 * 1024, 65535, 3_000);
    r.ack(65535);
    let dark = r.now();
    while r.now() - dark < 6_000_000 {
        r.wait_raw(STEP_US);
    }
    bulk(r, &RECEIVE, 60_000)
}

/// The FIN goes with the last text, and both the last data segment and
/// the FIN are lost once; then the FIN is left unacknowledged for 5 s.
/// RFC 9293 3.10.4 (CLOSE): the FIN goes after all text; 3.8.1 and RFC
/// 6298 5.5: retransmitted with backoff until acknowledged.
fn fin_lost(r: &mut Remote<'_>) -> Result<(), String> {
    let total = r.send.total;
    let (mut lost_data, mut lost_fin) = (false, false);
    let start = r.now();
    while !r.fin_in() && r.now() - start < 20_000_000 {
        let segments = r.wait_raw(STEP_US);
        let mut any = false;
        for t in &segments {
            if t.payload.is_empty() && !t.has(flag::FIN) {
                continue;
            }
            let end = r.off(t.seq) + t.payload.len() as u64;
            let last = !t.payload.is_empty() && end == total;
            let fin = t.has(flag::FIN);
            if (last && !lost_data) || (fin && !lost_fin) {
                lost_data |= last;
                lost_fin |= fin;
                continue;
            }
            r.take(t);
            any = true;
        }
        if any {
            // The text only: the FIN's ACK is held back.
            let ack = r.seq(r.got);
            r.ack_with(ack, 65535);
        }
    }
    if !r.fin_in() {
        return Err(format!(
            "no FIN in order 20 s after the FIN was lost ({} of {total} octets in order)",
            r.got
        ));
    }
    // The FIN left unacknowledged for 5 s.
    let held = r.now();
    while r.now() - held < 5_000_000 {
        r.wait_raw(STEP_US);
    }
    bulk(r, &RECEIVE, 30_000)
}

/// CLOSE while the window is shut with text queued: the FIN must wait
/// behind the text (RFC 9293 3.10.4: "Queue this until all preceding
/// SENDs have been segmentized, then form a FIN segment and send it").
fn close_zero_window(r: &mut Remote<'_>) -> Result<(), String> {
    zero_window(r, 3_000, false)
}

/// Both ends close at once with the stack's text still unacknowledged:
/// the harness takes everything and the stack's FIN, holds back the ACK
/// of the last 1000 octets and of the FIN, and sends its own FIN; then
/// acknowledges all. RFC 9293 3.10.7.4, the FIN bit in FIN-WAIT-1: when
/// this end's FIN is acknowledged, TIME-WAIT, else CLOSING; every octet
/// must still arrive.
fn simultaneous_close(r: &mut Remote<'_>) -> Result<(), String> {
    let total = r.send.total;
    let start = r.now();
    let mut acked = 0;
    while !r.fin_in() && r.now() - start < 5_000_000 {
        let before = r.got;
        r.wait(STEP_US);
        // The last 1000 octets stay unacknowledged for a second; a sender
        // may hold its FIN until its text is acknowledged.
        let hold = if r.now() - start < 1_000_000 { 1000 } else { 0 };
        if r.got > before || (hold == 0 && acked < r.got) {
            acked = r.got.min(total - hold);
            let ack = r.seq(acked);
            r.ack_with(ack, 65535);
        }
    }
    if !r.fin_in() {
        return Err("no FIN in 5 s with a 64 KiB window open and 8 KiB to send".into());
    }
    // The harness's FIN; the stack's FIN (and maybe its last text) unacknowledged.
    let seq = r.snd_nxt;
    let ack = r.seq(acked);
    r.segment(flag::FIN | flag::ACK, seq, ack, 65535, 0);
    r.our_fin = Some(seq);
    r.snd_nxt = seq.wrapping_add(1);
    for _ in 0..50 {
        r.wait(STEP_US);
    }
    r.ack(65535);
    bulk(r, &RECEIVE, 30_000)
}

/// Nagle's algorithm with small writes and an ACK held 100 ms. RFC 9293
/// 3.7.4: "If there is unacknowledged data ..., then the sending TCP endpoint
/// buffers all user data (regardless of the PSH bit) until the
/// outstanding data has been acknowledged or until the TCP endpoint can
/// send a full-sized segment"; "A TCP implementation SHOULD implement the
/// Nagle algorithm to coalesce short segments (SHLD-7)". With Nagle on
/// the socket, no short segment may go while another is unacknowledged.
fn nagle(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            every: 1000,
            delay_us: 100_000,
            ..RECEIVE
        },
        30_000,
    )?;
    let mss = u64::from(r.open.mss.unwrap_or(536)) - if r.ts_on { 12 } else { 0 };
    // Walk the log: a short segment while a short one is unacknowledged.
    let mut acked = 0u64;
    let mut frontier = 0u64;
    let mut short_out: Option<u64> = None;
    let mut acks = r.acks.iter().peekable();
    for (time, t) in &r.log {
        while let Some((at, ack, _)) = acks.peek() {
            if at > time {
                break;
            }
            acked = acked.max(r.off(*ack));
            acks.next();
        }
        if let Some(end) = short_out
            && end <= acked
        {
            short_out = None;
        }
        let start = r.off(t.seq);
        let len = t.payload.len() as u64;
        let end = start + len;
        // New text only, and not the last with the FIN (CLOSE pushes it).
        if len == 0 || start < frontier || t.has(flag::FIN) {
            continue;
        }
        frontier = end;
        if len < mss && end > acked {
            if let Some(prev) = short_out
                && start >= prev
            {
                return Err(format!(
                    "a short segment ({len} octets at {start}) went while the short segment ending at {prev} was unacknowledged (RFC 9293 3.7.4, SHLD-7)"
                ));
            }
            short_out = Some(end);
        }
    }
    Ok(())
}

/// Every ACK sent eight times, and three segments of a window lost: one
/// fast retransmit per loss, not one per duplicate. RFC 5681 3.2: "3. The
/// lost segment starting at SND.UNA MUST be retransmitted ... 4. For each
/// additional duplicate ACK received (after the third), cwnd MUST be
/// incremented by SMSS."
fn dupack_storm(r: &mut Remote<'_>) -> Result<(), String> {
    const LOST: &[u32] = &[10, 13, 16];
    bulk(
        r,
        &Policy {
            lose: LOST,
            copies: 8,
            ..RECEIVE
        },
        30_000,
    )?;
    for n in LOST {
        let Some(off) = nth_first(r, *n) else {
            continue;
        };
        let sends = sends_of(r, off);
        if sends > 3 {
            return Err(format!(
                "the segment at {off} went {sends} times for one loss under duplicate ACKs (RFC 5681 3.2 steps 3 and 4: one retransmission, then cwnd grows)"
            ));
        }
    }
    Ok(())
}

/// Three segments of one window lost, without SACK: `NewReno` repairs them
/// with partial ACKs, with no retransmission timeout. RFC 6582 3.2 step
/// 5: on a partial ACK, "Retransmit the first unacknowledged segment".
/// The harness answers at once, so a repair that waits for the timer
/// shows as a pause of 200 ms or more. New data must stay within the cwnd
/// of a fast recovery ([`newreno_holes`]).
fn newreno_partial(r: &mut Remote<'_>) -> Result<(), String> {
    newreno_holes(
        r,
        &Policy {
            lose: &[10, 13, 16],
            ..RECEIVE
        },
    )
}

/// Receives by `policy` (segments of one window lost, no SACK); fails on
/// a repair that waits for the timer ([`no_timer_pause`]) and on new data
/// past the cwnd of a fast recovery ([`recovery_window`]), and gives both.
fn newreno_holes(r: &mut Remote<'_>, policy: &Policy) -> Result<(), String> {
    let pause = bulk(r, policy, 30_000).and_then(|()| no_timer_pause_to_recover(r));
    if policy.echo == Echo::FromLoss && r.ecn.agreed && !r.ecn.echoed {
        return Err("no ACK carried ECN-Echo: the case did not run as meant".into());
    }
    let window = recovery_window(&seen(r), full_size(r));
    let errors: Vec<String> = [pause, window]
        .into_iter()
        .filter_map(Result::err)
        .collect();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors.join("; "))
    }
}

/// As [`newreno_partial`], with ECN agreed and every ACK from each loss on
/// carrying ECN-Echo until the stack's CWR arrives (RFC 3168 section
/// 6.1.3), so partial ACKs before the CWR carry it too. ECN-Echo
/// may only make cwnd smaller (RFC 3168 section 6.1.2: "the TCP
/// source halves the congestion window"; "TCP should not react to congestion
/// indications more than once every window of data"), so the bound of
/// RFC 6582 section 3.2 holds as without it: a partial ACK deflates cwnd
/// whether or not it carries ECN-Echo.
fn newreno_partial_ece(r: &mut Remote<'_>) -> Result<(), String> {
    newreno_holes(
        r,
        &Policy {
            lose: &[10, 13, 16],
            echo: Echo::FromLoss,
            ..RECEIVE
        },
    )
}

/// The octets of the largest segment the stack sent.
fn full_size(r: &Remote<'_>) -> u64 {
    let sizes = r.log.iter().map(|(_, s)| s.payload.len() as u64);
    sizes.max().unwrap_or(0)
}

/// What a replay of the sender takes in: its data, by stream offset, and the
/// harness's cumulative ACKs.
#[derive(Debug, Clone, Copy)]
enum Seen {
    Sent(u64, u64),
    Ack(u64),
}

/// The data and the ACKs that arrived, in the order the wire had them. Many
/// share a microsecond, so their times do not order them.
fn seen(r: &Remote<'_>) -> Vec<(i64, Seen)> {
    let arrived = r.w.events().iter().filter(|e| !e.sent && !e.dropped);
    arrived
        .filter_map(|e| {
            let seen = if e.direction == Direction::In {
                let t = tcp_to(&e.frame, r.theirs).filter(|t| t.has(flag::ACK))?;
                Seen::Ack(r.off(t.ack))
            } else {
                let t = tcp_to(&e.frame, r.ours).filter(|t| !t.payload.is_empty())?;
                let start = r.off(t.seq);
                Seen::Sent(start, start + t.payload.len() as u64)
            };
            Some((e.time_us, seen))
        })
        .collect()
}

/// Fails on new data past the cwnd of `NewReno` ([`newreno_window`]) and, in the
/// same run, past that of Proportional Rate Reduction ([`prr::window`]): RFC
/// 9937 section 5 says that PRR "MAY be used in conjunction with" `NewReno`'s
/// loss detection, and then it sets cwnd in its place.
fn recovery_window(events: &[(i64, Seen)], smss: u64) -> Result<(), String> {
    newreno_window(events, smss)
        .or_else(|newreno| prr::window(events, smss).map_err(|prr| format!("{newreno}; and {prr}")))
}

/// RFC 5681 section 3.2 and RFC 6582 section 3.2 replayed from the wire:
/// the most cwnd may be in each `NewReno` fast recovery, from the ACKs the
/// harness sent and the data the stack sent; fails at the first segment of
/// new data that went past SND.UNA + cwnd. On the third duplicate ACK
/// "ssthresh = max (`FlightSize` / 2, 2*SMSS)" (equation 4), where "additional
/// data sent in limited transmit MUST NOT be included", and "cwnd
/// set to ssthresh plus 3*SMSS"; "For each additional duplicate ACK received ...
/// cwnd MUST be incremented by SMSS"; on a partial ACK (RFC 6582 3.2 step
/// 5): "Deflate the congestion window by the amount of new data acknowledged by the
/// Cumulative acknowledgment field. If the partial ACK acknowledges at
/// least one SMSS of new data, then add back SMSS bytes to the congestion
/// window. ... Send a new segment if permitted by the new value of cwnd."
/// A recovery ends at the full ACK ("acknowledges all of the data up to
/// and including recover"), or at a resend 200 ms or more after the
/// stack's last segment (its retransmission timer, which sets cwnd by
/// other rules: the monitor's "loss-window").
#[allow(
    clippy::too_many_lines,
    reason = "one replay: the RFC's steps on each ACK and each segment in turn"
)]
fn newreno_window(events: &[(i64, Seen)], smss: u64) -> Result<(), String> {
    let (mut una, mut max_sent, mut dup) = (0u64, 0u64, 0u32);
    let mut flight = 0;
    let mut last_sent: Option<i64> = None;
    // In recovery: cwnd, recover, ssthresh, partial ACKs so far.
    let mut recovery: Option<(u64, u64, u64, u32)> = None;
    let mut last_recover: Option<u64> = None;
    for &(at, seen) in events {
        if let Seen::Sent(start, end) = seen {
            if start < max_sent && last_sent.is_some_and(|l| at - l >= 200_000) {
                recovery = None;
            }
            last_sent = Some(at);
            if end > max_sent {
                if let Some((cwnd, _, ssthresh, partials)) = recovery
                    && end - una > cwnd
                {
                    return Err(format!(
                        "new data {start}..{end} sent in fast recovery with {} octets past SND.UNA {una}: over the cwnd of {cwnd} RFC 6582 3.2 allows (SMSS {smss}, ssthresh {ssthresh}, after {partials} partial ACKs: \"Deflate the congestion window by the amount of new data acknowledged ... Send a new segment if permitted by the new value of cwnd\")",
                        end - una
                    ));
                }
                max_sent = end;
            }
            continue;
        }
        let Seen::Ack(a) = seen else { continue };
        if a > max_sent + 1 {
            continue;
        }
        if a == una {
            if max_sent > una {
                dup += 1;
                if dup == 1 {
                    flight = max_sent - una;
                }
                match &mut recovery {
                    Some((cwnd, ..)) => *cwnd += smss,
                    None if dup == 3 && last_recover.is_none_or(|rv| una > rv) => {
                        let ssthresh = (flight / 2).max(2 * smss);
                        recovery = Some((ssthresh + 3 * smss, max_sent, ssthresh, 0));
                    }
                    None => {}
                }
            }
        } else if a > una {
            if let Some((cwnd, recover, ssthresh, partials)) = recovery {
                if a >= recover {
                    recovery = None;
                    last_recover = Some(recover);
                } else {
                    let acked = a - una;
                    let back = if acked >= smss { smss } else { 0 };
                    recovery = Some((
                        cwnd.saturating_sub(acked) + back,
                        recover,
                        ssthresh,
                        partials + 1,
                    ));
                }
            }
            una = a;
            dup = 0;
        }
    }
    Ok(())
}

/// Four segments of one window lost, with SACK: RFC 6675 section 5
/// repairs every hole the scoreboard shows lost (`NextSeg ()` rule 1) as
/// the pipe allows, with no retransmission timeout. The harness answers
/// at once, so a pause of 200 ms or more is the timer. (A segment sent
/// first after the recovery point and lost is a new loss that the
/// recovery rules may leave to the timer, RFC 6582 3.2 step 2: none is
/// lost here.)
fn sack_recovery(r: &mut Remote<'_>) -> Result<(), String> {
    repaired_without_timer(r, &[10, 12, 14, 16])
}

/// Receives with `lost` segments lost once; fails on a pause of 200 ms or
/// more before a resend.
fn repaired_without_timer(r: &mut Remote<'_>, lost: &'static [u32]) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            lose: lost,
            ..RECEIVE
        },
        30_000,
    )?;
    no_timer_pause(r)
}

/// Each `NewReno` fast recovery's start, replayed from the wire as
/// [`newreno_window`] replays it: the moment of the third duplicate ACK
/// that began it, and its `recover`, the offset of the highest octet sent
/// by then (RFC 6582 section 3.2, 2: "the value of recover is incremented
/// to the value of the highest sequence number transmitted by the TCP so
/// far").
fn recover_points(r: &Remote<'_>) -> Vec<(i64, u64)> {
    let (mut una, mut max_sent, mut dup) = (0u64, 0u64, 0u32);
    let mut recover: Option<u64> = None;
    let mut last_recover: Option<u64> = None;
    let mut points = Vec::new();
    for (at, seen) in seen(r) {
        let a = match seen {
            Seen::Ack(a) => a,
            Seen::Sent(_, end) => {
                max_sent = max_sent.max(end);
                continue;
            }
        };
        if a > max_sent + 1 {
            continue;
        }
        if a == una {
            if max_sent > una {
                dup += 1;
                // RFC 6582 section 3.2, 2: a new recovery only when "the
                // Cumulative Acknowledgment field covers more than recover".
                if recover.is_none() && dup == 3 && last_recover.is_none_or(|rv| una > rv + 1) {
                    recover = Some(max_sent - 1);
                    points.push((at, max_sent - 1));
                }
            }
        } else if a > una {
            if let Some(rv) = recover
                && a > rv
            {
                recover = None;
                last_recover = Some(rv);
            }
            una = a;
            dup = 0;
        }
    }
    points
}

/// As [`no_timer_pause`], except for a hole above the `recover` of the
/// fast recovery the pause came in: that segment was first sent after
/// the third duplicate ACK, so its loss is a new one that `NewReno` leaves
/// to the retransmission timer: RFC 6582 section 3.2 retransmits on a
/// partial ACK ("If this ACK does *not* acknowledge all of the data up to
/// and including recover ... retransmit the first unacknowledged
/// segment") and exits at a full one ("Exit the fast recovery
/// procedure"); RFC 6298 (5.4) then retransmits on the timer. A pause
/// before resending a hole at or below `recover` still fails.
fn no_timer_pause_to_recover(r: &Remote<'_>) -> Result<(), String> {
    let points = recover_points(r);
    let first = r
        .log
        .iter()
        .find(|(_, s)| !s.payload.is_empty())
        .map_or(0, |x| x.0);
    let data = data_after(r, first);
    for pair in data.windows(2) {
        let at = r.off(pair[1].1.seq);
        if pair[1].0 - pair[0].0 >= 200_000 && at < r.got {
            let recover = points
                .iter()
                .rev()
                .find(|(t, _)| *t <= pair[0].0)
                .map(|(_, rv)| *rv);
            if recover.is_some_and(|rv| at > rv) {
                continue;
            }
            return Err(format!(
                "a pause of {} ms before resending {at}, at or below recover {} (the harness answers at once: a retransmission timeout, not loss recovery; RFC 6582 3.2 step 5, RFC 6675 section 5)",
                (pair[1].0 - pair[0].0) / 1000,
                recover.map_or_else(|| "(no fast recovery)".to_string(), |rv| rv.to_string()),
            ));
        }
    }
    Ok(())
}

/// Fails on a pause of 200 ms or more before a resend of what the harness
/// had not yet taken in order.
fn no_timer_pause(r: &Remote<'_>) -> Result<(), String> {
    let first = r
        .log
        .iter()
        .find(|(_, s)| !s.payload.is_empty())
        .map_or(0, |x| x.0);
    let data = data_after(r, first);
    for pair in data.windows(2) {
        if pair[1].0 - pair[0].0 >= 200_000 && r.off(pair[1].1.seq) < r.got {
            return Err(format!(
                "a pause of {} ms before resending {} (the harness answers at once: a retransmission timeout, not loss recovery; RFC 6582 3.2 step 5, RFC 6675 section 5)",
                (pair[1].0 - pair[0].0) / 1000,
                r.off(pair[1].1.seq)
            ));
        }
    }
    Ok(())
}

/// ACKs of data never sent mixed in, and a segment lost: RFC 9293
/// 3.10.7.4: "If the ACK acks something not yet sent (SEG.ACK >
/// SND.NXT), then send an ACK, drop the segment, and return." The lost
/// segment must still go again, and the stack must answer the impossible
/// ACKs.
fn ack_unsent(r: &mut Remote<'_>) -> Result<(), String> {
    ack_unsent_with(r, false)
}

fn ack_unsent_with(r: &mut Remote<'_>, near: bool) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            lose: &[7],
            unsent_every: 3,
            unsent_near: near,
            ..RECEIVE
        },
        30_000,
    )?;
    let bogus: Vec<i64> = r
        .acks
        .iter()
        .filter(|(at, ack, _)| {
            let sent = r
                .log
                .iter()
                .filter(|(t, s)| t <= at && !s.payload.is_empty())
                .map(|(_, s)| r.off(s.seq) + s.payload.len() as u64 + u64::from(s.has(flag::FIN)))
                .max()
                .unwrap_or(0);
            r.off(*ack) > sent + 1 && r.off(*ack) < 1 << 31
        })
        .map(|a| a.0)
        .collect();
    let answered = bogus
        .iter()
        .filter(|at| {
            r.log.iter().any(|(t, s)| {
                *t >= **at && *t < **at + 50_000 && s.payload.is_empty() && s.has(flag::ACK)
            })
        })
        .count();
    if !bogus.is_empty() && answered == 0 {
        return Err(format!(
            "none of {} ACKs of unsent data answered with an ACK (RFC 9293 3.10.7.4)",
            bogus.len()
        ));
    }
    Ok(())
}

/// Random losses of data (and of the harness's ACKs), drawn from the seed.
fn random_loss(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            loss_ppm: 20_000,
            ..RECEIVE
        },
        120_000,
    )
}

fn random_loss_big(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            window: 256 * 1024,
            loss_ppm: 10_000,
            ..RECEIVE
        },
        120_000,
    )
}

/// At most this many of the harness's ACKs lost in a row in
/// `snd-random-ack-loss`.
const ACK_LOSS_RUN: u32 = 5;

/// 30% of the ACKs lost, never more than [`ACK_LOSS_RUN`] in a row. Each run
/// of lost ACKs for the last data out costs a correct sender a backed-off
/// series of retransmissions (RFC 6298 5.5: 1, 2, 4, ... s from a 1 s RTO,
/// 2.4), `2^(ACK_LOSS_RUN + 1) - 1` s at most before one is answered; the
/// budget covers two such series on top of 60 s for the transfer. Without
/// the bound, seed 200000314304 lost 7 in a row: the eighth resend was due
/// at 127 s, past the old 120 s budget.
fn random_ack_loss(r: &mut Remote<'_>) -> Result<(), String> {
    let series_ms = ((1i64 << (ACK_LOSS_RUN + 1)) - 1) * 1000;
    bulk(
        r,
        &Policy {
            loss_ppm: 5_000,
            ack_loss_ppm: 300_000,
            ack_loss_run: ACK_LOSS_RUN,
            ..RECEIVE
        },
        60_000 + 2 * series_ms,
    )
}

fn random_heavy_loss(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(
        r,
        &Policy {
            loss_ppm: 100_000,
            ack_loss_ppm: 50_000,
            ..RECEIVE
        },
        300_000,
    )
}

/// The cases with random losses: (name, offer, application, receiver).
fn random_cases() -> Vec<(&'static str, Open, Send, Script)> {
    let half_mib = Send {
        total: 512 * 1024,
        ..SEND
    };
    let big = Send {
        total: 2 * 1024 * 1024,
        tx_bytes: 256 * 1024,
        ..SEND
    };
    vec![
        ("snd-random-loss", OPEN, half_mib, random_loss),
        (
            "snd-random-loss-sack",
            Open { sack: true, ..OPEN },
            half_mib,
            random_loss,
        ),
        (
            "snd-random-loss-sack-ts-wscale",
            Open {
                sack: true,
                ts: true,
                wscale: Some(7),
                ..OPEN
            },
            big,
            random_loss_big,
        ),
        (
            "snd-random-ack-loss",
            Open { sack: true, ..OPEN },
            half_mib,
            random_ack_loss,
        ),
        (
            "snd-random-heavy-loss",
            OPEN,
            Send {
                total: 128 * 1024,
                ..SEND
            },
            random_heavy_loss,
        ),
        (
            "snd-random-heavy-loss-sack",
            Open { sack: true, ..OPEN },
            Send {
                total: 128 * 1024,
                ..SEND
            },
            random_heavy_loss,
        ),
    ]
}

/// Eleven full segments of MSS 1460: a window the stack fills exactly.
const ELEVEN: u32 = 11 * 1460;

/// As [`ack_unsent`], each impossible ACK 1000 octets past what the stack
/// has sent when it goes (an off-by-a-little check of SEG.ACK > SND.NXT).
fn ack_unsent_near(r: &mut Remote<'_>) -> Result<(), String> {
    ack_unsent_with(r, true)
}

/// The receiver offers a window of 100 octets after every ACK for 2 s,
/// then opens it. RFC 9293 3.8.6.2.1: "A TCP implementation MUST include
/// a SWS avoidance algorithm in the sender (MUST-38)": with more queued
/// than the usable window, the sender sends when a full segment fits, or
/// at least Fs = 1/2 of the largest window offered, or the override
/// timeout ("in the range 0.1 - 1.0 seconds") runs out. A segment
/// of 100 octets at every ACK is silly window syndrome.
fn sws_tiny_window(r: &mut Remote<'_>) -> Result<(), String> {
    fill_to(r, 8 * 1024, 65535, 3_000);
    let start = r.now();
    let mut small = 0u32;
    while r.now() - start < 2_000_000 {
        let before = r.got;
        let segments = r.wait(STEP_US);
        small += segments
            .iter()
            .filter(|t| !t.payload.is_empty() && t.payload.len() <= 100)
            .count() as u32;
        if r.got > before || segments.iter().any(|t| !t.payload.is_empty()) {
            r.ack(100);
        }
    }
    // An override timeout of at least 0.1 s allows at most 20 in 2 s.
    let problem = (small > 20).then(|| format!(
        "{small} segments of 100 octets or less in 2 s of a 100-octet window (RFC 9293 3.8.6.2.1 MUST-38: sender SWS avoidance; the override timeout is 0.1 to 1.0 s)"
    ));
    bulk(r, &RECEIVE, 30_000)?;
    problem.map_or(Ok(()), Err)
}

/// The receiver SACKs a block and then reneges: it drops the block and
/// acknowledges without it. RFC 2018 section 8: "the sender MUST NOT discard
/// data before it is acknowledged by the Acknowledgment Number field in the
/// TCP header", and must resend it after a timeout (section 5: the sender
/// "SHOULD turn off all of the `SACKed` bits"). The stream must still arrive
/// whole.
fn sack_renege(r: &mut Remote<'_>) -> Result<(), String> {
    // Lose the 5th segment; SACK what follows.
    let start = r.now();
    let mut index = 0u32;
    let mut frontier = 0u64;
    let mut hole = None;
    while r.highest < 16 * 1024 && r.now() - start < 3_000_000 {
        let segments = r.wait_raw(STEP_US);
        for t in &segments {
            if t.payload.is_empty() {
                continue;
            }
            let off = r.off(t.seq);
            if off >= frontier {
                index += 1;
                frontier = off + t.payload.len() as u64;
                if index == 5 {
                    hole = Some(off);
                    continue;
                }
            }
            r.take(t);
            r.ack(65535);
        }
    }
    if hole.is_none() {
        return Err("fewer than 5 segments sent".into());
    }
    // Renege: forget everything held past the hole.
    r.renege();
    for _ in 0..3 {
        r.ack(65535);
    }
    bulk(r, &RECEIVE, 60_000)
}

/// The SYN,ACK offers a window of zero; it opens 3 s later. The stack
/// has text queued and no window ever: it must probe (RFC 9293 3.8.6.1
/// MUST-35).
fn syn_window_zero(r: &mut Remote<'_>) -> Result<(), String> {
    let start = r.now();
    let mut probes = 0;
    while r.now() - start < 3_000_000 {
        let segments = r.wait_raw(STEP_US);
        let rcv_nxt = r.rcv_nxt();
        if segments.iter().any(|t| is_probe(t, rcv_nxt)) {
            probes += 1;
        }
        if segments
            .iter()
            .any(|t| !t.payload.is_empty() || t.has(flag::FIN) || t.seq != rcv_nxt)
        {
            r.ack(0);
        }
    }
    r.ack(65535);
    bulk(r, &RECEIVE, 30_000)?;
    if probes == 0 {
        return Err(
            "no zero-window probe in 3 s of a window that was zero from the SYN,ACK (RFC 9293 3.8.6.1 MUST-35)"
                .into(),
        );
    }
    Ok(())
}

/// The application sends 64 KiB, sends nothing for 3 s, then 64 KiB
/// more. RFC 5681 4.1: "TCP SHOULD set cwnd to no more than RW before
/// beginning transmission if the TCP has not sent data in an interval
/// exceeding the retransmission timeout", RW = min(IW, cwnd): the burst
/// after the pause, before an ACK can come back, is at most IW (RFC 5681
/// 3.1: 2, 3 or 4 segments by SMSS). The stack's SMSS lies between its
/// largest segment and the MSS the harness offered; the burst is judged
/// against the most any SMSS there allows. Fictionet's IW is ten segments
/// (`rfc/tcp/DEVIATIONS.md`, "The initial window is ten segments").
fn idle_restart(r: &mut Remote<'_>) -> Result<(), String> {
    bulk(r, &RECEIVE, 30_000)?;
    let largest = r
        .log
        .iter()
        .map(|(_, t)| t.payload.len() as u64)
        .max()
        .unwrap_or(0);
    let offered = u64::from(r.open.mss.unwrap_or(536)).max(largest);
    let data: Vec<(i64, u64, u64)> = r
        .log
        .iter()
        .filter(|(_, t)| !t.payload.is_empty())
        .map(|(at, t)| (*at, r.off(t.seq), t.payload.len() as u64))
        .collect();
    let Some(after) = data.windows(2).find(|w| w[1].0 - w[0].0 >= 2_000_000) else {
        return Err("no pause of 2 s in what the stack sent".into());
    };
    let (resumed, from, _) = after[1];
    let answered = r
        .acks
        .iter()
        .find(|(at, ack, _)| *at >= resumed && r.off(*ack) > from)
        .map_or(i64::MAX, |a| a.0);
    let sent: Vec<u64> = data
        .iter()
        .filter(|(at, start, _)| *at >= resumed && *at <= answered && *start >= from)
        .map(|(_, _, len)| *len)
        .collect();
    within_restart_window(&sent, (largest, offered), r.own_initial_window)
}

/// Holds what went at once after a pause, `sent`, to the restart window, for an
/// SMSS between `largest` and `offered`.
fn within_restart_window(
    sent: &[u64],
    (largest, offered): (u64, u64),
    own_initial_window: Option<u64>,
) -> Result<(), String> {
    let (iw, segments) = match own_initial_window {
        Some(segments) => (segments * offered, segments),
        None => (
            crate::monitor::initial_window_max(largest, offered),
            crate::monitor::iw_segments(largest),
        ),
    };
    let burst: u64 = sent.iter().sum();
    if burst > iw || sent.len() as u64 > segments {
        return Err(format!(
            "{burst} octets in {} segments sent after 3 s idle before an ACK could come: over the restart window RW = min(IW, cwnd) <= {iw} octets, {segments} segments, for an SMSS between {largest} and {offered} (RFC 5681 4.1 SHOULD, IW by 3.1)",
            sent.len()
        ));
    }
    Ok(())
}

/// A zero window in the middle of timeout recovery, with SND.NXT below
/// SND.MAX. The stack has a flight out that is lost whole; its
/// retransmission timer goes off and it resends from SND.UNA (RFC 6298
/// 5.4, RFC 5681 3.1: cwnd one segment). The harness takes that one
/// segment and acknowledges it with a zero window, so SND.UNA = SND.NXT
/// with SND.MAX far ahead and nothing usable. It answers the probes with
/// the window still shut for 5 s, then opens it. Every octet must still
/// arrive, each sent before it is resent (the monitor's "seq-skipped"),
/// and the probe goes at SND.NXT (RFC 9293 3.8.6.1).
fn rto_then_zero_window(r: &mut Remote<'_>) -> Result<(), String> {
    rto_then_shut(r)?;
    r.ack(65535);
    bulk(r, &RECEIVE, 60_000)
}

/// The part of [`rto_then_zero_window`] up to the window opening: a flight
/// lost whole, the timer's resend taken alone with the window shut at its
/// end, and 5 s of the stack's probes answered with the window still
/// shut, none of them taken.
fn rto_then_shut(r: &mut Remote<'_>) -> Result<(), String> {
    // Acknowledge up to 16 KiB with a wide window; what goes after the
    // last ACK is the flight that is lost.
    let start = r.now();
    while r.got < 16 * 1024 && r.now() - start < 3_000_000 {
        let before = r.got;
        r.wait(STEP_US);
        if r.got > before {
            r.ack(65535);
        }
    }
    let flight_from = r.got;
    // Lose everything until the timer resends SND.UNA.
    let dark = r.now();
    let mut seen = 0;
    let resent = loop {
        if r.now() - dark > 10_000_000 {
            return Err("no retransmission in 10 s with a flight lost whole".into());
        }
        let segments = r.wait_raw(STEP_US);
        let at = segments
            .iter()
            .find(|t| !t.payload.is_empty() && r.off(t.seq) == flight_from);
        if let Some(t) = at {
            // The first is the flight's own; the next is the resend.
            seen += 1;
            if seen == 2 {
                break t.clone();
            }
        }
    };
    if r.highest <= flight_from + resent.payload.len() as u64 {
        return Err(format!(
            "the flight lost was only {} octets: SND.NXT cannot fall below SND.MAX",
            r.highest - flight_from
        ));
    }
    // Take the resent segment alone and shut the window at its end.
    r.take(&resent);
    r.ack(0);
    let closed = r.now();
    while r.now() - closed < 5_000_000 {
        let segments = r.wait_raw(STEP_US);
        if segments.iter().any(|t| t.has(flag::RST)) {
            return Err("the stack reset the connection while the window was shut".into());
        }
        let rcv_nxt = r.rcv_nxt();
        if segments
            .iter()
            .any(|t| !t.payload.is_empty() || t.has(flag::FIN) || t.seq != rcv_nxt)
        {
            r.ack(0);
        }
    }
    Ok(())
}

/// As [`rto_then_zero_window`], and when the window opens, how soon the
/// octet at RCV.NXT goes again: the zero-window probes carried it and the
/// harness never took it, so it is the oldest octet not acknowledged and
/// lies in the window now offered. A zero-window probe is not a
/// retransmission by the timer (RFC 9293 3.8.6.1), so a sender that keeps
/// SND.NXT at the probe's octet sends it at once; one whose probe moved
/// SND.NXT past it leaves it to the retransmission timer. The RFC allows
/// both (RFC 9293 3.8.6 asks only that the old unacknowledged data in the
/// window be retransmitted "normally", SHLD-16), so a wait of 200 ms or
/// more (the harness answers at once) is the note "probe-octet", not a
/// failure.
fn rto_zero_window_reopen(r: &mut Remote<'_>) -> Result<(), String> {
    rto_then_shut(r)?;
    let at = r.got;
    r.ack(65535);
    let opened = r.now();
    bulk(r, &RECEIVE, 60_000)?;
    probe_octet_note(r, at, opened);
    Ok(())
}

/// The note "probe-octet" when the octet at `at`, which zero-window probes
/// carried and the harness never took, went again 200 ms or more after the
/// window opened at `opened`, or never.
fn probe_octet_note(r: &mut Remote<'_>, at: u64, opened: i64) {
    let again = r
        .log
        .iter()
        .find(|(t, s)| {
            let start = r.off(s.seq);
            *t >= opened && start <= at && at < start + s.payload.len() as u64
        })
        .map(|(t, _)| *t);
    let detail = match again {
        Some(t) if t - opened < 200_000 => return,
        Some(t) => format!(
            "the octet at {at}, carried by zero-window probes the peer never took, went again {} ms after the window opened: the retransmission timer's, though it lay in the window (RFC 9293 3.8.6.1: a zero-window probe is no timer resend; 3.8.6 SHLD-16: retransmit the old unacknowledged data in the window)",
            (t - opened) / 1000
        ),
        None => format!(
            "the octet at {at}, carried by zero-window probes the peer never took, never went again after the window opened"
        ),
    };
    r.notes.push(("probe-octet", detail));
}

/// RFC 9293 3.10.7.4, fifth check: "if the ACK bit is off, drop the
/// segment and return". With ECN agreed, a data segment without ACK marked
/// Congestion Experienced is dropped whole: nothing in it is processed, so
/// it sets no ECN-Echo (RFC 3168 6.1.3 sets ECN-Echo for "a CE data packet"
/// the receiver takes). The stack's segments after it, until a segment the
/// stack does take is marked, carry no ECE. Then, as the control, an
/// acceptable data segment with ACK marked CE must be echoed (RFC 3168
/// 6.1.3: "the TCP data receiver sets the ECN-Echo flag in the TCP header of the
/// subsequent ACK packet").
fn ce_without_ack(r: &mut Remote<'_>) -> Result<(), String> {
    fill_to(r, 8 * 1024, 65535, 3_000);
    r.ack(65535);
    let seq = r.snd_nxt;
    r.segment_ce(flag::PSH, seq, 0, 65535, 10);
    let dropped = r.now();
    let start = r.now();
    while r.highest < 24 * 1024 && r.now() - start < 5_000_000 {
        let before = r.got;
        r.wait(STEP_US);
        if r.got > before {
            r.ack(65535);
        }
    }
    let marked = r.now();
    let echoed = r
        .log
        .iter()
        .find(|(t, s)| *t >= dropped && *t < marked && s.has(flag::ECE))
        .map(|(t, s)| (*t, s.seq));
    // The control: data the stack takes, marked CE.
    let ack = r.rcv_nxt();
    r.segment_ce(flag::ACK | flag::PSH, seq, ack, 65535, 10);
    r.snd_nxt = seq.wrapping_add(10);
    bulk(r, &RECEIVE, 30_000)?;
    if !r.ecn.agreed {
        return Ok(());
    }
    if let Some((t, at)) = echoed {
        return Err(format!(
            "ECN-Echo on the segment at {} sent {} ms after a CE-marked data segment without ACK (RFC 9293 3.10.7.4: \"if the ACK bit is off, drop the segment and return\"; RFC 3168 6.1.3 echoes CE on data the receiver takes)",
            r.off(at),
            (t - dropped) / 1000
        ));
    }
    if !r.log.iter().any(|(t, s)| *t >= marked && s.has(flag::ECE)) {
        return Err("no ECN-Echo after an acceptable CE-marked data segment with ACK (RFC 3168 6.1.3: \"the TCP data receiver sets the ECN-Echo flag in the TCP header of the subsequent ACK packet\"): the control failed, so the drop above shows nothing".into());
    }
    Ok(())
}

/// A receiver that does many things at random, from the seed: it loses
/// segments (2%) and its own ACKs (10%), takes only part of a segment
/// (2%), sends an ACK two to four times (5%) or an older one after it
/// (5%), shrinks its window (3%) and shuts it for up to 3 s (1%, probes
/// answered with the window still shut, then a window update). Whatever
/// it does, the stream must arrive whole and every rule hold.
#[allow(
    clippy::too_many_lines,
    reason = "one receive loop with each random behavior in place"
)]
fn chaos(r: &mut Remote<'_>) -> Result<(), String> {
    let full = r.open.window;
    let start = r.now();
    let mut shut_until: Option<i64> = None;
    let mut last_ack = r.rcv_nxt();
    let mut quiet = r.now();
    loop {
        // 300 s of simulated time per 512 KiB: the timer repairs many of
        // the losses (a loss in the first segment after a recovery point,
        // or with ACKs lost), and it backs off.
        let limit_s = 300 * (r.send.total / (512 * 1024)).max(1);
        if r.now() - start > limit_s as i64 * 1_000_000 {
            return Err(format!(
                "the stream did not end in {limit_s} s: {} of {} octets in order",
                r.got, r.send.total
            ));
        }
        if r.fin_in() && r.our_fin_acked {
            return Ok(());
        }
        let segments = r.wait_raw(STEP_US);
        if segments.iter().any(|t| t.has(flag::RST)) {
            return Err("the stack reset the connection".into());
        }
        let shut = shut_until.is_some_and(|u| r.now() < u);
        if !shut && shut_until.is_some() {
            shut_until = None;
            r.ack(full);
        }
        let mut owed = 0;
        for t in &segments {
            if t.payload.is_empty() && !t.has(flag::FIN) {
                continue;
            }
            quiet = r.now();
            owed += 1;
            if shut || r.draw(20_000) {
                continue;
            }
            if t.payload.len() > 1 && r.draw(20_000) {
                let mut part = t.clone();
                let keep = 1 + (r.rng as usize % (t.payload.len() - 1));
                part.payload.truncate(keep);
                part.flags &= !flag::FIN;
                r.take(&part);
            } else {
                r.take(t);
            }
        }
        if owed == 0 && r.now() - quiet > 200_000 {
            // Nothing for 200 ms: a window update, in case one was lost.
            quiet = r.now();
            owed = 1;
        }
        for _ in 0..owed {
            if r.draw(100_000) {
                continue;
            }
            let ack = r.rcv_nxt();
            let window = if shut {
                0
            } else if r.draw(30_000) {
                // A shrink: the edge moves left, never below the ACK.
                (r.rng % u64::from(full)) as u32
            } else {
                full
            };
            let window = if !shut && r.draw(10_000) {
                shut_until = Some(r.now() + (r.rng % 3_000_000) as i64);
                0
            } else {
                window
            };
            let copies = if r.draw(50_000) { 2 + r.rng % 3 } else { 1 };
            for _ in 0..copies {
                r.ack_with(ack, window);
            }
            if r.draw(50_000) && last_ack != ack {
                r.ack_with(last_ack, window);
            }
            last_ack = ack;
        }
        if r.fin_in() && r.our_fin.is_none() && !shut {
            r.fin(full);
        }
    }
}

/// Every case.
#[allow(clippy::too_many_lines, reason = "a table, one entry a case")]
#[must_use]
pub fn all() -> Vec<Case> {
    let case = |name, script: Script| Case {
        name,
        open: OPEN,
        send: SEND,
        wrap: false,
        linux: OnLinux::Once,
        script,
        seeds: false,
        congestion: None,
        mtu: 1500,
    };
    let mut all = vec![
        case("snd-plain", plain),
        case("snd-window-shrink", window_shrink),
        Case {
            open: Open {
                window: ELEVEN,
                ..OPEN
            },
            ..case("snd-zero-window", |r| zero_window(r, 8_000, false))
        },
        Case {
            open: Open {
                window: ELEVEN,
                ..OPEN
            },
            ..case("snd-zero-window-update-lost", |r| {
                zero_window(r, 3_000, true)
            })
        },
        Case {
            open: Open {
                window: ELEVEN,
                ..OPEN
            },
            send: Send {
                total: 256 * 1024,
                ..SEND
            },
            ..case("snd-zero-window-long", |r| zero_window(r, 40_000, false))
        },
        Case {
            open: Open {
                window: 16384,
                ..OPEN
            },
            ..case("snd-zero-window-in-flight", zero_window_in_flight)
        },
        Case {
            open: Open {
                window: 16384,
                ts: true,
                ..OPEN
            },
            ..case("snd-zero-window-in-flight-ts", zero_window_in_flight)
        },
        case("snd-stale-window-update", stale_window_update),
        case("snd-window-updates", window_updates),
        Case {
            open: Open {
                mss: Some(1),
                ..OPEN
            },
            send: Send { total: 600, ..SEND },
            ..case("snd-mss-1", plain)
        },
        Case {
            open: Open { mss: None, ..OPEN },
            ..case("snd-mss-none-536", plain)
        },
        Case {
            open: Open {
                mss: Some(536),
                sack: true,
                ts: true,
                ..OPEN
            },
            ..case("snd-mss-536-ts-sack", |r| {
                bulk(
                    r,
                    &Policy {
                        lose: &[5, 9],
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        Case {
            open: Open {
                mss: Some(1220),
                ..OPEN
            },
            ..case("snd-mss-1220", plain)
        },
        Case {
            open: Open {
                mss: Some(999),
                ts: true,
                ..OPEN
            },
            ..case("snd-mss-999-ts", |r| {
                bulk(
                    r,
                    &Policy {
                        lose: &[4],
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        Case {
            open: Open {
                wscale: Some(0),
                ..OPEN
            },
            send: Send {
                total: 256 * 1024,
                ..SEND
            },
            ..case("snd-wscale-0", plain)
        },
        Case {
            open: Open {
                wscale: Some(14),
                ..OPEN
            },
            send: Send {
                total: 1024 * 1024,
                tx_bytes: 256 * 1024,
                ..SEND
            },
            ..case("snd-wscale-14-2^30", window_2_30)
        },
        Case {
            open: Open {
                wscale: Some(14),
                ..OPEN
            },
            send: Send {
                total: 128 * 1024,
                ..SEND
            },
            ..case("snd-wscale-14-one-unit", window_one_unit)
        },
        Case {
            open: Open {
                wscale: Some(7),
                sack: true,
                ..OPEN
            },
            send: Send {
                total: 4 * 1024 * 1024,
                tx_bytes: 256 * 1024,
                ..SEND
            },
            wrap: true,
            ..case("snd-wrap-loss-sack", |r| {
                bulk(
                    r,
                    &Policy {
                        window: 256 * 1024,
                        lose: &[40, 41, 900, 1500, 1501, 1503, 2500, 2870],
                        ..RECEIVE
                    },
                    60_000,
                )
            })
        },
        Case {
            open: Open {
                wscale: Some(7),
                ..OPEN
            },
            send: Send {
                total: 4 * 1024 * 1024,
                tx_bytes: 256 * 1024,
                ..SEND
            },
            wrap: true,
            ..case("snd-wrap-loss", |r| {
                bulk(
                    r,
                    &Policy {
                        window: 256 * 1024,
                        lose: &[40, 900, 1500, 1502, 2500, 2870],
                        ..RECEIVE
                    },
                    60_000,
                )
            })
        },
        Case {
            open: Open { sack: true, ..OPEN },
            send: Send {
                total: 256 * 1024,
                ..SEND
            },
            ..case("snd-loss-mid-window-sack", |r| {
                bulk(
                    r,
                    &Policy {
                        lose: &[10, 12, 14, 30],
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        Case {
            send: Send {
                total: 256 * 1024,
                ..SEND
            },
            ..case("snd-loss-mid-window", |r| {
                bulk(
                    r,
                    &Policy {
                        lose: &[10, 12, 14, 30],
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        Case {
            send: Send {
                total: 256 * 1024,
                ..SEND
            },
            ..case("snd-dupack-storm", dupack_storm)
        },
        Case {
            send: Send {
                total: 256 * 1024,
                ..SEND
            },
            ..case("snd-newreno-partial", newreno_partial)
        },
        Case {
            send: Send {
                total: 128 * 1024,
                ..SEND
            },
            ..case("snd-partial-acks", |r| {
                bulk(
                    r,
                    &Policy {
                        partial: true,
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        Case {
            send: Send {
                total: 128 * 1024,
                ..SEND
            },
            ..case("snd-ack-unsent", ack_unsent)
        },
        Case {
            send: Send {
                total: 128 * 1024,
                ..SEND
            },
            ..case("snd-ack-unsent-near", ack_unsent_near)
        },
        Case {
            send: Send {
                total: 128 * 1024,
                ..SEND
            },
            ..case("snd-acks-reordered", |r| {
                bulk(
                    r,
                    &Policy {
                        swap: true,
                        lose: &[20],
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        case("snd-blackout-backoff", blackout),
        Case {
            open: Open { ts: true, ..OPEN },
            ..case("snd-blackout-backoff-ts", blackout)
        },
        Case {
            send: Send {
                total: 20 * 1024,
                ..SEND
            },
            ..case("snd-fin-lost", fin_lost)
        },
        Case {
            open: Open {
                window: ELEVEN,
                ..OPEN
            },
            send: Send {
                total: 40 * 1024,
                ..SEND
            },
            ..case("snd-close-zero-window", close_zero_window)
        },
        Case {
            send: Send {
                total: 8 * 1024,
                ..SEND
            },
            ..case("snd-simultaneous-close", simultaneous_close)
        },
        Case {
            send: Send {
                total: 3000,
                chunk: 10,
                every_us: 2000,
                ..SEND
            },
            linux: OnLinux::Never,
            ..case("snd-nagle-small-writes", nagle)
        },
        Case {
            send: Send {
                total: 3000,
                chunk: 10,
                every_us: 2000,
                nagle: false,
                ..SEND
            },
            linux: OnLinux::Never,
            ..case("snd-nagle-off-small-writes", |r| {
                bulk(
                    r,
                    &Policy {
                        delay_us: 100_000,
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        Case {
            send: Send {
                total: 256 * 1024,
                tx_bytes: 2048,
                ..SEND
            },
            ..case("snd-buffer-full", |r| {
                bulk(
                    r,
                    &Policy {
                        delay_us: 20_000,
                        every: 2,
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
        Case {
            open: Open { sack: true, ..OPEN },
            send: Send {
                total: 256 * 1024,
                chunk: 4096,
                every_us: 5000,
                ..SEND
            },
            linux: OnLinux::Never,
            ..case("snd-write-during-recovery", |r| {
                bulk(
                    r,
                    &Policy {
                        lose: &[15, 40, 41, 90],
                        ..RECEIVE
                    },
                    30_000,
                )
            })
        },
    ];
    all.push(Case {
        send: Send {
            total: 128 * 1024,
            ..SEND
        },
        ..case("snd-sws-tiny-window", sws_tiny_window)
    });
    all.push(Case {
        open: Open { sack: true, ..OPEN },
        send: Send {
            total: 128 * 1024,
            ..SEND
        },
        ..case("snd-sack-renege", sack_renege)
    });
    all.push(Case {
        open: Open { sack: true, ..OPEN },
        send: Send {
            total: 256 * 1024,
            ..SEND
        },
        ..case("snd-sack-recovery", sack_recovery)
    });
    all.push(Case {
        open: Open {
            sack: true,
            ts: true,
            mss: Some(536),
            ..OPEN
        },
        send: Send {
            total: 256 * 1024,
            ..SEND
        },
        ..case("snd-sack-recovery-536-ts", sack_recovery)
    });
    all.push(Case {
        send: Send {
            total: 128 * 1024,
            ..SEND
        },
        ..case("snd-trimmed-segments", |r| {
            bulk(
                r,
                &Policy {
                    trim_every: 4,
                    ..RECEIVE
                },
                60_000,
            )
        })
    });
    all.push(Case {
        open: Open { sack: true, ..OPEN },
        send: Send {
            total: 128 * 1024,
            ..SEND
        },
        ..case("snd-trimmed-segments-sack", |r| {
            bulk(
                r,
                &Policy {
                    trim_every: 4,
                    ..RECEIVE
                },
                60_000,
            )
        })
    });
    all.push(Case {
        send: Send {
            total: 256 * 1024,
            ..SEND
        },
        ..case("snd-rto-then-zero-window", rto_then_zero_window)
    });
    all.push(Case {
        open: Open {
            sack: true,
            ts: true,
            ..OPEN
        },
        send: Send {
            total: 256 * 1024,
            ..SEND
        },
        ..case("snd-rto-then-zero-window-sack-ts", rto_then_zero_window)
    });
    all.push(Case {
        open: Open { window: 0, ..OPEN },
        ..case("snd-syn-window-zero", syn_window_zero)
    });
    all.push(Case {
        open: Open {
            mss: Some(9000),
            ..OPEN
        },
        ..case("snd-mss-9000", plain)
    });
    all.push(Case {
        open: Open {
            mss: Some(20),
            ts: true,
            ..OPEN
        },
        send: Send {
            total: 2048,
            ..SEND
        },
        ..case("snd-mss-20-ts", plain)
    });
    all.push(Case {
        send: Send {
            total: 128 * 1024,
            chunk: 64 * 1024,
            every_us: 3_000_000,
            tx_bytes: 128 * 1024,
            ..SEND
        },
        linux: OnLinux::Never,
        ..case("snd-idle-restart", idle_restart)
    });
    for (name, open) in [
        ("snd-chaos", OPEN),
        (
            "snd-chaos-sack-ts-wscale",
            Open {
                sack: true,
                ts: true,
                wscale: Some(5),
                window: 256 * 1024,
                ..OPEN
            },
        ),
    ] {
        all.push(Case {
            open,
            send: Send {
                total: 512 * 1024,
                tx_bytes: 128 * 1024,
                ..SEND
            },
            seeds: true,
            ..case(name, chaos)
        });
    }
    // The random receiver with small writes (Nagle on), with a short
    // stream (the FIN often meets a shut window or a loss), and with MSS
    // 536 and SACK across the wrap of the sequence space.
    all.push(Case {
        open: Open { sack: true, ..OPEN },
        send: Send {
            total: 64 * 1024,
            chunk: 300,
            every_us: 1000,
            ..SEND
        },
        linux: OnLinux::Never,
        seeds: true,
        ..case("snd-chaos-small-writes", chaos)
    });
    all.push(Case {
        send: Send {
            total: 6000,
            ..SEND
        },
        seeds: true,
        ..case("snd-chaos-short", chaos)
    });
    all.push(Case {
        open: Open {
            mss: Some(536),
            sack: true,
            wscale: Some(3),
            window: 128 * 1024,
            ..OPEN
        },
        send: Send {
            total: 2 * 1024 * 1024,
            tx_bytes: 128 * 1024,
            ..SEND
        },
        wrap: true,
        seeds: true,
        ..case("snd-chaos-wrap", chaos)
    });
    // RFC 5681 3.1 after a lost SYN or SYN,ACK: one segment until the
    // first ACK of data (the monitor's "initial-window-syn-lost"), with
    // full segments and with 10-octet writes, Nagle off.
    all.push(Case {
        open: Open {
            lost: Handshake::Syn,
            ..OPEN
        },
        ..case("snd-syn-lost", plain)
    });
    all.push(Case {
        open: Open {
            lost: Handshake::SynAck,
            ..OPEN
        },
        ..case("snd-syn-ack-lost", plain)
    });
    all.push(Case {
        open: Open {
            lost: Handshake::Syn,
            ..OPEN
        },
        send: Send {
            total: 3000,
            chunk: 10,
            every_us: 2000,
            nagle: false,
            ..SEND
        },
        linux: OnLinux::Never,
        ..case("snd-syn-lost-nagle-off-small-writes", |r| {
            bulk(
                r,
                &Policy {
                    delay_us: 100_000,
                    ..RECEIVE
                },
                30_000,
            )
        })
    });
    all.push(Case {
        open: Open { ecn: true, ..OPEN },
        send: Send {
            total: 256 * 1024,
            ..SEND
        },
        ..case("snd-newreno-partial-ece", newreno_partial_ece)
    });
    // NewReno with four and five holes in one window, and with three and
    // every ACK sent twice: each partial ACK repairs the next hole (RFC
    // 6582 3.2 step 5), and new data stays within cwnd.
    let holes: [(&'static str, Script); 3] = [
        ("snd-newreno-partial-4-holes", |r| {
            newreno_holes(
                r,
                &Policy {
                    lose: &[10, 13, 16, 19],
                    ..RECEIVE
                },
            )
        }),
        ("snd-newreno-partial-5-holes", |r| {
            newreno_holes(
                r,
                &Policy {
                    lose: &[10, 13, 16, 19, 22],
                    ..RECEIVE
                },
            )
        }),
        ("snd-newreno-partial-acks-twice", |r| {
            newreno_holes(
                r,
                &Policy {
                    lose: &[10, 13, 16],
                    copies: 2,
                    ..RECEIVE
                },
            )
        }),
    ];
    for (name, script) in holes {
        all.push(Case {
            send: Send {
                total: 256 * 1024,
                ..SEND
            },
            ..case(name, script)
        });
    }
    all.push(Case {
        open: Open { ecn: true, ..OPEN },
        ..case("snd-ecn-ce-without-ack", ce_without_ack)
    });
    all.push(Case {
        send: Send {
            total: 256 * 1024,
            ..SEND
        },
        ..case("snd-rto-zero-window-reopen", rto_zero_window_reopen)
    });
    for (name, open, send, policy) in random_cases() {
        all.push(Case {
            open,
            send,
            seeds: true,
            ..case(name, policy)
        });
    }
    all.extend(recovery::cases(case));
    all.extend(idle::cases(case));
    all.sort_by_key(|c| c.name);
    all
}

/// A host seed that puts `kind`'s ISS in the last `below` octets before
/// 2^32 but at least `room` from it, for the case at ports (`port`,
/// `harness`), searching `tries` seeds from `from`.
fn wrap_seed(
    kind: Kind,
    (port, harness): (u16, u16),
    case: &Case,
    from: u64,
    tries: u64,
    turns: &Turns,
) -> Option<u64> {
    let near = case.send.total;
    (from..from + tries).find(|seed| {
        let segments = {
            let mut w = SimWire::new(kind, *seed, (port, harness), case, turns);
            w.run(100, harness)
        };
        segments.iter().find(|t| t.has(flag::SYN)).is_some_and(|t| {
            let to_wrap = u64::from(t.seq.wrapping_neg());
            to_wrap > near / 4 && to_wrap < near / 2
        })
    })
}

fn judge(case: &Case, r: &mut Remote<'_>, result: Result<(), String>) -> Vec<String> {
    let mut problems = Vec::new();
    if let Err(e) = result {
        problems.push(e);
    }
    if r.got != case.send.total {
        problems.push(format!(
            "the harness has {} of {} octets in order",
            r.got, case.send.total
        ));
    }
    if let Some(b) = r.bad {
        problems.push(format!("a wrong octet at offset {b}"));
    }
    // MMS_S is what the host's link carries less the IP header, and a
    // segment's header and text fit it whatever MSS the peer offered (RFC 9293
    // 3.7.1: "Eff.snd.MSS = min(SendMSS+20, MMS_S) - TCPhdrsize -
    // IPoptionsize").
    let largest = case.mtu - 20;
    if let Some((_, t)) = r
        .log
        .iter()
        .find(|(_, t)| 20 + t.options_len + t.payload.len() > largest)
    {
        problems.push(format!(
            "a segment of {} header and {} text octets: over MMS_S {largest} (RFC 9293 3.7.1)",
            20 + t.options_len,
            t.payload.len()
        ));
    }
    // A moment for the stack to take the last segment and the application
    // to see the end.
    r.wait_raw(10_000);
    for _ in 0..100 {
        if r.app_end().is_some() {
            break;
        }
        r.wait_raw(10_000);
    }
    match r.app_end() {
        Some(e) if e == "none" || e == "closed" => {}
        Some(e) => problems.push(format!("the application ended: {e}")),
        None => problems.push("the application did not end".into()),
    }
    problems
}

fn cell(
    (case, seed): (&Case, u64),
    pairing: Pairing,
    (mut problems, notes): (Vec<String>, Vec<(&'static str, String)>),
    events: &[Event],
    state: Option<TcpState>,
    options: &Options,
) -> Cell {
    if let Some(s) = state
        && !matches!(s, TcpState::Closed | TcpState::TimeWait)
    {
        problems.push(format!("ended in {s:?}"));
    }
    let mut monitor = Monitor::default();
    monitor.check(events);
    let mut violations: Vec<Violation> = monitor
        .violations
        .iter()
        .filter(|v| v.sender == Direction::Out)
        .map(|v| crate::suite::applicable(v.clone(), pairing.subject()))
        .collect();
    for (seq, times) in monitor.flat_backoff(IpAddr::from(GUEST_V4)) {
        violations.push(Violation::new("backoff", Direction::Out, times[0], format!(
                "resends of {seq} at {times:?} us: the gaps did not grow (RFC 6298 5.5 for the retransmission timer; RFC 9293 3.8.6.1 SHLD-30 for zero-window probes)"
            )));
    }
    violations.extend(
        notes
            .into_iter()
            .map(|(rule, detail)| Violation::new(rule, Direction::Out, 0, detail)),
    );
    let peer_violations: Vec<Violation> = monitor
        .violations
        .iter()
        .filter(|v| v.sender == Direction::In)
        .cloned()
        .collect();
    let outcome = crate::run::Outcome {
        events: events.to_vec(),
        ..crate::run::Outcome::default()
    };
    let mut c = Cell {
        scenario: case.name.into(),
        pairing,
        problems,
        violations,
        peer_violations,
        peer_failure: Vec::new(),
        peer: None,
        unsettled: Vec::new(),
        is_harness_failure: false,
        elapsed_ms: events.last().map_or(0, |e| e.time_us / 1000),
        trace: Vec::new(),
        states: String::new(),
    };
    if !c.passed() {
        c.trace = crate::suite::trace(&outcome);
        crate::suite::write_pcap(
            &options.out,
            &format!(
                "{}{}-{}",
                case.name,
                if case.seeds {
                    format!("-seed{seed}")
                } else {
                    String::new()
                },
                pairing.heading().replace('>', "-")
            ),
            &outcome,
        );
    }
    c
}

fn wanted(options: &Options) -> Vec<(usize, Case)> {
    all()
        .into_iter()
        .enumerate()
        .filter(|(_, c)| {
            options
                .only
                .as_ref()
                .is_none_or(|o| c.name.contains(o.as_str()))
        })
        .collect()
}

/// What a case found on one stack: its problems, what it could not
/// exercise, the harness's SND.NXT and the stack's port (to reset what is
/// left of the connection).
type Found = (Vec<String>, Vec<(&'static str, String)>, u32, u16);

/// Runs `case` on `w`, whose stack is `kind`, or Linux.
fn run_case(
    w: &mut dyn Wire,
    kind: Option<Kind>,
    case: &Case,
    ports: (u16, u16),
    seed: u64,
) -> Found {
    let mut r = Remote {
        w,
        ours: ports.1,
        theirs: ports.0,
        snd_nxt: OUR_ISN,
        their_isn: 0,
        open: case.open,
        own_initial_window: (kind == Some(Kind::Ours)).then_some(10),
        send: case.send,
        ts_on: false,
        sack_on: false,
        our_shift: None,
        ts_recent: 0,
        pads_before: 2,
        got: 0,
        ooo: BTreeMap::new(),
        fin_at: None,
        highest: 0,
        bad: None,
        log: Vec::new(),
        acks: Vec::new(),
        our_fin: None,
        our_fin_acked: false,
        backlog: Vec::new(),
        rng: seed | 1,
        seed,
        acks_lost_in_row: 0,
        ecn: Ecn::default(),
        notes: Vec::new(),
    };
    let result = r.accept().and_then(|()| (case.script)(&mut r));
    let problems = judge(case, &mut r, result);
    (problems, r.notes, r.snd_nxt, r.theirs)
}

/// The cell of a case's `runs`, one a seed: the first that failed or else
/// the first, with how many failed and what was measured in each.
fn one_cell(case: &Case, mut runs: Vec<(u64, Cell)>) -> Option<Cell> {
    let all = runs.len();
    let failed = runs.iter().filter(|(_, c)| !c.passed()).count();
    let shown = runs.iter().position(|(_, c)| !c.passed()).unwrap_or(0);
    let mut measured = Vec::new();
    if case.seeds {
        for (seed, c) in &mut runs {
            let found = c.violations.extract_if(.., |v| v.rule == "measured");
            measured.extend(found.map(|v| Violation {
                detail: format!("seed {seed}: {}", v.detail),
                ..v
            }));
        }
    }
    let (seed, mut c) = runs.into_iter().nth(shown)?;
    c.violations.extend(measured);
    if failed > 0 && case.seeds {
        c.problems.insert(0, format!("seed {seed}"));
        c.problems
            .insert(0, format!("failed with {failed} of {all} seeds"));
    }
    Some(c)
}

fn run_sim(pairing: Pairing, options: &Options) -> Vec<Cell> {
    let kind = pairing.subject();
    let mut cells = Vec::new();
    for (index, case) in wanted(options) {
        let ports = (27_000 + index as u16, 47_000 + index as u16);
        let rounds = if case.seeds { options.seeds.max(1) } else { 1 };
        let mut runs = Vec::new();
        for round in 0..rounds {
            let draw = options.seed + round;
            let mut seed = draw * 1000 + 500 + index as u64;
            if case.wrap {
                let tries = if kind.isn_from_seed() { 100_000 } else { 0 };
                match wrap_seed(kind, ports, &case, seed, tries, &options.turns) {
                    Some(s) => seed = s,
                    None => continue,
                }
            }
            let name = format!("{} {} seed {seed}", case.name, pairing.heading());
            let turns = options.turns.of(name);
            let mut w = SimWire::new(kind, seed, ports, &case, &turns);
            let (problems, notes, ..) = run_case(&mut w, Some(kind), &case, ports, draw);
            let events = w.take_events();
            let c = cell(
                (&case, draw),
                pairing,
                (problems, notes),
                &events,
                w.state(),
                options,
            );
            runs.push((draw, c));
        }
        cells.extend(one_cell(&case, runs));
    }
    cells
}

fn run_linux(options: &Options, vm: &mut Vm) -> Vec<Cell> {
    let mut cells = Vec::new();
    for (index, case) in wanted(options) {
        if case.linux == OnLinux::Never || case.wrap {
            continue;
        }
        let rounds = if case.linux == OnLinux::EachSeed {
            options.seeds.max(1)
        } else {
            1
        };
        let runs = (0..rounds).map(|round| {
            // A port of its own: the one before may be in TIME-WAIT.
            let port = 28_000 + index as u16 + (round % 100) as u16 * 200;
            let seed = options.seed + round;
            let c = on_linux(&case, (port, 48_000 + index as u16), seed, options, vm);
            (seed, c)
        });
        let runs = runs.collect();
        cells.extend(one_cell(&case, runs));
    }
    cells
}

/// Sets Linux's TCP for `case`.
fn set_linux(case: &Case, vm: &mut Vm) {
    let on = |on| if on { "1" } else { "0" };
    let congestion = match case.congestion {
        Some(Congestion::Reno) => "reno",
        Some(Congestion::Cubic) | None => "cubic",
    };
    for (key, value) in [
        ("net/ipv4/tcp_timestamps", on(case.open.ts)),
        ("net/ipv4/tcp_sack", "1"),
        ("net/ipv4/tcp_window_scaling", "1"),
        ("net/ipv4/tcp_invalid_ratelimit", "0"),
        ("net/ipv4/tcp_ecn", on(case.open.ecn)),
        ("net/ipv4/tcp_congestion_control", congestion),
        ("net/ipv4/tcp_no_metrics_save", "1"),
        // A path's size found in the case before is forgotten.
        ("net/ipv4/route/flush", "1"),
    ] {
        let _ = vm.run(
            &format!("sysctl key={key} value={value}"),
            Duration::from_secs(5),
        );
    }
}

/// Runs `case` on Linux in the guest.
fn on_linux(case: &Case, ports: (u16, u16), seed: u64, options: &Options, vm: &mut Vm) -> Cell {
    set_linux(case, vm);
    vm.flush_frames();
    let Send {
        total,
        chunk,
        every_us,
        nagle,
        tx_bytes,
    } = case.send;
    let mode = if every_us > 0 {
        format!("trickle write={chunk} every_us={every_us}")
    } else {
        "source".into()
    };
    let command = format!(
        "tcp connect addr=10.0.0.1 port={} sport={} bytes={total} seed={SEED} timeout_ms=90000 sndbuf={tx_bytes} mode={mode}{}",
        ports.1,
        ports.0,
        if nagle { "" } else { " nodelay" }
    );
    let id = vm.command(&command);
    let mut w = LinuxWire {
        vm,
        start: Instant::now(),
        events: Vec::new(),
        id,
        end: None,
        port: ports.1,
        early: Vec::new(),
    };
    let (problems, notes, snd_nxt, theirs) = run_case(&mut w, None, case, ports, seed);
    let events = w.take_events();
    // What is left of the connection goes, so it does not send into
    // the next case.
    let reset = Segment {
        sport: ports.1,
        dport: theirs,
        seq: snd_nxt,
        ack: 0,
        flags: flag::RST,
        window: 0,
        options: Vec::new(),
        payload: Vec::new(),
        bad_checksum: false,
    };
    w.vm.send_frame(&wire::build_tcp4(
        (SUBJECT_MAC, GUEST_MAC),
        HARNESS_IP,
        GUEST_V4,
        &reset,
    ));
    cell(
        (case, seed),
        Pairing::Linux,
        (problems, notes),
        &events,
        None,
        options,
    )
}

/// Runs every case on each in-process stack under test and, when
/// `options.linux` is set, on Linux in a guest (column `linux`).
#[must_use]
pub fn run_all(options: &Options) -> Vec<Cell> {
    let mut cells = Vec::new();
    if options.sim {
        let pairings = Pairing::each_subject();
        let all: Vec<Vec<Cell>> = std::thread::scope(|scope| {
            #[allow(clippy::needless_collect, reason = "spawn all, then join")]
            let handles: Vec<_> = pairings
                .iter()
                .map(|p| {
                    let p = *p;
                    scope.spawn(move || run_sim(p, options))
                })
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
                })
                .collect()
        });
        cells.extend(all.into_iter().flatten());
    }
    if let Some(config) = &options.linux {
        let mut config = config.clone();
        config.dir = config.dir.join("sp");
        match Vm::boot(&config) {
            Ok(mut vm) => cells.extend(run_linux(options, &mut vm)),
            Err(e) => cells.push(crate::suite::boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    cells
}

#[cfg(test)]
mod tests {
    use super::within_restart_window;

    /// After a pause as at the start: ten segments for a stack whose initial
    /// window is ten, three by RFC 5681 3.1, and not one more.
    #[test]
    fn the_restart_window_is_the_initial_window() {
        let is_within = |n, own| within_restart_window(&vec![1448; n], (1448, 1460), own).is_ok();
        assert!(is_within(10, Some(10)) && !is_within(11, Some(10)));
        assert!(is_within(3, None) && !is_within(4, None));
    }
}
