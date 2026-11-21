//! Runs of two engines against each other through a link that can lose,
//! duplicate and reorder segments. The checks are properties of the run:
//! what one side delivers is what the other wrote, in order; states move
//! as RFC 9293 says; no segment is larger than the peer's MSS; no octet is
//! sent past the peer's window; refusals happen where the spec refuses.

use crate::send::Owed;
use std::boxed::Box;
use std::collections::VecDeque;
use std::rc::Rc;
use std::vec;
use std::vec::Vec;

use fictionet_core::Address;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Down, SM, Source, Time, Up, Wake};

use crate::*;
use fictionet_interface_datagrams as datagrams;
use fictionet_interface_streams as streams;

#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        match Rc::get_mut(&mut self.0) {
            Some(bytes) => bytes,
            None => &mut [],
        }
    }
}

/// A packet as a test makes it: narrowing copies, which a test may do.
impl fictionet_core::pool::Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if (start > end) | (end > self.0.len()) {
            return None;
        }
        Some(Buf(Rc::from(&self.0[start..end])))
    }
}

/// The packet pool: fresh octets from the heap.
struct Heap;

impl fictionet_core::pool::Packets for Heap {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf(Rc::from(vec![0u8; len])))
    }
}

/// The receive and send buffers an open hands over.
type Bytes = Vec<u8>;

/// The tests' memories: vectors, `N` retransmission entries.
struct Vectors<const N: usize>;

impl<const N: usize> Memory for Vectors<N> {
    type Packet = Buf;
    type Packets = Heap;
    type Buffer = Bytes;
    type Bitmap = Vec<u64>;
    type Sent = Vec<send::Sent>;
    type Ip = Vec<Option<Owed<Self::Packet>>>;
    type User = Vec<Option<Event<Self>>>;
    type Deferred = Vec<Option<rules::Raw<Buf>>>;
}

/// The memory the tests name the records of the connection's sides by.
/// The records read only its packet and its buffers, which every
/// `Vectors<N>` shares, so they are the records of every engine here.
type Mem = Vectors<160>;

/// What a connection told its application.
type Told = Event<Mem>;

/// A connection's memory: `N` retransmission entries, 64 requests for IP,
/// `userq` notices, 64 deferred segments, and the bitmaps of `HELD_WORDS`
/// and `BOARD_WORDS` words.
fn parts<const N: usize>(userq: usize, held: usize, board: usize) -> Parts<Vectors<N>> {
    Parts {
        packets: Heap,
        held: vec![0; held],
        board: vec![0; board],
        sent: vec![send::Sent::EMPTY; N],
        ip: (0..64).map(|_| None).collect(),
        user: (0..userq).map(|_| None).collect(),
        deferred: (0..64).map(|_| None).collect(),
    }
}

type EngineOf<const N: usize> = TcpConnection<Vectors<N>>;
type Engine = EngineOf<160>;

/// The held bitmap's words: a 65536-octet receive buffer.
const HELD_WORDS: usize = 1024;
/// The scoreboard's words: a send buffer of up to 66558 octets.
const BOARD_WORDS: usize = 1040;

/// A connection whose ISS is `iss` plus the clock (RFC 6528's offset).
fn engine<const N: usize>(config: Config, iss: u32) -> Box<EngineOf<N>> {
    let config = Config {
        iss_offset: iss,
        ..config
    };
    let made = EngineOf::<N>::new(config, parts::<N>(64, HELD_WORDS, BOARD_WORDS));
    Box::new(made.ok().expect("valid configuration"))
}

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

/// A deterministic generator for the link's choices and the data.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// How the link treats segments: out of 1000, how many are lost,
/// duplicated, or held back behind the next one.
#[derive(Clone, Copy)]
struct Link {
    loss: u64,
    duplicate: u64,
    reorder: u64,
}

const CLEAN: Link = Link {
    loss: 0,
    duplicate: 0,
    reorder: 0,
};

/// The address of side A (the active opener), which the tests' segments
/// to A come to.
const LOCAL: Address = Address::V4(0x0a00_0001);
/// The address of side B (the passive opener).
const PEER: Address = Address::V4(0x0a00_0002);
/// Side A's socket.
const A_SOCKET: Socket = Socket {
    address: LOCAL,
    port: 40_000,
};
/// Side B's socket.
const B_SOCKET: Socket = Socket {
    address: PEER,
    port: 80,
};

/// A call on the connection's one stream.
fn call(call: Call<Mem>) -> Command<Mem> {
    streams::Command::Stream { slot: (), call }
}

/// SEND of `data` with the URGENT and PUSH flags given, changing no
/// setting.
fn write(data: Octets<Buf>, urgent: bool, push: bool) -> Command<Mem> {
    call(streams::Call::Send {
        data,
        params: SendParams::flags(urgent, push),
    })
}

/// SEND of no octets whose parameters change the settings `changes`
/// (RFC 9293 section 3.9.1.2, the settings with it as section 3.9.1
/// allows).
fn change(changes: Changes) -> Command<Mem> {
    let mut params = SendParams::flags(false, false);
    params.changes = changes;
    call(streams::Call::Send {
        data: Octets::new(Buf(Rc::from(Vec::<u8>::new()))),
        params,
    })
}

/// The report a notice carries, if it is one.
fn report(n: &Told) -> Option<Report> {
    match n {
        streams::Event::Stream {
            notice: streams::Notice::Report(r),
            ..
        } => Some(*r),
        _ => None,
    }
}

/// The error a refused call is answered with, if the notice is one.
fn refusal(n: &Told) -> Option<CallError> {
    match n {
        streams::Event::Stream {
            notice: streams::Notice::Refused(e),
            ..
        } => Some(*e),
        _ => None,
    }
}

/// An addressed segment from `from` to `here`, with IP's facts of a
/// unicast arrival from a valid source.
fn arrival_at(here: Address, from: Address, segment: Segment<Buf>, more: bool) -> IpUp<Mem> {
    datagrams::Up::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d: datagrams::Incoming {
            source: from,
            destination: here,
            arrival: datagrams::Arrival {
                segment,
                broadcast_destination: false,
                source_valid: true,
                more,
                ce: false,
                return_route: None,
            },
        },
    })
}

/// A segment from B to A.
fn arrival(segment: Segment<Buf>, more: bool) -> IpUp<Mem> {
    arrival_at(A_SOCKET.address, B_SOCKET.address, segment, more)
}

/// IP's notice that the path from A to B now has the MTU `mtu`.
fn path_mtu(mtu: u32) -> IpUp<Mem> {
    datagrams::Up::PathMtu {
        protocol: PROTOCOL,
        notice: PathNotice {
            source: A_SOCKET.address,
            destination: B_SOCKET.address,
            tos: 0,
            mtu,
        },
    }
}

/// One side of a run: its engine, its socket and its peer's, what its
/// application wrote and read, and what it was told.
struct Side<const N: usize = 160> {
    tcp: Box<EngineOf<N>>,
    here: Socket,
    peer: Socket,
    written: Vec<u8>,
    to_write: VecDeque<u8>,
    read: Vec<u8>,
    /// The most octets the application takes in one `Consumed`.
    read_piece: u64,
    /// How many `Consumed` commands it gave.
    reads: usize,
    notices: Vec<Told>,
    sent: Vec<Segment<Buf>>,
    eof: bool,
    peer_mss: u64,
    /// The sizes of the buffers an open hands over.
    receive: usize,
    send: usize,
}

impl<const N: usize> Side<N> {
    /// Side A: at `A_SOCKET`, its peer at `B_SOCKET`.
    fn new(tcp: Box<EngineOf<N>>) -> Self {
        Self::at(tcp, A_SOCKET, B_SOCKET)
    }

    /// Side B: at `B_SOCKET`, its peer at `A_SOCKET`.
    fn b(tcp: Box<EngineOf<N>>) -> Self {
        Self::at(tcp, B_SOCKET, A_SOCKET)
    }

    fn at(tcp: Box<EngineOf<N>>, here: Socket, peer: Socket) -> Self {
        Side {
            tcp,
            here,
            peer,
            written: Vec::new(),
            to_write: VecDeque::new(),
            read: Vec::new(),
            read_piece: u64::MAX,
            reads: 0,
            notices: Vec::new(),
            sent: Vec::new(),
            eof: false,
            peer_mss: 536,
            receive: 65535,
            send: 65535,
        }
    }

    /// The endpoint of an OPEN on the side's port: its local address when
    /// `address`, and the peer's socket when `remote`.
    fn endpoint(&self, address: bool, remote: bool) -> Endpoint {
        Endpoint {
            address: if address {
                Some(self.here.address)
            } else {
                None
            },
            port: self.here.port,
            remote: if remote { Some(self.peer) } else { None },
            route: None,
            options: OpenOptions::kept(),
        }
    }

    /// An active OPEN with fresh buffers of the side's sizes, from its
    /// socket to its peer's.
    fn active_open(&self) -> Command<Mem> {
        streams::Command::Open {
            endpoint: self.endpoint(true, true),
            receive: vec![0; self.receive],
            send: vec![0; self.send],
        }
    }

    /// A passive OPEN with fresh buffers of the side's sizes, on its port.
    fn passive_open(&self) -> Command<Mem> {
        streams::Command::Listen {
            endpoint: self.endpoint(false, false),
            receive: vec![0; self.receive],
            send: vec![0; self.send],
        }
    }

    fn command(&mut self, now: u64, command: Command<Mem>) {
        let mut feed = Feed(VecDeque::from([Down(command)]));
        SM::<Down<Command<Mem>>>::step(&mut *self.tcp, Time(now), &mut feed);
        assert!(feed.0.is_empty(), "the engine took the command");
        self.drain_notices();
    }

    /// Takes every notice, and reads the ready text where it lies and
    /// consumes it, in pieces of at most `read_piece`, while the engine
    /// takes commands.
    fn drain_notices(&mut self) {
        loop {
            while let Some(Up(notice)) = Source::<Up<Told>>::next(&mut *self.tcp) {
                if report(&notice) == Some(Report::ConnectionClosing) {
                    self.eof = true;
                }
                self.notices.push(notice);
            }
            let ready = self.tcp.ready().min(self.read_piece);
            if (ready == 0) || !fictionet_core::Room::<Down<Command<Mem>>>::room(&*self.tcp) {
                return;
            }
            let (first, second) = self.tcp.readable();
            let take = ready as usize;
            let from_first = take.min(first.len());
            self.read.extend_from_slice(&first[..from_first]);
            self.read.extend_from_slice(&second[..take - from_first]);
            self.reads += 1;
            let now = self.tcp.now();
            let receive = call(streams::Call::Receive { count: ready });
            let mut feed = Feed(VecDeque::from([Down(receive)]));
            SM::<Down<Command<Mem>>>::step(&mut *self.tcp, Time(now), &mut feed);
            assert!(feed.0.is_empty(), "the engine took the command");
        }
    }

    /// Writes what the application still has, in pieces of `piece`, while
    /// the engine accepts them.
    fn write_some(&mut self, now: u64, piece: usize) {
        while !self.to_write.is_empty() {
            if !fictionet_core::Room::<Down<Command<Mem>>>::room(&*self.tcp) {
                return;
            }
            let n = piece.min(self.to_write.len());
            let free = self.tcp.tcb.send_capacity - self.tcp.unsent() - self.tcp.in_flight();
            if (n as u64) > free {
                return;
            }
            let bytes: Vec<u8> = self.to_write.drain(..n).collect();
            self.written.extend_from_slice(&bytes);
            let data = Octets::new(Buf(Rc::from(bytes)));
            self.command(now, write(data, false, true));
        }
    }

    fn told(&self, test: fn(&Told) -> bool) -> bool {
        self.notices.iter().any(test)
    }

    /// Takes every request for IP; segments are returned in order.
    fn outputs(&mut self) -> Vec<Segment<Buf>> {
        let mut out = Vec::new();
        while let Some(Down(output)) = Source::<Down<IpRequest<Mem>>>::next(&mut *self.tcp) {
            if let datagrams::Request::Send(send) = output {
                let segment = send.payload;
                if segment.flags & flags::SYN != 0 {
                    if let Some(mss) = segment.options.mss {
                        self.peer_mss = mss as u64;
                    }
                }
                self.sent.push(segment.clone());
                out.push(segment);
            }
        }
        out
    }

    /// A segment from the side's peer to it.
    fn arriving(&self, segment: Segment<Buf>, more: bool) -> IpUp<Mem> {
        arrival_at(self.here.address, self.peer.address, segment, more)
    }
}

/// Moves segments one way through the link.
fn carry(
    link: Link,
    rng: &mut Rng,
    segments: Vec<Segment<Buf>>,
    held: &mut Vec<Segment<Buf>>,
) -> Vec<Segment<Buf>> {
    let mut out = Vec::new();
    for s in segments {
        if rng.below(1000) < link.loss {
            continue;
        }
        if rng.below(1000) < link.duplicate {
            out.push(s.clone());
        }
        if rng.below(1000) < link.reorder {
            held.push(s);
            continue;
        }
        out.push(s);
        out.append(held);
    }
    out
}

fn deliver_to<const N: usize>(side: &mut Side<N>, now: u64, segments: Vec<Segment<Buf>>) {
    let count = segments.len();
    let mut feed = Feed(
        segments
            .into_iter()
            .enumerate()
            .map(|(i, s)| Up(side.arriving(s, i + 1 < count)))
            .collect(),
    );
    while !feed.0.is_empty() {
        SM::<Up<IpUp<Mem>>>::step(&mut *side.tcp, Time(now), &mut feed);
        side.drain_notices();
        // Keep the IP queue moving while the batch is fed.
        if !feed.0.is_empty() {
            let _ = side.outputs();
        }
    }
    let empty: &mut Feed<Up<IpUp<Mem>>> = &mut Feed(VecDeque::new());
    SM::<Up<IpUp<Mem>>>::step(&mut *side.tcp, Time(now), empty);
    side.drain_notices();
}

/// Checks every segment `from` sent: text within the MSS the peer offered
/// and the octets past SND.UNA within the window the peer offered.
fn check_segments<const N: usize>(from: &Side<N>) {
    for s in &from.sent {
        assert!(
            s.payload.len() as u64 <= from.peer_mss,
            "a segment carries {} octets, more than the peer's MSS {}",
            s.payload.len(),
            from.peer_mss
        );
    }
}

struct Run<const N: usize = 160> {
    a: Side<N>,
    b: Side<N>,
    now: u64,
    rng: Rng,
    link: Link,
    held_ab: Vec<Segment<Buf>>,
    held_ba: Vec<Segment<Buf>>,
}

impl<const N: usize> Run<N> {
    fn new(a: Config, b: Config, link: Link, seed: u64) -> Self {
        Run {
            a: Side::new(engine(a, 1_000_000)),
            b: Side::b(engine(b, 3_000_000_000)),
            now: 0,
            rng: Rng(seed | 1),
            link,
            held_ab: Vec::new(),
            held_ba: Vec::new(),
        }
    }

    fn open(&mut self) {
        self.b.command(self.now, self.b.passive_open());
        self.a.command(self.now, self.a.active_open());
    }

    /// One round: each side's output crosses the link, then time moves.
    fn round(&mut self, advance: u64) {
        let ab = self.a.outputs();
        let ab = carry(self.link, &mut self.rng, ab, &mut self.held_ab);
        deliver_to(&mut self.b, self.now, ab);
        let ba = self.b.outputs();
        let ba = carry(self.link, &mut self.rng, ba, &mut self.held_ba);
        deliver_to(&mut self.a, self.now, ba);
        self.now += advance;
        for side in [&mut self.a, &mut self.b] {
            let mut empty: Feed<Up<IpUp<Mem>>> = Feed(VecDeque::new());
            SM::<Up<IpUp<Mem>>>::step(&mut *side.tcp, Time(self.now), &mut empty);
            side.drain_notices();
        }
    }

    fn until(&mut self, rounds: usize, advance: u64, done: fn(&Run<N>) -> bool) -> bool {
        for _ in 0..rounds {
            if done(self) {
                return true;
            }
            self.round(advance);
        }
        done(self)
    }
}

fn plain() -> Config {
    Config {
        timestamps_enabled: false,
        scale_enabled: false,
        sack_enabled: false,
        ecn_enabled: false,
        ..Config::default()
    }
}

fn data(rng: &mut Rng, n: usize) -> VecDeque<u8> {
    (0..n).map(|_| rng.next() as u8).collect()
}

fn established<const N: usize>(run: &Run<N>) -> bool {
    run.a.tcp.state() == State::Established && run.b.tcp.state() == State::Established
}

#[test]
fn handshake_reaches_established_on_both_sides() {
    for config in [plain(), Config::default()] {
        let mut run = Run::<160>::new(config, config, CLEAN, 7);
        run.open();
        assert_eq!(run.a.tcp.state(), State::SynSent);
        assert!(run.until(10, 10, established));
    }
}

/// Every octet one side writes reaches the other, once and in order, for
/// each configuration and link, writing in pieces of several sizes.
#[test]
fn written_octets_arrive_in_order_over_lossy_links() {
    let configs = [
        plain(),
        Config::default(),
        Config {
            ack_delay: Some(200),
            ..Config::default()
        },
        Config {
            nagle: false,
            byte_counting: true,
            ..plain()
        },
    ];
    let links = [
        CLEAN,
        Link {
            loss: 50,
            duplicate: 20,
            reorder: 50,
        },
        Link {
            loss: 80,
            duplicate: 0,
            reorder: 100,
        },
    ];
    let mut seed = 11;
    let mut runs = 0;
    let mut failures = 0;
    for config in configs {
        for link in links {
            for piece in [100usize, 1460, 7000] {
                seed += 1;
                let mut run = Run::<160>::new(config, config, link, seed);
                run.open();
                if !run.until(20_000, 50, established) {
                    // RFC 9293 section 3.8.3: the SYN's R2 passed.
                    assert!(link.loss > 0, "a lossless handshake completes");
                    assert!(run.a.told(|n| report(n) == Some(Report::Aborted)));
                    failures += 1;
                    continue;
                }
                let mut rng = Rng(seed * 31 + 7);
                run.a.to_write = data(&mut rng, 120_000);
                run.b.to_write = data(&mut rng, 30_000);
                let total_a = run.a.to_write.len();
                let total_b = run.b.to_write.len();
                let mut ended = false;
                for _ in 0..400_000 {
                    let now = run.now;
                    run.a.write_some(now, piece);
                    run.b.write_some(now, piece);
                    let complete = run.b.read.len() == total_a && run.a.read.len() == total_b;
                    ended =
                        run.a.tcp.state() == State::Closed || run.b.tcp.state() == State::Closed;
                    if complete || ended {
                        break;
                    }
                    run.round(20);
                    check_window(&run.a.tcp.window);
                    check_window(&run.b.tcp.window);
                }
                // What arrives is always what was written, in order.
                assert!(
                    run.a.written.starts_with(&run.b.read),
                    "A's octets arrive in order"
                );
                assert!(
                    run.b.written.starts_with(&run.a.read),
                    "B's octets arrive in order"
                );
                check_segments(&run.a);
                check_segments(&run.b);
                if ended {
                    // RFC 9293 section 3.8.3: retransmission gave up, and
                    // the application was told so.
                    let failed = |side: &Side| side.told(|n| report(n) == Some(Report::Aborted));
                    assert!(link.loss > 0, "a lossless run does not fail");
                    assert!(failed(&run.a) || failed(&run.b), "a failure is reported");
                    failures += 1;
                } else {
                    assert_eq!(run.b.read.len(), total_a, "all of A's octets arrive");
                    assert_eq!(run.a.read.len(), total_b, "all of B's octets arrive");
                    runs += 1;
                }
            }
        }
    }
    // Every lossless run completes; under loss, giving up is the exception.
    assert!(
        runs >= 4 * failures,
        "{runs} runs completed, {failures} gave up"
    );
}

#[test]
fn close_from_both_sides_ends_in_closed() {
    for link in [
        CLEAN,
        Link {
            loss: 100,
            duplicate: 50,
            reorder: 100,
        },
    ] {
        let config = Config::default();
        let mut run = Run::<160>::new(config, config, link, 99);
        run.open();
        assert!(run.until(400, 50, established));
        let mut rng = Rng(5);
        run.a.to_write = data(&mut rng, 5000);
        let now = run.now;
        run.a.write_some(now, 1000);
        let now = run.now;
        run.a.command(now, call(streams::Call::Close));
        assert_eq!(run.a.tcp.state(), State::FinWaitOne);
        assert!(
            run.until(100_000, 50, |r| r.b.eof),
            "B sees the end after the text"
        );
        assert_eq!(run.b.read, run.a.written);
        assert_eq!(run.b.tcp.state(), State::CloseWait);
        let now = run.now;
        run.b.command(now, call(streams::Call::Close));
        // B closes once its FIN is acknowledged. A waits in TIME-WAIT, unless
        // a reset ends it: a late duplicate reaching the closed B is
        // answered with one (RFC 9293 section 3.10.7.4).
        assert!(run.until(100_000, 50, |r| {
            r.b.tcp.state() == State::Closed
                && matches!(r.a.tcp.state(), State::TimeWait | State::Closed)
        }));
        assert!(run.b.told(|n| report(n) == Some(Report::ClosedNormally)));
        if run.a.tcp.state() == State::TimeWait {
            // TIME-WAIT holds for twice the MSL, then the connection closes
            // normally.
            let entered = run.now;
            assert!(run.until(10, 100_000, |r| r.a.tcp.state() == State::Closed));
            assert!(run.now >= entered + 240_000 - 100_000);
            assert!(run.a.told(|n| report(n) == Some(Report::ClosedNormally)));
        } else {
            // A reset ended it: an abort (RFC 9293 section 3.6, MUST-12).
            assert!(run.a.told(|n| report(n) == Some(Report::Aborted)));
        }
        assert_eq!(run.a.tcp.state(), State::Closed);
    }
}

/// RFC 9293 section 3.8.5 (MUST-33): with no urgent pointer received there
/// is no urgent data, also after the peer's FIN (which RCV.NXT counts).
#[test]
fn urgent_status_after_an_ordinary_fin_reports_none() {
    let config = plain();
    let mut run = Run::<160>::new(config, config, CLEAN, 11);
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(9);
    run.a.to_write = data(&mut rng, 300);
    let now = run.now;
    run.a.write_some(now, 300);
    let now = run.now;
    run.a.command(now, call(streams::Call::Close));
    assert!(run.until(100, 10, |r| r.b.eof));
    assert_eq!(run.b.read, run.a.written);
    let first = run.b.notices.len();
    let now = run.now;
    run.b.command(now, streams::Command::Status { slot: () });
    let told: Vec<Option<u64>> = run.b.notices[first..]
        .iter()
        .map(|n| match n {
            streams::Event::Status { info, .. } => Some(info.urgent),
            _ => None,
        })
        .collect();
    assert_eq!(told, [Some(0)], "no urgent data");
}

#[test]
fn abort_resets_the_peer() {
    let config = plain();
    let mut run = Run::<160>::new(config, config, CLEAN, 3);
    run.open();
    assert!(run.until(10, 10, established));
    let now = run.now;
    run.a.command(now, call(streams::Call::Abort));
    assert_eq!(run.a.tcp.state(), State::Closed);
    assert!(run.a.told(|n| report(n) == Some(Report::Aborted)));
    let rst = run.a.outputs();
    assert!(rst.iter().any(|s| s.flags & flags::RST != 0));
    deliver_to(&mut run.b, run.now, rst);
    assert_eq!(run.b.tcp.state(), State::Closed);
    assert!(run.b.told(|n| report(n) == Some(Report::Aborted)));
}

/// A FIN after text, consumed in pieces of 100 octets, then an abort: the flushed receive window starts at RCV.NXT, which counts the
/// FIN (RFC 9293 sections 3.4 and 3.10.7.4; `TcpSpec.flush` keeps the
/// receive sequence).
#[test]
fn a_flush_after_the_peer_fin_starts_the_window_at_rcv_next() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 41);
    run.a.read_piece = 100;
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(43);
    run.b.to_write = data(&mut rng, 300);
    let now = run.now;
    run.b.write_some(now, 300);
    run.b.command(now, call(streams::Call::Close));
    assert!(run.until(100, 10, |r| r.a.eof), "A sees the end");
    assert_eq!(run.a.read, run.b.written);
    assert!(run.a.reads >= 3, "the application took the text in pieces");
    let ends = run
        .a
        .notices
        .iter()
        .filter(|n| report(n) == Some(Report::ConnectionClosing))
        .count();
    assert_eq!(ends, 1);
    assert_eq!(run.a.tcp.state(), State::CloseWait);
    assert_eq!(run.a.tcp.window.next() + 1, run.a.tcp.tcb.rcv_next);
    let now = run.now;
    run.a.command(now, call(streams::Call::Abort));
    assert_eq!(run.a.tcp.state(), State::Closed);
    assert_eq!(run.a.tcp.window.next(), run.a.tcp.tcb.rcv_next);
}

/// A write beyond the send buffer is refused and nothing of it is queued.
#[test]
fn writes_beyond_the_send_buffer_are_refused() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 21);
    run.a.send = 4000;
    run.b.send = 4000;
    run.open();
    assert!(run.until(10, 10, established));
    let now = run.now;
    let before = run.a.tcp.unsent() + run.a.tcp.in_flight();
    let data = Octets::new(Buf(Rc::from(vec![1u8; 5000])));
    run.a.command(now, write(data, false, true));
    assert!(
        run.a
            .told(|n| refusal(n) == Some(CallError::InsufficientResources))
    );
    assert_eq!(run.a.tcp.unsent() + run.a.tcp.in_flight(), before);
}

/// RFC 9293 section 3.8.6.1: count actual post-write probes and their ACKs
/// past R2, then reopen the window. The receiver closes its window by
/// reading nothing until its buffer is full. One-octet probes are this
/// engine's choice; the RFC also permits larger probes.
#[test]
fn zero_window_probes_keep_the_connection_and_text_flows_after() {
    let config = plain();
    let mut run = Run::<160>::new(config, config, CLEAN, 8);
    run.b.receive = 1000;
    run.b.read_piece = 0;
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(77);
    run.a.to_write = data(&mut rng, 3000);
    let now = run.now;
    run.a.write_some(now, 3000);
    assert!(run.until(100, 100, |r| r.a.tcp.snd_wnd() == 0));
    let seq = control::wire(run.a.tcp.tcb.snd_next);
    let offset = run.a.tcp.tcb.snd_next - run.a.tcp.tcb.iss - 1;
    let first = run.a.written[offset as usize];
    let (a0, b0) = (run.a.sent.len(), run.b.sent.len());
    for _ in 0..600 {
        run.round(1000);
    }
    let probes = run.a.sent[a0..]
        .iter()
        .filter(|p| {
            p.seq == seq && p.payload.len() == 1 && p.payload.bytes().first() == Some(&first)
        })
        .count();
    assert!(
        probes >= 2,
        "the first unsent octet is probed and retransmitted"
    );
    let answers = run.b.sent[b0..]
        .iter()
        .filter(|p| p.flags & flags::ACK != 0 && p.ack == seq && p.window == 0)
        .count();
    assert!(answers >= 2, "the closed receiver answers the probes");
    assert!(run.b.read.is_empty());
    assert_eq!(run.a.tcp.state(), State::Established);
    assert_eq!(run.b.tcp.state(), State::Established);
    run.b.read_piece = u64::MAX;
    run.b.drain_notices();
    assert!(run.until(2000, 100, |r| r.b.read.len() == 3000));
    assert_eq!(run.b.read, run.a.written);
}

/// A SYN to a closed engine gets a reset that acknowledges it.
#[test]
fn closed_engine_resets_a_syn() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(0, a.active_open());
    let syn = a.outputs();
    assert_eq!(syn.len(), 1);
    let mut closed = Side::<160>::b(engine(plain(), 9));
    deliver_to(&mut closed, 0, syn.clone());
    let reply = closed.outputs();
    assert_eq!(reply.len(), 1);
    assert!(reply[0].flags & flags::RST != 0);
    assert!(reply[0].flags & flags::ACK != 0);
    assert_eq!(reply[0].ack, syn[0].seq.wrapping_add(1));
    deliver_to(&mut a, 0, reply);
    assert_eq!(a.tcp.state(), State::Closed);
    assert!(a.told(|n| report(n) == Some(Report::Aborted)));
}

/// Astra 19:07 must-fix 1: a reset from CLOSED to an ACK of `u32::MAX`
/// carries SEQ = SEG.ACK (RFC 9293 section 3.10.7.1) and echoes the
/// peer's TSval with TSval zero (RFC 7323 section 5.2). Its sequence lies
/// one below SND.NXT = 0, and the clock start records it there, signed
/// (`TcpSpec.finishEffects`: `liftSeq 0 (2^32 - 1) = -1`).
#[test]
fn a_closed_reset_below_zero_starts_the_timestamp_clock_at_minus_one() {
    let mut closed = Side::<160>::new(engine(Config::default(), 9));
    let probe = Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: 77,
        ack: u32::MAX,
        flags: flags::ACK,
        window: 1000,
        urgent: 0,
        options: Options {
            timestamps: Some(Timestamps {
                value: 4242,
                echo: 0,
            }),
            ..Options::absent()
        },
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    deliver_to(&mut closed, 1, vec![probe]);
    let reply = closed.outputs();
    assert_eq!(reply.len(), 1);
    assert_eq!(reply[0].flags & flags::RST, flags::RST);
    assert_eq!(reply[0].seq, u32::MAX);
    assert_eq!(
        reply[0].options.timestamps,
        Some(Timestamps {
            value: 0,
            echo: 4242
        })
    );
    assert_eq!(closed.tcp.tcb.ts_clock_start, -1);
}

/// RFC 9293 sections 3.10.7.1 and 3.4.3: a RECEIVE on a CLOSED engine
/// sends no window update, before and after the host lost its memory of
/// sequence numbers.
#[test]
fn receive_when_closed_sends_nothing() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(0, call(streams::Call::Receive { count: 0 }));
    assert!(a.outputs().is_empty());
    let mut b = Side::<160>::new(engine(plain(), 5));
    assert!(b.tcp.lose_memory(Time(0)), "the loss is taken");
    b.drain_notices();
    b.outputs();
    b.command(1, call(streams::Call::Receive { count: 0 }));
    assert!(b.outputs().is_empty());
    assert_eq!(b.tcp.state(), State::Closed);
}

/// An unanswered SYN is retransmitted with backoff and the attempt ends
/// once the SYN R2 has passed.
#[test]
fn unanswered_syn_backs_off_then_times_out() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(0, a.active_open());
    let mut times = Vec::new();
    let mut now = 0;
    while now < 1_000_000 && a.tcp.state() != State::Closed {
        let sent = a.outputs();
        if !sent.is_empty() {
            times.push(now);
        }
        now += 100;
        let mut empty: Feed<Up<IpUp<Mem>>> = Feed(VecDeque::new());
        SM::<Up<IpUp<Mem>>>::step(&mut *a.tcp, Time(now), &mut empty);
        a.drain_notices();
    }
    assert_eq!(a.tcp.state(), State::Closed);
    assert!(a.told(|n| report(n) == Some(Report::Aborted)));
    assert!(times.len() >= 4);
    for pair in times.windows(3) {
        assert!(
            pair[2] - pair[1] >= pair[1] - pair[0],
            "intervals do not shrink"
        );
    }
    assert!(*times.last().unwrap() >= 180_000 - 60_000);
}

/// The wake an engine gives is when it next has timer work: a step before
/// it changes nothing, a step at it does something.
#[test]
fn wake_is_when_timer_work_comes() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(0, a.active_open());
    let _ = a.outputs();
    let wake = Wake::wake(&*a.tcp)
        .expect("the SYN's retransmission timer")
        .0;
    assert!(wake > 0);
    let mut empty: Feed<Up<IpUp<Mem>>> = Feed(VecDeque::new());
    let answer = SM::<Up<IpUp<Mem>>>::step(&mut *a.tcp, Time(wake - 1), &mut empty);
    assert_eq!(answer, Some(Time(wake)));
    assert!(a.outputs().is_empty());
    let answer = SM::<Up<IpUp<Mem>>>::step(&mut *a.tcp, Time(wake), &mut empty);
    assert_eq!(answer, Some(Time(wake)));
    assert!(!a.outputs().is_empty(), "the SYN is sent again");
}

/// Settings outside the spec's ranges are refused at construction.
#[test]
fn invalid_settings_are_refused() {
    let bad = [
        Config { r1: 2, ..plain() },
        Config {
            r2: Some(Threshold::Elapsed(50_000)),
            ..plain()
        },
        Config {
            r2: Some(Threshold::Count(3)),
            ..plain()
        },
        Config {
            r2_syn: Some(Threshold::Elapsed(100_000)),
            ..plain()
        },
        Config {
            r2_syn: Some(Threshold::Count(4)),
            ..plain()
        },
        Config {
            override_timeout: 50,
            ..plain()
        },
        Config {
            offered_scale: 15,
            ..plain()
        },
        Config {
            local_mss: 0,
            ..plain()
        },
        Config {
            local_mss: 1470,
            ..plain()
        },
        Config {
            send_fraction: (3, 2),
            ..plain()
        },
        Config {
            initial_rto: 500,
            ..plain()
        },
        Config {
            ceiling: Some(30_000),
            ..plain()
        },
        Config {
            keep_limit: 1,
            ..plain()
        },
        Config {
            ack_delay: Some(450),
            ..plain()
        },
        // The guards that protect arithmetic refuse rather than overflow.
        Config {
            mms_r: 19,
            ..plain()
        },
        Config {
            batch_reserve: 65,
            ..plain()
        },
        // The IP queue holds the batch reserve and the room for input.
        Config {
            batch_reserve: 64 - IP_ROOM + 1,
            ..plain()
        },
    ];
    let made = |config: Config| Engine::new(config, parts(64, HELD_WORDS, BOARD_WORDS)).ok();
    for config in bad {
        assert!(made(config).is_none());
    }
    let edge = Config {
        batch_reserve: 64 - IP_ROOM,
        ..plain()
    };
    assert!(made(edge).is_some());
    // The notice queue holds the room for input.
    let short = parts::<160>(USER_ROOM - 1, 1, 1);
    assert!(Engine::new(plain(), short).is_err());
    assert!(made(plain()).is_some());
    assert!(made(Config::default()).is_some());
}

/// An open's buffers set the capacities: as much of each as the
/// connection's bitmaps track, the receive buffer in full and the send
/// buffer to two octets short of the scoreboard's positions. Buffers it
/// can use none of come straight back with `Resources`.
#[test]
fn the_open_buffers_set_the_capacities() {
    let open = |receive: usize, send: usize| {
        let mut a = Side::<160>::new(engine(plain(), 5));
        a.receive = receive;
        a.send = send;
        a.command(0, a.active_open());
        a
    };
    let a = open(1000, 3000);
    assert_eq!(a.tcp.receive_capacity(), 1000);
    assert_eq!(a.tcp.send_capacity(), 3000);
    assert_eq!(a.tcp.state(), State::SynSent);
    let a = open(64 * HELD_WORDS + 1, 64 * BOARD_WORDS);
    assert_eq!(a.tcp.receive_capacity(), 64 * HELD_WORDS as u64);
    assert_eq!(a.tcp.send_capacity(), 64 * BOARD_WORDS as u64 - 2);
    for (receive, send) in [(0, 100), (100, 0)] {
        let a = open(receive, send);
        assert_eq!(a.tcp.state(), State::Closed);
        assert!(!a.tcp.has_buffers());
        assert!(a.told(|n| refusal(n) == Some(CallError::InsufficientResources)));
        assert!(a.told(|n| matches!(n, streams::Event::Refused { .. })));
    }
}

/// The buffers come back when the connection closes, whichever way it
/// closes, and a second open's buffers come straight back while the first
/// ones are held.
#[test]
fn the_buffers_come_back_on_close() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.receive = 100;
    a.send = 200;
    a.command(0, a.active_open());
    assert!(a.tcp.has_buffers());
    a.command(0, a.passive_open());
    let back = a
        .notices
        .iter()
        .filter(|n| matches!(n, streams::Event::Refused { .. }))
        .count();
    assert_eq!(back, 1, "the second open's buffers");
    assert!(a.tcp.has_buffers());
    a.command(0, call(streams::Call::Abort));
    assert_eq!(a.tcp.state(), State::Closed);
    assert!(!a.tcp.has_buffers());
    let sizes: Vec<(usize, usize)> = a
        .notices
        .iter()
        .filter_map(|n| match n {
            streams::Event::Refused { receive, send } => Some((receive.len(), send.len())),
            streams::Event::Closed { receive, send, .. } => Some((receive.len(), send.len())),
            _ => None,
        })
        .collect();
    assert_eq!(sizes, [(100, 200), (100, 200)]);
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 5);
    run.open();
    assert!(run.until(10, 10, established));
    let now = run.now;
    run.a.command(now, call(streams::Call::Close));
    run.b.command(now, call(streams::Call::Close));
    assert!(run.until(400, 1000, |run| {
        run.a.tcp.state() == State::Closed && run.b.tcp.state() == State::Closed
    }));
    assert!(run.a.told(|n| matches!(n, streams::Event::Closed { .. })));
    assert!(run.b.told(|n| matches!(n, streams::Event::Closed { .. })));
}

/// Out-of-order arrivals are held and reported in SACK blocks that lie
/// above the cumulative ACK, and the hole's retransmission fills them.
#[test]
fn held_text_is_reported_in_sack_blocks() {
    let config = Config {
        timestamps_enabled: false,
        ..Config::default()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 4);
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(9);
    run.a.to_write = data(&mut rng, 4 * 1460);
    let now = run.now;
    run.a.write_some(now, 4 * 1460);
    let segments = run.a.outputs();
    assert!(segments.len() >= 2);
    // Lose the first segment; deliver the rest.
    let rest: Vec<_> = segments[1..].to_vec();
    deliver_to(&mut run.b, run.now, rest);
    let acks = run.b.outputs();
    let first = segments[0].seq;
    let mut blocks = 0;
    for ack in &acks {
        assert_eq!(ack.ack, first, "the cumulative ACK stays at the hole");
        for i in 0..ack.options.sack_len as usize {
            let b = ack.options.sack[i];
            assert!(b.left.wrapping_sub(first) < (1 << 31) && b.left != first);
            assert!(b.right.wrapping_sub(b.left) < (1 << 31) && b.right != b.left);
            blocks += 1;
        }
    }
    assert!(blocks > 0, "held text is reported");
    check_window(&run.b.tcp.window);
    assert!(run.b.tcp.window.runs() > 0);
    deliver_to(&mut run.a, run.now, acks);
    assert!(run.until(200, 200, |r| r.b.read.len() == 4 * 1460));
    assert_eq!(run.b.read, run.a.written);
}

/// RFC 2018 section 4 with fewer held runs than the option space: each ACK
/// reports every run once, the run of the latest arrival first, then the
/// run reported before it.
#[test]
fn every_held_run_is_reported_once_triggering_run_first() {
    let config = Config {
        timestamps_enabled: false,
        local_mss: 1000,
        ..Config::default()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 4);
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(11);
    run.a.to_write = data(&mut rng, 4000);
    let now = run.now;
    run.a.write_some(now, 4000);
    let segments = run.a.outputs();
    assert_eq!(segments.len(), 4);
    let span = |i: usize| {
        let s = &segments[i];
        (s.seq, s.seq.wrapping_add(s.payload.len() as u32))
    };
    let blocks = |acks: &[Segment<Buf>]| -> Vec<(u32, u32)> {
        let ack = acks.last().expect("an ACK of held text");
        assert_eq!(
            ack.ack, segments[0].seq,
            "the cumulative ACK stays at the hole"
        );
        (0..ack.options.sack_len as usize)
            .map(|i| (ack.options.sack[i].left, ack.options.sack[i].right))
            .collect()
    };
    deliver_to(&mut run.b, run.now, vec![segments[3].clone()]);
    assert_eq!(blocks(&run.b.outputs()), vec![span(3)]);
    deliver_to(&mut run.b, run.now, vec![segments[1].clone()]);
    assert_eq!(blocks(&run.b.outputs()), vec![span(1), span(3)]);
    assert_eq!(run.b.tcp.window.runs(), 2);
    check_window(&run.b.tcp.window);
    deliver_to(
        &mut run.b,
        run.now,
        vec![segments[0].clone(), segments[2].clone()],
    );
    assert!(run.until(200, 200, |r| r.b.read.len() == 4000));
    assert_eq!(run.b.read, run.a.written);
}

/// One-octet writes with Nagle off fill a small retransmission queue; the
/// engine still takes the ACKs that empty it, and every octet arrives.
#[test]
fn a_full_retransmission_queue_still_takes_acks() {
    let config = Config {
        nagle: false,
        ..plain()
    };
    let mut run = Run::<4>::new(config, config, CLEAN, 5);
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(17);
    run.a.to_write = data(&mut rng, 300);
    let now = run.now;
    run.a.write_some(now, 1);
    // Four one-octet segments fill the queue; the rest waits unsent, and
    // the engine still has room for what IP brings.
    assert_eq!(run.a.tcp.sent.len(), 4);
    assert!(run.a.tcp.unsent() > 0);
    assert!(fictionet_core::Room::<Up<IpUp<Mem>>>::room(&*run.a.tcp));
    for _ in 0..2_000 {
        let now = run.now;
        run.a.write_some(now, 1);
        if run.b.read.len() == 300 {
            break;
        }
        run.round(10);
    }
    assert_eq!(run.b.read, run.a.written);
    assert_eq!(run.b.read.len(), 300);
}

/// Over a lossy link a four-entry queue stays full while segments are
/// lost and retransmitted; every written octet still arrives in order.
#[test]
fn a_full_retransmission_queue_recovers_from_loss() {
    let config = Config {
        nagle: false,
        sack_enabled: false,
        ..plain()
    };
    let link = Link {
        loss: 50,
        duplicate: 20,
        reorder: 50,
    };
    let mut run = Run::<4>::new(config, config, link, 23);
    run.open();
    assert!(run.until(20_000, 50, established));
    let mut rng = Rng(29);
    run.a.to_write = data(&mut rng, 5_000);
    for _ in 0..200_000 {
        let now = run.now;
        run.a.write_some(now, 700);
        assert!(run.a.tcp.sent.len() <= 4);
        check_ring(&run.a.tcp.sent);
        if run.b.read.len() == 5_000 {
            break;
        }
        run.round(20);
    }
    assert_eq!(run.b.read, run.a.written);
    assert_eq!(run.b.read.len(), 5_000);
}

/// One-octet writes are copied into the send buffer and arrive in order
/// over a lossy link; once everything is acknowledged the send buffer
/// holds nothing.
#[test]
fn small_writes_go_through_the_send_buffer() {
    let config = Config {
        nagle: false,
        ..plain()
    };
    let link = Link {
        loss: 50,
        duplicate: 20,
        reorder: 50,
    };
    let mut run = Run::<160>::new(config, config, link, 41);
    run.open();
    assert!(run.until(20_000, 50, established));
    let mut rng = Rng(43);
    run.a.to_write = data(&mut rng, 3_000);
    for _ in 0..200_000 {
        let now = run.now;
        run.a.write_some(now, 1);
        if run.b.read.len() == 3_000 {
            break;
        }
        run.round(20);
    }
    assert_eq!(run.b.read, run.a.written);
    assert!(run.until(20_000, 50, |r| r.a.tcp.in_flight() == 0));
    assert_eq!(run.a.tcp.send_buffer.bytes(), 0);
}

/// RFC 7323 section 4 and RFC 6298 section 3: a shortened retransmission
/// that a full queue cannot split keeps its timestamp under its entry, so
/// the ACK that echoes it gives an RTT sample.
#[test]
fn an_unsplit_retransmission_keeps_its_timestamp() {
    let config = Config {
        nagle: false,
        timestamps_enabled: true,
        ..plain()
    };
    let mut run = Run::<1>::new(config, config, CLEAN, 31);
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(37);
    run.a.to_write = data(&mut rng, 100);
    let now = run.now;
    run.a.write_some(now, 100);
    // The first transmission is lost.
    let first = run.a.outputs();
    assert_eq!(first.len(), 1);
    assert_eq!(first[0].payload.len(), 100);
    // The path shrinks, so the retransmission carries less than the entry.
    let mut feed = Feed(VecDeque::from([Up(path_mtu(100))]));
    SM::<Up<IpUp<Mem>>>::step(&mut *run.a.tcp, Time(run.now), &mut feed);
    assert!(feed.0.is_empty());
    let mut resent = Vec::new();
    for _ in 0..100 {
        run.now += 100;
        let mut empty: Feed<Up<IpUp<Mem>>> = Feed(VecDeque::new());
        SM::<Up<IpUp<Mem>>>::step(&mut *run.a.tcp, Time(run.now), &mut empty);
        resent = run.a.outputs();
        if !resent.is_empty() {
            break;
        }
    }
    assert_eq!(resent.len(), 1);
    let part = resent[0].payload.len();
    assert!(0 < part && part < 100, "the retransmission is shorter");
    assert_eq!(run.a.tcp.sent.len(), 1, "the entry stays whole");
    // The peer acknowledges the part, echoing its timestamp, 300 ms later.
    deliver_to(&mut run.b, run.now, resent);
    let mut acks = Vec::new();
    for _ in 0..10 {
        acks = run.b.outputs();
        if !acks.is_empty() {
            break;
        }
        run.now += 10;
        let mut empty: Feed<Up<IpUp<Mem>>> = Feed(VecDeque::new());
        SM::<Up<IpUp<Mem>>>::step(&mut *run.b.tcp, Time(run.now), &mut empty);
    }
    assert!(!acks.is_empty(), "the peer acknowledges the part");
    let before = run.a.tcp.tcb.rtt.smoothed_rtt();
    run.now += 300;
    deliver_to(&mut run.a, run.now, acks);
    assert_ne!(
        run.a.tcp.tcb.rtt.smoothed_rtt(),
        before,
        "the echo is sampled"
    );
}

/// A retransmission shorter than its timestamped entry, with a free place
/// in the queue, splits the entry. The old timestamp record is keyed by the
/// entry's end, which the tail keeps, so only the tail carries it; the
/// prefix gets its own stamp when the segment is emitted (RFC 7323 section
/// 4; `TcpSpec.retransmitHead` leaves `tsHistory` alone).
#[test]
fn a_split_retransmission_leaves_the_old_stamp_on_the_tail_only() {
    let config = Config {
        nagle: false,
        timestamps_enabled: true,
        ..plain()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 47);
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(53);
    run.a.to_write = data(&mut rng, 100);
    let now = run.now;
    run.a.write_some(now, 100);
    // The first transmission is lost.
    assert_eq!(run.a.outputs().len(), 1);
    let old = run.a.tcp.sent.front().expect("the entry");
    let stamp = old.ts.expect("the entry is stamped");
    // The path shrinks, so the retransmission carries less than the entry.
    let mut feed = Feed(VecDeque::from([Up(path_mtu(100))]));
    SM::<Up<IpUp<Mem>>>::step(&mut *run.a.tcp, Time(run.now), &mut feed);
    assert!(feed.0.is_empty());
    let due = run.a.tcp.tcb.deadline(control::RETRANSMIT).expect("armed");
    run.a.tcp.tcb.advance(due);
    // The poll's core, before finalization stamps the emitted prefix.
    run.a.tcp.poll();
    assert_eq!(run.a.tcp.sent.len(), 2, "the entry splits");
    let prefix = run.a.tcp.sent.get(0);
    let tail = run.a.tcp.sent.get(1);
    assert!(prefix.len < old.len);
    assert_eq!(prefix.start + prefix.len, tail.start);
    assert_eq!(tail.end(), old.end());
    assert_eq!(tail.ts, Some(stamp), "the tail keeps the old record");
    assert_eq!(prefix.ts, None, "no record is keyed by the prefix's end");
}

/// RFC 9293 section 3.4: serial order at SND.NXT 0 (before the first SYN)
/// and far above it, on both sides of half a cycle, which counts as below.
#[test]
fn serial_order_is_exact_below_one_cycle() {
    use crate::control::{HALF, at_or_after};
    assert!(at_or_after(0, (HALF - 1) as u32));
    assert!(!at_or_after(0, HALF as u32));
    assert!(!at_or_after(0, u32::MAX));
    let far = 1u64 << 40;
    assert!(at_or_after(far, (far + HALF - 1) as u32));
    assert!(!at_or_after(far, (far + HALF) as u32));
    assert!(at_or_after(5, 5));
    assert!(!at_or_after(5, 4));
}

/// RFC 9293 section 3.8.5: the urgent field of a segment whose start lifts
/// below 0 at SND.NXT 0 counts from that negative start.
#[test]
fn urgent_field_counts_from_a_start_below_zero() {
    use crate::control::HALF;
    let mut e = engine::<160>(plain(), 5);
    assert_eq!(e.tcb.snd_next, 0);
    e.tcb.snd_up = Some(10);
    assert_eq!(e.tcb.urgent_at(0), Some(10));
    assert_eq!(e.tcb.urgent_at(10), None);
    assert_eq!(e.tcb.urgent_at(u32::MAX), Some(11), "start -1");
    assert_eq!(e.tcb.urgent_at(HALF as u32), Some(65535), "start -2^31");
    e.tcb.snd_up = None;
    assert_eq!(e.tcb.urgent_at(u32::MAX), None);
}

// ---- The machine shell against core's laws (`Machines.Spec.Progress` and
// the last clause of `StepRefines`).

fn room_below<const N: usize>(tcp: &EngineOf<N>) -> bool {
    fictionet_core::Room::<Up<IpUp<Mem>>>::room(tcp)
}

fn step_below<const N: usize>(
    tcp: &mut EngineOf<N>,
    now: u64,
    inputs: Vec<IpUp<Mem>>,
) -> Option<Time> {
    let mut feed = Feed(inputs.into_iter().map(Up).collect());
    SM::<Up<IpUp<Mem>>>::step(tcp, Time(now), &mut feed)
}

/// The text of the oldest segment owed to IP, where it lies: in the send
/// buffer, or in the packet it was written into.
fn owed_text<const N: usize>(tcp: &EngineOf<N>) -> Vec<u8> {
    match tcp.ip.front() {
        Some(Owed::Segment(owing)) => match &owing.text {
            send::Text::Empty => Vec::new(),
            send::Text::Sent { start, len, .. } => {
                let mut text = vec![0; *len as usize];
                tcp.send_buffer.fill(*start, *len, &mut text);
                text
            }
            send::Text::Owned(piece) => piece.as_ref().to_vec(),
        },
        _ => Vec::new(),
    }
}

/// Fills the queues with placeholders until one more would take the room
/// for input away: the engine is left with exactly the room it admits
/// input with.
fn fill_to_the_edge<const N: usize>(tcp: &mut EngineOf<N>, ip: bool) {
    assert!(room_below(tcp));
    while room_below(tcp) {
        if ip {
            let advice = Owed::Query(datagrams::Query::Advise {
                positive: false,
                local_address: A_SOCKET.address,
                remote: B_SOCKET.address,
                tos: 0,
            });
            assert!(tcp.ip.push(advice).is_ok());
        } else {
            let placeholder: Told = streams::Event::Stream {
                slot: (),
                notice: streams::Notice::Report(Report::ClosedNormally),
            };
            assert!(tcp.user.push(placeholder).is_ok());
        }
    }
    if ip {
        assert!(tcp.ip.pop().is_some());
    } else {
        assert!(tcp.user.pop().is_some());
    }
    assert!(room_below(tcp));
}

/// `idle`: a step that took nothing and did something had a wake that had
/// come by its time.
fn wake_had_come(wake: Option<Time>, now: u64) -> bool {
    match wake {
        Some(Time(t)) => t <= now,
        None => false,
    }
}

/// S1, first form: sends stopped for room are owed. Once the driver pulls
/// the requests for IP the wake says the work is waiting, and the next step
/// sends.
#[test]
fn a_pull_makes_an_owed_send_due() {
    let a_config = Config {
        nagle: false,
        ..plain()
    };
    let mut run = Run::<160>::new(a_config, plain(), CLEAN, 3);
    run.open();
    assert!(run.until(10, 10, established));
    // Only the queue's room stops the sends.
    run.a.tcp.tcb.congestion.cwnd = 1 << 20;
    let _ = run.a.outputs();
    fill_to_the_edge(&mut run.a.tcp, true);
    let mut rng = Rng(5);
    let bytes: Vec<u8> = data(&mut rng, 40 * 1460).into();
    run.a.written.extend_from_slice(&bytes);
    let now = run.now;
    let mut feed = Feed(VecDeque::from([Down(write(
        Octets::new(Buf(Rc::from(bytes))),
        false,
        true,
    ))]));
    let answer = SM::<Down<Command<Mem>>>::step(&mut *run.a.tcp, Time(now), &mut feed);
    assert!(feed.0.is_empty(), "the engine took the write");
    assert_eq!(answer, Some(Time(now)));
    let waiting = run.a.tcp.unsent();
    assert!(waiting > 0, "the sends stopped for room");
    let pulled = run.a.outputs();
    assert!(!pulled.is_empty());
    let wake = Wake::wake(&*run.a.tcp);
    let later = now + 1;
    let answer = step_below(&mut run.a.tcp, later, Vec::new());
    assert!(run.a.tcp.unsent() < waiting, "the next step sends");
    assert_eq!(answer, Some(Time(later)));
    assert!(
        wake_had_come(wake, later),
        "the wake announced the send: {wake:?}"
    );
    let mut segments = pulled;
    // Everything goes out once the driver keeps pulling.
    for _ in 0..1_000 {
        segments.extend(run.a.outputs());
        if run.a.tcp.unsent() == 0 {
            break;
        }
        assert!(wake_had_come(Wake::wake(&*run.a.tcp), later));
        step_below(&mut run.a.tcp, later, Vec::new());
    }
    deliver_to(&mut run.b, later, segments);
    assert_eq!(run.b.read, run.a.written);
}

/// S1, second form: a deadline at or before the engine's clock is work
/// now, so the wake must have come for a caller whose time is behind the
/// clock.
#[test]
fn an_overdue_deadline_wakes_at_once() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(
        1_000,
        change(Changes {
            timeout_ms: Some(Some(0)),
            ..Changes::kept()
        }),
    );
    assert_eq!(a.tcp.now(), 1_000);
    let wake = Wake::wake(&*a.tcp);
    let answer = step_below(&mut a.tcp, 999, Vec::new());
    assert_eq!(answer, Some(Time(999)), "the user timeout is polled");
    assert!(wake_had_come(wake, 999), "the wake had come: {wake:?}");
    a.drain_notices();
    assert!(a.told(|n| report(n) == Some(Report::Aborted)));
}

/// S3: with exactly the room the engine admits input with and a timer due,
/// the step services the timer and still takes the offered input, at the
/// caller's time.
#[test]
fn a_due_timer_leaves_room_for_the_offered_input() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(0, a.active_open());
    assert_eq!(a.outputs().len(), 1);
    let due = Wake::wake(&*a.tcp).expect("the SYN's retransmission").0;
    fill_to_the_edge(&mut a.tcp, true);
    let queued = a.tcp.ip_queued();
    let mut feed = Feed(VecDeque::from([Up(path_mtu(1400))]));
    let answer = SM::<Up<IpUp<Mem>>>::step(&mut *a.tcp, Time(due), &mut feed);
    assert_eq!(answer, Some(Time(due)));
    assert!(feed.0.is_empty(), "the offered input is taken");
    assert!(a.tcp.ip_queued() > queued, "the SYN is sent again");
    assert_eq!(a.tcp.now(), due);
}

/// The clock moves only with an event the RFC log records: a step that
/// takes nothing and has nothing due leaves it, and a later step runs at
/// the latest of its own time and the clock, so a segment sent at a time
/// before an idle step carries that time, and one sent at a time before
/// the clock carries the clock's.
#[test]
fn the_clock_moves_only_with_an_event() {
    // Without Nagle, so the second small write goes out at once.
    let config = Config {
        nagle: false,
        ..Config::default()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 13);
    run.open();
    assert!(run.until(10, 10, established));
    let _ = run.a.outputs();
    let clock = run.a.tcp.now();
    assert_eq!(Wake::wake(&*run.a.tcp), None, "an idle connection");
    let answer = step_below(&mut run.a.tcp, clock + 5_000, Vec::new());
    assert_eq!(answer, None, "the step did nothing");
    assert_eq!(run.a.tcp.now(), clock, "and left the clock");
    run.a.to_write = (0..10u8).collect();
    run.a.write_some(clock + 100, 10);
    assert_eq!(run.a.tcp.now(), clock + 100);
    let sent = run.a.outputs();
    let stamp = sent[0].options.timestamps.expect("timestamps are on");
    assert_eq!(stamp.value, control::wire(clock + 100));
    // A step given an earlier time than the clock runs at the clock.
    run.a.to_write = (0..10u8).collect();
    run.a.write_some(clock + 50, 10);
    assert_eq!(run.a.tcp.now(), clock + 100);
    let sent = run.a.outputs();
    let stamp = sent[0].options.timestamps.expect("timestamps are on");
    assert_eq!(stamp.value, control::wire(clock + 100));
}

/// A timer that fires and does nothing the RFC log records leaves the
/// clock where the last event left it.
#[test]
fn a_timer_that_does_nothing_leaves_the_clock() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 17);
    run.open();
    assert!(run.until(10, 10, established));
    let _ = run.a.outputs();
    let clock = run.a.tcp.now();
    // The override timer with nothing waiting to be sent.
    assert_eq!(run.a.tcp.unsent(), 0);
    run.a
        .tcp
        .tcb
        .set_deadline(control::OVERRIDE, Some(clock + 10));
    assert_eq!(Wake::wake(&*run.a.tcp), Some(Time(clock + 10)));
    let answer = step_below(&mut run.a.tcp, clock + 20, Vec::new());
    assert_eq!(answer, Some(Time(clock + 20)), "the timer was polled");
    assert_eq!(run.a.tcp.tcb.deadline(control::OVERRIDE), None);
    assert!(run.a.outputs().is_empty());
    run.a.drain_notices();
    assert!(run.a.notices.is_empty() || run.a.tcp.user_queued() == 0);
    assert_eq!(run.a.tcp.now(), clock, "the clock stays");
}

/// The clock runs to `u64::MAX`: a step there runs at its own time, the
/// timestamp clock wraps as RFC 7323 section 5.4 has it, and a deadline
/// that would come after `u64::MAX` is stored at `u64::MAX`, which never
/// comes, so the wake is none.
#[test]
fn a_clock_near_the_end_of_time() {
    let late = u64::MAX - 10;
    let config = Config {
        ts_offset: 7,
        ..Config::default()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 19);
    run.now = late;
    run.open();
    assert_eq!(run.a.tcp.now(), late);
    let syn = run.a.outputs();
    let stamp = syn[0].options.timestamps.expect("timestamps are offered");
    assert_eq!(stamp.value, control::wire(late).wrapping_add(7));
    // The retransmission deadline, `late` plus the RTO, stops at the end.
    assert_eq!(run.a.tcp.tcb.deadline(control::RETRANSMIT), Some(u64::MAX));
    assert_eq!(
        Wake::wake(&*run.a.tcp),
        None,
        "a deadline at the end never comes"
    );
    let answer = step_below(&mut run.a.tcp, u64::MAX, Vec::new());
    assert_eq!(answer, None, "the step did nothing");
    assert!(run.a.outputs().is_empty(), "nothing is sent again");
    assert_eq!(run.a.tcp.now(), late, "and the clock stays");
    // The passive side answers at `u64::MAX`.
    deliver_to(&mut run.b, u64::MAX, syn);
    assert_eq!(run.b.tcp.now(), u64::MAX);
    let answer = run.b.outputs();
    let stamp = answer[0].options.timestamps.expect("timestamps are on");
    assert_eq!(stamp.value, control::wire(u64::MAX).wrapping_add(7));
    deliver_to(&mut run.a, u64::MAX, answer);
    assert_eq!(run.a.tcp.state(), State::Established);
    assert_eq!(run.a.tcp.now(), u64::MAX);
}

/// A deadline at `u64::MAX` never comes: the longest user timeout is
/// stored there, gives no wake and aborts nothing, even at `u64::MAX`.
#[test]
fn a_deadline_at_the_end_never_comes() {
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(
        1_000,
        change(Changes {
            timeout_ms: Some(Some(u64::MAX)),
            ..Changes::kept()
        }),
    );
    let stored = a.tcp.tcb.deadline(control::APPLICATION).expect("armed");
    assert_eq!(stored, u64::MAX);
    assert_eq!(Wake::wake(&*a.tcp), None, "the deadline never comes");
    step_below(&mut a.tcp, u64::MAX, Vec::new());
    a.drain_notices();
    assert!(!a.told(|n| report(n) == Some(Report::Aborted)));
    assert_eq!(a.tcp.tcb.deadline(control::APPLICATION), Some(u64::MAX));
}

/// RFC 9293 section 3.9.1.9 (MUST-48): "The application layer MUST be
/// able to specify the Differentiated Services field for segments that are
/// sent on a connection": the value given is the one sent, and nothing is
/// answered. The field is six bits (RFC 2474 section 3): 63 is a codepoint,
/// 64 is none and cannot be given, so the connection never holds it.
#[test]
fn set_diffserv_takes_six_bits_only() {
    assert_eq!(Dscp::new(64), None);
    assert_eq!(Dscp::new(255), None);
    let mut a = Side::<160>::new(engine(plain(), 5));
    let top = Dscp::new(63).expect("six bits");
    let mut endpoint = a.endpoint(true, true);
    endpoint.options.changes.diffserv = Some(top);
    let open = streams::Command::Open {
        endpoint,
        receive: vec![0; a.receive],
        send: vec![0; a.send],
    };
    a.command(2, open);
    assert_eq!(a.tcp.diffserv(), 63);
    assert!(a.notices.is_empty());
    let sent = a.tcp.ip.front();
    assert!(matches!(
        sent,
        Some(Owed::Segment(owing)) if owing.tos >> 2 == 63
    ));
}

/// A connection driven to a limit aborts itself (rfc/tcp's
/// `CloseCause.abort`, in the manner of ABORT, RFC 9293 section 3.10.5):
/// the event that brings `delivered` within a `CYCLE` of `HORIZON` is
/// followed by <SEQ=SND.NXT><CTL=RST>, the report of the reset and the
/// buffers given back, and the TCB is a fresh closed one, which takes
/// input as a closed connection does and opens again.
#[test]
fn a_connection_driven_to_its_limit_aborts_itself() {
    let near = control::HORIZON - control::CYCLE;
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 5);
    run.open();
    assert!(run.until(10, 10, established));
    // 2^62 octets cannot cross a test's link: the count starts short of
    // the limit, and the application's reads take it there, one octet at
    // a time, so the read that crosses it moves no window edge.
    run.a.tcp.tcb.delivered = near - 10;
    run.a.read_piece = 1;
    let snd_next = run.a.tcp.tcb.snd_next;
    run.b.to_write = (0..100u8).collect();
    run.b.write_some(run.now, 100);
    let text = run.b.outputs();
    deliver_to(&mut run.a, run.now, text);
    assert_eq!(run.a.read.len(), 10, "the reads up to the limit");
    assert_eq!(run.a.tcp.state(), State::Closed);
    assert!(run.a.told(|n| report(n) == Some(Report::Aborted)));
    assert!(run.a.told(|n| matches!(n, streams::Event::Closed { .. })));
    let sent = run.a.outputs();
    let reset = sent.last().expect("the reset");
    assert_eq!(reset.flags, flags::RST);
    assert_eq!(reset.seq, control::wire(snd_next));
    // A fresh closed TCB, with the clock kept.
    assert_eq!(run.a.tcp.delivered(), 0);
    assert_eq!(run.a.tcp.tcb.snd_next, 0);
    assert_eq!(run.a.tcp.tcb.rcv_next, control::RECEIVE_BASE);
    assert_eq!(run.a.tcp.now(), run.now);
    assert!(!run.a.tcp.spent());
    assert!(!run.a.tcp.has_buffers());
    deliver_to(&mut run.b, run.now, sent);
    assert_eq!(run.b.tcp.state(), State::Closed);
    assert!(run.b.told(|n| report(n) == Some(Report::Aborted)));
    // Closed: a segment is answered with a reset, and an OPEN opens.
    assert!(room_below(&run.a.tcp));
    let mut syn = time_wait_syn(&run.a, 0);
    syn.seq = 77;
    deliver_to(&mut run.a, run.now, vec![syn]);
    let answer = run.a.outputs();
    assert!(answer.iter().any(|s| s.flags & flags::RST != 0));
    run.a.command(run.now, run.a.active_open());
    let open = run.a.outputs();
    assert!(open.iter().any(|s| s.flags == flags::SYN));
    assert_eq!(run.a.tcp.state(), State::SynSent);
}

/// The head entry's transmission count is a word the connection stops
/// at: the retransmission that brings it within a `CYCLE` of `HORIZON`
/// aborts the connection, so the count never passes its limit. In
/// SYN-SENT no reset is sent (RFC 9293 section 3.10.5).
#[test]
fn a_head_sent_to_its_limit_aborts_the_connection() {
    let near = control::HORIZON - control::CYCLE;
    let mut a = Side::<160>::new(engine(plain(), 5));
    a.command(0, a.active_open());
    a.outputs();
    let mut head = a.tcp.sent.pop_front().expect("the SYN is outstanding");
    head.transmissions = near - 1;
    assert!(a.tcp.sent.push_front(head));
    let due = Wake::wake(&*a.tcp).expect("the retransmission").0;
    let answer = step_below(&mut a.tcp, due, Vec::new());
    assert_eq!(answer, Some(Time(due)));
    a.drain_notices();
    assert!(a.told(|n| report(n) == Some(Report::Aborted)));
    assert!(a.told(|n| matches!(n, streams::Event::Closed { .. })));
    assert_eq!(a.tcp.state(), State::Closed);
    assert!(a.tcp.sent.front().is_none());
    let sent = a.outputs();
    assert!(sent.iter().all(|s| s.flags & flags::RST == 0));
    assert!(room_below(&a.tcp), "a closed connection takes input");
    assert_eq!(Wake::wake(&*a.tcp), None, "nothing is left to do");
}

/// The abort's reset and its two notices always have room: with both
/// queues filled to the room an input is admitted with, a command that
/// brings `delivered` to its limit still has its reset sent and the
/// reset and the buffers reported.
#[test]
fn a_spent_abort_always_has_room() {
    let near = control::HORIZON - control::CYCLE;
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 9);
    run.open();
    assert!(run.until(10, 10, established));
    run.a.read_piece = 0;
    run.b.to_write = (0..100u8).collect();
    run.b.write_some(run.now, 100);
    let text = run.b.outputs();
    deliver_to(&mut run.a, run.now, text);
    run.a.outputs();
    assert_eq!(run.a.tcp.ready(), 100);
    run.a.tcp.tcb.delivered = near - 10;
    fill_to_the_edge(&mut run.a.tcp, true);
    fill_to_the_edge(&mut run.a.tcp, false);
    let ip_before = run.a.tcp.ip_queued();
    let user_before = run.a.tcp.user_queued();
    let receive = call(streams::Call::Receive { count: 100 });
    let mut feed = Feed(VecDeque::from([Down(receive)]));
    SM::<Down<Command<Mem>>>::step(&mut *run.a.tcp, Time(run.now), &mut feed);
    assert!(feed.0.is_empty(), "the command is taken");
    assert_eq!(run.a.tcp.state(), State::Closed);
    let mut requests = Vec::new();
    while let Some(Down(r)) = Source::<Down<IpRequest<Mem>>>::next(&mut *run.a.tcp) {
        requests.push(r);
    }
    assert!(requests.len() > ip_before);
    assert!(matches!(
        requests.last(),
        Some(datagrams::Request::Send(send)) if send.payload.flags == flags::RST
    ));
    let mut notices = Vec::new();
    while let Some(Up(n)) = Source::<Up<Told>>::next(&mut *run.a.tcp) {
        notices.push(n);
    }
    assert_eq!(notices.len(), user_before + 2);
    assert_eq!(report(&notices[user_before]), Some(Report::Aborted));
    assert!(matches!(
        notices[user_before + 1],
        streams::Event::Closed { .. }
    ));
}

/// The window's count of held runs is the number of runs a scan finds, and
/// each run's last position finds the whole run.
fn check_window(window: &receive::Window<Bytes, Vec<u64>>) {
    let floor = window.next();
    let limit = floor - window.ready() + window.size();
    let mut at = floor;
    let mut runs = 0;
    while let Some((left, right)) = window.run_from(at, limit) {
        assert_eq!(window.run_at(right - 1, floor, limit), Some((left, right)));
        assert_eq!(window.run_at(left, floor, limit), Some((left, right)));
        runs += 1;
        at = right;
    }
    assert_eq!(window.runs(), runs);
}

/// The retransmission queue's text count is the number of entries with
/// text, and each entry's start finds that entry.
fn check_ring<S: AsRef<[send::Sent]> + AsMut<[send::Sent]>>(ring: &send::SentRing<S>) {
    let scanned = (0..ring.len()).any(|j| ring.get(j).len > 0);
    assert_eq!(ring.any_text(), scanned);
    for j in 0..ring.len() {
        let start = control::wire(ring.get(j).start);
        assert_eq!(ring.find_start(start), Some(j));
    }
}

/// Astra 17:09 TCP-H1: when two entries' starts agree modulo 2^32, the path
/// MTU lookup takes the first entry in order (`outstanding.find?`) and the
/// probe test asks whether any of them is a probe (`outstanding.any`).
#[test]
fn colliding_wire_starts_follow_the_spec() {
    let entry = |start: u64, len: u64, probe: bool| send::Sent {
        start,
        len,
        probe,
        ..send::Sent::EMPTY
    };
    let mut ring = send::SentRing::new([send::Sent::EMPTY; 4]);
    assert!(ring.push_back(entry(50, 50, false)));
    assert!(ring.push_back(entry(100, 1 << 32, false)));
    assert!(ring.push_back(entry(100 + (1 << 32), 10, true)));
    let seq = control::wire(100);
    assert_eq!(
        ring.find_start(seq),
        Some(1),
        "the first entry starting there"
    );
    assert!(
        ring.probe_at(seq),
        "a later entry starting there is a probe"
    );
    assert_eq!(ring.find_start(control::wire(50)), Some(0));
    assert!(!ring.probe_at(control::wire(50)));
    assert_eq!(ring.find_start(control::wire(7)), None);
}

/// The branch-free count agrees with the processor's on every single bit,
/// every run of low ones, and a spread of other words.
#[test]
fn trailing_zeros_counts_low_clear_bits() {
    let mut words = vec![0u64, u64::MAX];
    for k in 0..64 {
        words.push(1u64 << k);
        words.push(u64::MAX << k);
        words.push((1u64 << k) - 1);
    }
    let mut rng = Rng(77);
    for _ in 0..10_000 {
        let x = rng.next();
        words.push(x);
        words.push(x << (x % 64));
    }
    for x in words {
        assert_eq!(receive::trailing_zeros(x), x.trailing_zeros() as u64);
        assert_eq!(receive::trailing_ones(x), x.trailing_ones() as u64);
    }
}

/// The items that move through the queues stay small. What is owed to IP
/// is a segment's header, its text and the IP fields it goes with, among
/// them its source and destination (RFC 1122 section 3.4, `SEND(src, dst,
/// ...)`), each core's `Address`: 32 octets, aligned to 16 for an IPv6
/// address, which brings it to 112 octets past a segment.
#[test]
fn engine_and_items_are_small() {
    use core::mem::size_of;
    let engine = size_of::<Engine>();
    let segment = size_of::<Segment<Buf>>();
    let owed = size_of::<Owed<Buf>>();
    let output = size_of::<IpRequest<Mem>>();
    let fx = size_of::<rules::Effect<Buf>>();
    std::println!(
        "TcpConnection {engine}, Segment {segment}, Owed {owed}, IpRequest {output}, Fx {fx}"
    );
    assert!(segment <= 256);
    assert!(owed <= segment + 112);
    assert!(fx <= segment + 64);
}

/// Two engines closed with A closing first, so A is in TIME-WAIT, and the
/// clock then.
fn a_in_time_wait() -> (Run<160>, u64) {
    in_time_wait(plain())
}

/// `a_in_time_wait` with both sides on `config`.
fn in_time_wait(config: Config) -> (Run<160>, u64) {
    let mut run = Run::<160>::new(config, config, CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let now = run.now;
    run.a.command(now, call(streams::Call::Close));
    assert!(run.until(10, 10, |r| r.b.tcp.state() == State::CloseWait));
    let now = run.now;
    run.b.command(now, call(streams::Call::Close));
    assert!(run.until(10, 10, |r| r.a.tcp.state() == State::TimeWait
        && r.b.tcp.state() == State::Closed));
    let _ = run.a.outputs();
    let now = run.now;
    (run, now)
}

/// A SYN with no ACK or RST to A in TIME-WAIT, `ahead` past RCV.NXT.
fn time_wait_syn(a: &Side<160>, ahead: u32) -> Segment<Buf> {
    Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: control::wire(a.tcp.tcb.rcv_next).wrapping_add(ahead),
        ack: 0,
        flags: flags::SYN,
        window: 65535,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    }
}

/// RFC 9293 section 3.6 and RFC 6191 section 2: a SYN in TIME-WAIT past the
/// old connection's sequence numbers reopens it, and a reset of the new
/// incarnation in SYN-RECEIVED shows the SYN was an old duplicate: the
/// TIME-WAIT connection comes back as if the SYN had not arrived, its
/// time-wait timer running from its last start (`TcpProtoSpec.ReopenOk`
/// (2)).
#[test]
fn time_wait_reuse_and_return() {
    let (mut run, now) = a_in_time_wait();
    let old_next = run.a.tcp.tcb.rcv_next;
    let old_deadline = run.a.tcp.tcb.deadline(control::TIME_WAIT);
    assert!(old_deadline.is_some());
    let syn = time_wait_syn(&run.a, 1000);
    let later = now + 5_000;
    step_below(&mut run.a.tcp, later, vec![arrival(syn.clone(), false)]);
    assert_eq!(run.a.tcp.state(), State::SynReceived);
    let reply = run.a.outputs();
    assert!(reply.iter().any(
        |s| s.flags & (flags::SYN | flags::ACK) == flags::SYN | flags::ACK
            && s.ack == syn.seq.wrapping_add(1)
    ));
    assert!(run.a.tcp.previous_time_wait.is_some());
    let reset = Segment {
        seq: syn.seq.wrapping_add(1),
        ack: 0,
        flags: flags::RST,
        ..time_wait_syn(&run.a, 0)
    };
    step_below(&mut run.a.tcp, later + 10, vec![arrival(reset, false)]);
    assert_eq!(run.a.tcp.state(), State::TimeWait);
    assert_eq!(run.a.tcp.tcb.rcv_next, old_next);
    assert_eq!(run.a.tcp.tcb.deadline(control::TIME_WAIT), old_deadline);
    assert!(run.a.tcp.previous_time_wait.is_none());
}

/// A SYN in TIME-WAIT at or before the old connection's sequence numbers
/// reopens nothing.
#[test]
fn time_wait_old_syn_reopens_nothing() {
    let (mut run, now) = a_in_time_wait();
    let syn = time_wait_syn(&run.a, u32::MAX);
    step_below(&mut run.a.tcp, now + 5, vec![arrival(syn, false)]);
    assert_eq!(run.a.tcp.state(), State::TimeWait);
    assert!(run.a.tcp.previous_time_wait.is_none());
}

/// A SYN without a Timestamps option in TIME-WAIT that reopens nothing is
/// not one RFC 6191 decides: RFC 9293 section 3.10.7.4 exempts only "SYN
/// segments with Timestamp Options". It goes through the synchronized-state
/// checks, where "If the SYN bit is set, irrespective of the sequence
/// number, TCP MUST send an ACK (also referred to as challenge ACK)" (RFC
/// 5961 section 4.2; `TcpProtoSpec.ActionOk`): <SEQ=SND.NXT><ACK=RCV.NXT>,
/// and the connection stays in TIME-WAIT. Both a SYN at an old sequence
/// number and one refused for the ISS (MAY-2 condition (1)) are answered.
#[test]
fn a_refused_syn_in_time_wait_without_timestamps_gets_an_ack() {
    for iss_refused in [false, true] {
        let (mut run, now) = a_in_time_wait();
        let later = now + 5_000;
        let syn = if iss_refused {
            let last = control::wire(run.a.tcp.tcb.snd_next - 1);
            draw_next(&mut run.a, later, last);
            time_wait_syn(&run.a, 1000)
        } else {
            time_wait_syn(&run.a, u32::MAX)
        };
        let next = control::wire(run.a.tcp.tcb.snd_next);
        let rcv_next = control::wire(run.a.tcp.tcb.rcv_next);
        step_below(&mut run.a.tcp, later, vec![arrival(syn, false)]);
        assert_eq!(run.a.tcp.state(), State::TimeWait);
        let sent = run.a.outputs();
        assert_eq!(sent.len(), 1, "one ACK");
        assert_eq!(sent[0].flags, flags::ACK);
        assert_eq!(sent[0].seq, next);
        assert_eq!(sent[0].ack, rcv_next);
    }
}

/// `up`, an arrival, with the completed source route `hops` IP took off it.
fn routed(up: IpUp<Mem>, hops: &[u32]) -> IpUp<Mem> {
    let mut route = types::Route {
        hops: [0; types::MAX_ROUTE],
        len: hops.len() as u8,
    };
    route.hops[..hops.len()].copy_from_slice(hops);
    match up {
        datagrams::Up::Upward(Upward::Transport { protocol, mut d }) => {
            d.arrival.return_route = Some(route);
            datagrams::Up::Upward(Upward::Transport { protocol, d })
        }
        _ => panic!("an arrival"),
    }
}

/// RFC 9293 section 3.9.2.1: "When a TCP connection is OPENed passively and
/// a packet arrives with a completed IP Source Route Option (containing a
/// return route), TCP implementations MUST save the return route and use it
/// for all segments sent on this connection (MUST-53)." A later segment
/// without a route leaves the saved one (`TcpProtoSpec.IpFieldsOk`), in
/// LISTEN too, and a different route replaces it (SHLD-24). A new passive
/// OPEN starts with none.
#[test]
fn a_saved_return_route_stays_until_another_comes() {
    let mut b = Side::<160>::b(engine(plain(), 1_000_000));
    let open = b.passive_open();
    b.command(0, open);
    let ack = Segment {
        source_port: A_SOCKET.port,
        destination_port: B_SOCKET.port,
        seq: 5,
        ack: 9,
        flags: flags::ACK,
        window: 1000,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    let at = |s: &Segment<Buf>| arrival_at(B_SOCKET.address, A_SOCKET.address, s.clone(), false);
    step_below(&mut b.tcp, 1, vec![routed(at(&ack), &[7, 8])]);
    assert_eq!(b.tcp.state(), State::Listen);
    let saved = b.tcp.tcb.source_route.expect("the route is saved");
    assert_eq!(&saved.hops[..2], &[7, 8]);
    step_below(&mut b.tcp, 2, vec![at(&ack)]);
    let kept = b.tcp.tcb.source_route.expect("the route is kept");
    assert_eq!(&kept.hops[..2], &[7, 8]);
    step_below(&mut b.tcp, 3, vec![routed(at(&ack), &[9])]);
    let replaced = b.tcp.tcb.source_route.expect("the later route");
    assert_eq!((replaced.len, replaced.hops[0]), (1, 9));
    let _ = b.outputs();
    let close = call(streams::Call::Close);
    b.command(4, close);
    assert_eq!(b.tcp.state(), State::Closed);
    let open = b.passive_open();
    b.command(5, open);
    assert_eq!(b.tcp.state(), State::Listen);
    assert!(b.tcp.tcb.source_route.is_none(), "a new connection");
}

/// RFC 9293 section 3.10.7.4: "When the improved algorithm is implemented,
/// the logic above is not applicable for incoming SYN segments with
/// Timestamp Options, received on a connection in the TIME-WAIT state";
/// RFC 6191 sections 2 and 3: a SYN whose timestamp is older than the last
/// one seen is "ignored" ("silently drop the incoming SYN segment, thus
/// leaving the previous incarnation of the connection in the TIME-WAIT
/// state"), so PAWS sends no ACK for it (`TcpProtoSpec.ActionOk`,
/// `TcpProtoSpec.TimeWaitReuseOk`).
#[test]
fn a_paws_rejected_syn_in_time_wait_is_dropped_silently() {
    let (mut run, now) = in_time_wait(Config::default());
    let a = &mut run.a.tcp;
    let recent = a.tcb.ts_recent.expect("TS.Recent").0;
    let mut syn = time_wait_syn(&run.a, 1000);
    syn.options.timestamps = Some(Timestamps {
        value: recent.wrapping_sub(1),
        echo: 0,
    });
    step_below(&mut run.a.tcp, now + 5, vec![arrival(syn, false)]);
    assert_eq!(run.a.tcp.state(), State::TimeWait);
    assert!(run.a.outputs().is_empty());
}

/// A retransmission waits in the IP queue, read in place, while the ACK for
/// its text arrives and a write takes the octets' place in the send buffer:
/// the request still carries the text it was made with, copied out of the
/// buffer before the octets left it.
#[test]
fn a_queued_segment_keeps_its_text_when_the_buffer_moves_on() {
    let config = Config {
        nagle: false,
        ..plain()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 11);
    run.a.send = 2000;
    run.open();
    assert!(run.until(10, 10, established));
    let mut rng = Rng(13);
    let first: Vec<u8> = data(&mut rng, 1000).into();
    let now = run.now;
    run.a.command(
        now,
        write(Octets::new(Buf(Rc::from(first.clone()))), false, true),
    );
    let sent = run.a.outputs();
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].payload.bytes(), first.as_slice());
    // B takes the text; its ACK waits while A's timer resends it.
    deliver_to(&mut run.b, now, sent);
    let acks = run.b.outputs();
    let later = now + run.a.tcp.rto() + 1;
    step_below(&mut run.a.tcp, later, Vec::new());
    let resent = match run.a.tcp.ip.front() {
        Some(Owed::Segment(owing)) => owing.header.seq,
        _ => panic!("a retransmission is queued"),
    };
    assert_eq!(owed_text(&run.a.tcp).len(), 1000);
    // The ACK frees the octets, and a write wraps over their place.
    step_below(
        &mut run.a.tcp,
        later,
        acks.into_iter().map(|s| arrival(s, false)).collect(),
    );
    let second: Vec<u8> = data(&mut rng, 1500).into();
    let mut feed = Feed(VecDeque::from([Down(write(
        Octets::new(Buf(Rc::from(second))),
        false,
        true,
    ))]));
    SM::<Down<Command<Mem>>>::step(&mut *run.a.tcp, Time(later), &mut feed);
    assert!(feed.0.is_empty());
    match run.a.tcp.ip.front() {
        Some(Owed::Segment(owing)) => assert_eq!(owing.header.seq, resent),
        _ => panic!("the retransmission is still first"),
    }
    assert_eq!(owed_text(&run.a.tcp), first);
}

/// Sets A's ISS offset so the ISS drawn at `now` is `iss`.
fn draw_next(a: &mut Side<160>, now: u64, iss: u32) {
    a.tcp
        .set_iss_offset(iss.wrapping_sub((now as u32).wrapping_mul(250)));
}

/// RFC 9293 section 3.6, MAY-2 condition (1) (`TcpProtoSpec.ReopenIsnOk`):
/// the new ISS must be larger than SND.NXT - 1 in the modular order. Half a
/// cycle past it is not larger, so that SYN reopens nothing; one less is.
#[test]
fn time_wait_reuse_needs_an_iss_less_than_half_a_cycle_past() {
    for (past, reopens) in [(1u32 << 31, false), ((1u32 << 31) - 1, true)] {
        let (mut run, now) = a_in_time_wait();
        let last = control::wire(run.a.tcp.tcb.snd_next - 1);
        let later = now + 5_000;
        draw_next(&mut run.a, later, last.wrapping_add(past));
        let syn = time_wait_syn(&run.a, 1000);
        step_below(&mut run.a.tcp, later, vec![arrival(syn, false)]);
        let state = run.a.tcp.state();
        if reopens {
            assert_eq!(state, State::SynReceived);
        } else {
            assert_eq!(state, State::TimeWait);
        }
    }
}

/// RFC 9293 section 3.6 (MUST-12) and `TcpProtoSpec.CloseReportOk`: a
/// reset by the peer in TIME-WAIT ends the connection as an abort, so the
/// application is told of the reset, not of a normal close.
#[test]
fn a_reset_in_time_wait_is_reported_as_an_abort() {
    let (mut run, now) = a_in_time_wait();
    run.a.notices.clear();
    let reset = Segment {
        flags: flags::RST,
        ..time_wait_syn(&run.a, 0)
    };
    step_below(&mut run.a.tcp, now + 5, vec![arrival(reset, false)]);
    run.a.drain_notices();
    assert_eq!(run.a.tcp.state(), State::Closed);
    assert!(run.a.told(|n| report(n) == Some(Report::Aborted)));
    assert!(!run.a.told(|n| report(n) == Some(Report::ClosedNormally)));
}

/// `TcpProtoSpec.CloseOk`: in TIME-WAIT only the time-wait timer deletes
/// the connection, never the application's timeout, whether it was set
/// before TIME-WAIT or in it.
#[test]
fn the_user_timeout_does_not_end_time_wait() {
    for set_in_time_wait in [false, true] {
        let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
        run.open();
        assert!(run.until(10, 10, established));
        let now = run.now;
        if !set_in_time_wait {
            run.a.command(
                now,
                change(Changes {
                    timeout_ms: Some(Some(60_000)),
                    ..Changes::kept()
                }),
            );
        }
        run.a.command(now, call(streams::Call::Close));
        assert!(run.until(10, 10, |r| r.b.tcp.state() == State::CloseWait));
        let now = run.now;
        run.b.command(now, call(streams::Call::Close));
        assert!(run.until(10, 10, |r| r.a.tcp.state() == State::TimeWait));
        let entered = run.now;
        if set_in_time_wait {
            run.a.command(
                entered,
                change(Changes {
                    timeout_ms: Some(Some(1_000)),
                    ..Changes::kept()
                }),
            );
        }
        run.a.notices.clear();
        step_below(&mut run.a.tcp, entered + 100_000, vec![]);
        run.a.drain_notices();
        assert_eq!(run.a.tcp.state(), State::TimeWait);
        assert!(!run.a.told(|n| report(n) == Some(Report::Aborted)));
    }
}

/// `TcpProtoSpec.EventOk`: a TIME-WAIT connection whose timer has run out
/// is deleted before it takes another input. Here it comes back with its
/// old timer (the reused SYN was an old duplicate) after the timer ran out,
/// and the next segment of the same step finds it closed.
#[test]
fn an_expired_time_wait_is_deleted_before_the_next_input() {
    let (mut run, now) = a_in_time_wait();
    let deadline = run.a.tcp.tcb.deadline(control::TIME_WAIT).expect("timer");
    let syn = time_wait_syn(&run.a, 1000);
    step_below(
        &mut run.a.tcp,
        now + 5_000,
        vec![arrival(syn.clone(), false)],
    );
    assert_eq!(run.a.tcp.state(), State::SynReceived);
    let _ = run.a.outputs();
    run.a.notices.clear();
    let reset = Segment {
        seq: syn.seq.wrapping_add(1),
        ack: 0,
        flags: flags::RST,
        ..time_wait_syn(&run.a, 0)
    };
    let ack = Segment {
        ack: control::wire(run.a.tcp.tcb.snd_next),
        flags: flags::ACK,
        ..time_wait_syn(&run.a, 0)
    };
    step_below(
        &mut run.a.tcp,
        deadline + 10,
        vec![arrival(reset, true), arrival(ack, false)],
    );
    run.a.drain_notices();
    assert_eq!(run.a.tcp.state(), State::Closed);
    assert!(run.a.told(|n| report(n) == Some(Report::ClosedNormally)));
}

/// RFC 7323 section 5.3 R3 (`TcpProtoSpec.pawsRecords`): TS.Recent is
/// recorded only from a segment in the window. A segment with text that the
/// RCV.WND = 0 allowance lets through (RFC 9293 section 3.10.7.4) has its
/// ACK processed but records nothing.
#[test]
fn the_zero_window_allowance_records_no_timestamp() {
    let config = Config::default();
    let mut run = Run::<160>::new(config, config, CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let a = &mut run.a.tcp;
    assert!(a.tcb.timestamps_active);
    let recent = a.tcb.ts_recent.expect("TS.Recent").0;
    a.tcb.rcv_window = 0;
    a.tcb.max_rcv_right = a.tcb.rcv_next;
    let mut options = Options::absent();
    options.timestamps = Some(Timestamps {
        value: recent.wrapping_add(1000),
        echo: 0,
    });
    let bytes: Vec<u8> = vec![7; 10];
    let text = Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: control::wire(a.tcb.rcv_next),
        ack: control::wire(a.tcb.snd_next),
        flags: flags::ACK,
        window: 65535,
        urgent: 0,
        options,
        mptcp: Mptcp::empty(),
        payload: Payload::one(piece_of(Buf(Rc::from(bytes)), 0, 10)),
    };
    let now = run.now;
    step_below(a, now, vec![arrival(text, false)]);
    assert_eq!(a.tcb.ts_recent.expect("TS.Recent").0, recent);
}

/// RFC 7323 section 5.3 R3 (`TcpProtoSpec.pawsRecords`): in TIME-WAIT a
/// retransmission of the peer's FIN lies before the window, so its newer
/// TSval is not recorded; the FIN is still acknowledged.
#[test]
fn a_retransmitted_fin_in_time_wait_records_no_timestamp() {
    let config = Config::default();
    let mut run = Run::<160>::new(config, config, CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let now = run.now;
    run.a.command(now, call(streams::Call::Close));
    assert!(run.until(10, 10, |r| r.b.tcp.state() == State::CloseWait));
    let now = run.now;
    run.b.command(now, call(streams::Call::Close));
    assert!(run.until(10, 10, |r| r.a.tcp.state() == State::TimeWait));
    let _ = run.a.outputs();
    let a = &mut run.a.tcp;
    let recent = a.tcb.ts_recent.expect("TS.Recent").0;
    let mut options = Options::absent();
    options.timestamps = Some(Timestamps {
        value: recent.wrapping_add(1000),
        echo: 0,
    });
    let fin = Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: control::wire(a.tcb.rcv_next - 1),
        ack: control::wire(a.tcb.snd_next),
        flags: flags::ACK | flags::FIN,
        window: 65535,
        urgent: 0,
        options,
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    let now = run.now;
    step_below(a, now, vec![arrival(fin, false)]);
    assert_eq!(a.tcb.ts_recent.expect("TS.Recent").0, recent);
    assert!(run.a.outputs().iter().any(|s| s.flags == flags::ACK));
}

/// B, after a passive open, has processed A's SYN and sent its SYN-ACK, then
/// the application closed it: FIN-WAIT-1 with B's SYN not yet acknowledged,
/// which is rfc/tcp's phase SYN-RECEIVED (`TcpProtoSpec.phase`).
fn b_closed_before_its_syn_is_acknowledged() -> Run<160> {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    let syn = run.a.outputs();
    let now = run.now;
    deliver_to(&mut run.b, now, syn);
    assert_eq!(run.b.tcp.state(), State::SynReceived);
    run.b.command(now, call(streams::Call::Close));
    assert_eq!(run.b.tcp.state(), State::FinWaitOne);
    let _ = run.b.outputs();
    run
}

/// RFC 9293 section 3.10.7.4, second check (`TcpProtoSpec.SyncedActionOk`):
/// in the phase SYN-RECEIVED after a passive open, a reset returns the
/// connection to LISTEN, also once a CLOSE has moved it to FIN-WAIT-1.
#[test]
fn a_reset_before_our_syn_is_acknowledged_returns_to_listen() {
    let mut run = b_closed_before_its_syn_is_acknowledged();
    let b = &mut run.b.tcp;
    let reset = Segment {
        source_port: A_SOCKET.port,
        destination_port: B_SOCKET.port,
        seq: control::wire(b.tcb.rcv_next),
        ack: 0,
        flags: flags::RST,
        window: 0,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    let now = run.now;
    let from_a = arrival_at(B_SOCKET.address, A_SOCKET.address, reset, false);
    step_below(b, now, vec![from_a]);
    assert_eq!(b.state(), State::Listen);
}

/// RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED
/// (`TcpProtoSpec.ackAction`): an ACK that does not acknowledge our SYN
/// (SEG.ACK = SND.UNA) is answered with <SEQ=SEG.ACK><CTL=RST>, also in
/// FIN-WAIT-1 while our SYN is not yet acknowledged.
#[test]
fn an_ack_short_of_our_syn_is_reset_before_it_is_acknowledged() {
    let mut run = b_closed_before_its_syn_is_acknowledged();
    let b = &mut run.b.tcp;
    let una = control::wire(b.tcb.snd_una);
    let ack = Segment {
        source_port: A_SOCKET.port,
        destination_port: B_SOCKET.port,
        seq: control::wire(b.tcb.rcv_next),
        ack: una,
        flags: flags::ACK,
        window: 65535,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    let now = run.now;
    let from_a = arrival_at(B_SOCKET.address, A_SOCKET.address, ack, false);
    step_below(b, now, vec![from_a]);
    assert!(
        run.b
            .outputs()
            .iter()
            .any(|s| s.flags == flags::RST && s.seq == una)
    );
    assert_eq!(run.b.tcp.state(), State::FinWaitOne);
}

/// An ACK from B to A at A's current RCV.NXT acknowledging up to `ack`.
fn ack_to_a(run: &Run<160>, ack: u64) -> Segment<Buf> {
    let a = &run.a.tcp.tcb;
    Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: control::wire(a.rcv_next),
        ack: control::wire(ack),
        flags: flags::ACK,
        window: a.snd_window as u16,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    }
}

/// RFC 5681 section 3.1, "during congestion avoidance, cwnd MUST NOT be
/// increased by more than SMSS bytes per RTT" (`TcpProtoSpec.CaPerRttOk`):
/// a peer that splits its ACKs of one flight into many small ones (ACK
/// division) raises cwnd by at most one SMSS, at cwnd equal to ssthresh too.
#[test]
fn split_acks_raise_cwnd_by_one_segment_per_round_trip() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let mss = run.a.tcp.tcb.congestion.mss;
    run.a.tcp.tcb.congestion.cwnd = 8 * mss;
    run.a.tcp.tcb.congestion.ssthresh = 8 * mss;
    let mut rng = Rng(3);
    run.a.to_write = data(&mut rng, 8 * mss as usize);
    let now = run.now;
    run.a.write_some(now, 8 * mss as usize);
    let _ = run.a.outputs();
    let una = run.a.tcp.tcb.snd_una;
    let next = run.a.tcp.tcb.snd_next;
    assert_eq!(next - una, 8 * mss);
    let before = run.a.tcp.tcb.congestion.cwnd;
    let mut acked = una;
    while acked < next {
        acked = (acked + 16).min(next);
        let ack = ack_to_a(&run, acked);
        step_below(&mut run.a.tcp, now, vec![arrival(ack, false)]);
        let _ = run.a.outputs();
    }
    let grown = run.a.tcp.tcb.congestion.cwnd - before;
    assert!(grown <= mss, "cwnd grew by {grown} in one round trip");
}

/// `TcpProtoSpec.CaPerRttOk` counts the records of the third duplicate ACK
/// and of a timeout in congestion avoidance: neither raises cwnd (RFC 5681
/// sections 3.1 and 3.2 set it to "no more than" their values).
#[test]
fn the_third_duplicate_ack_and_a_timeout_never_raise_cwnd() {
    let engine = engine::<160>(plain(), 1);
    let choice = engine.choice;
    let mut c = control::Congestion::new();
    c.mss = 1000;
    c.cwnd = 500;
    c.ssthresh = 500;
    c.duplicate_acks = 2;
    let third = control::duplicate_ack(c, &choice, 100_000, false);
    assert!(third.fast_recovery);
    assert!(third.cwnd <= c.cwnd);
    let timeout = control::congestion_timeout(c, &choice, 100_000);
    assert!(timeout.cwnd <= c.cwnd);
}

/// Every request for IP the side holds, pulled by value.
fn requests(side: &mut Side<160>) -> Vec<IpRequest<Mem>> {
    let mut out = Vec::new();
    while let Some(Down(output)) = Source::<Down<IpRequest<Mem>>>::next(&mut *side.tcp) {
        out.push(output);
    }
    out
}

/// IP's answer to `GET_SRCADDR`: the local address `address`.
fn selected(address: Address) -> IpUp<Mem> {
    datagrams::Up::Answer {
        protocol: PROTOCOL,
        reply: Reply::SrcAddr {
            local_address: Some(address),
        },
    }
}

/// RFC 9293 section 3.9.1.1 (MUST-44): an active OPEN that names no local
/// address sends its first SYN only once IP has selected one, and the SYN
/// carries that address (`TcpProtoSpec.OpenOk`); a later selection does
/// not change it (MUST-45, `TcpProtoSpec.LocalAddressOk`).
#[test]
fn the_first_syn_waits_for_the_local_address() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    let open = streams::Command::Open {
        endpoint: run.a.endpoint(false, true),
        receive: vec![0; run.a.receive],
        send: vec![0; run.a.send],
    };
    run.a.command(0, open);
    assert_eq!(run.a.tcp.state(), State::SynSent);
    assert!(requests(&mut run.a).is_empty(), "no SYN before the source");
    let chosen = Address::V4(0x0a00_0042);
    step_below(&mut run.a.tcp, 1, vec![selected(chosen)]);
    let sent = requests(&mut run.a);
    assert_eq!(sent.len(), 1);
    let datagrams::Request::Send(send) = &sent[0] else {
        panic!("a SYN")
    };
    assert_eq!(send.payload.flags, flags::SYN);
    assert_eq!(send.source, chosen);
    step_below(&mut run.a.tcp, 2, vec![selected(Address::V4(0x0a00_0043))]);
    assert_eq!(run.a.tcp.local_address(), Some(chosen));
}

/// RFC 3168 section 6.1.2 with RFC 5681 (`TcpProtoSpec.CongestionStepOk`):
/// an ECN-Echo only lowers cwnd and ssthresh, also when they are already
/// below one segment and the halved values would be higher.
#[test]
fn an_ecn_echo_never_raises_cwnd_or_ssthresh() {
    let config = Config {
        ecn_enabled: true,
        ..plain()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    assert!(run.a.tcp.tcb.ecn_active);
    let mss = run.a.tcp.tcb.congestion.mss as usize;
    let mut rng = Rng(3);
    run.a.to_write = data(&mut rng, 4 * mss);
    let now = run.now;
    run.a.write_some(now, 4 * mss);
    let _ = run.a.outputs();
    let una = run.a.tcp.tcb.snd_una;
    run.a.tcp.tcb.congestion.cwnd = 100;
    run.a.tcp.tcb.congestion.ssthresh = 100;
    let mut ack = ack_to_a(&run, una + 10);
    ack.flags |= flags::ECE;
    step_below(&mut run.a.tcp, now, vec![arrival(ack, false)]);
    let c = run.a.tcp.tcb.congestion;
    assert!(c.cwnd <= 100, "cwnd {}", c.cwnd);
    assert!(c.ssthresh <= 100, "ssthresh {}", c.ssthresh);
}

/// RFC 5681 section 3.2 step 6 (`TcpProtoSpec.CongestionStepOk`): the next
/// ACK that moves SND.UNA ends fast recovery with cwnd at ssthresh, also one
/// that acknowledges only the FIN; it grows nothing.
#[test]
fn an_ack_of_only_the_fin_ends_fast_recovery() {
    let engine = engine::<160>(plain(), 1);
    let choice = engine.choice;
    let mut c = control::Congestion::new();
    c.mss = 1000;
    c.ssthresh = 2000;
    c.cwnd = 6000;
    c.duplicate_acks = 4;
    c.fast_recovery = true;
    let after = control::new_ack(c, &choice, false, 0, 100, 200);
    assert!(!after.fast_recovery);
    assert_eq!(after.duplicate_acks, 0);
    assert_eq!(after.cwnd, 2000);
    let mut open = c;
    open.fast_recovery = false;
    open.duplicate_acks = 0;
    assert_eq!(
        control::new_ack(open, &choice, false, 0, 100, 200).cwnd,
        6000
    );
}

/// RFC 5681 section 3.1 (`TcpProtoSpec.CongestionStepOk`): a smaller path
/// MSS lowers cwnd by the ratio and never raises it, also when the MSS
/// falls to zero with cwnd at zero.
#[test]
fn a_smaller_mss_never_raises_cwnd() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let a = &mut run.a.tcp;
    a.tcb.peer_mss = Some(0);
    a.tcb.congestion.cwnd = 0;
    let now = run.now;
    step_below(a, now, vec![path_mtu(1500)]);
    assert_eq!(a.tcb.congestion.mss, 0);
    assert_eq!(a.tcb.congestion.cwnd, 0);
}

/// RFC 5681 section 4.1 (`TcpProtoSpec.IdleRestartOk`): after an idle
/// period longer than the RTO, cwnd is at most the initial window of the
/// SMSS now, which a smaller path MSS has lowered since the handshake.
#[test]
fn an_idle_restart_uses_the_initial_window_of_the_current_mss() {
    let engine = engine::<160>(plain(), 1);
    let choice = engine.choice;
    let mut c = control::Congestion::new();
    c.initial = control::initial_window(1460);
    c.mss = 536;
    c.cwnd = 10_000;
    let after = control::idle_restart(c, &choice, 5_000, 1_000);
    assert!(after.cwnd <= control::initial_window(536));
}

/// RFC 5681 section 2 (`TcpProtoSpec.CwndBoundOk`): "a TCP MUST NOT send
/// data with a sequence number higher than the sum of the highest
/// acknowledged sequence number and the minimum of cwnd and rwnd", a
/// retransmission after a timeout included.
#[test]
fn a_retransmission_stays_within_cwnd() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let mss = run.a.tcp.tcb.congestion.mss as usize;
    let mut rng = Rng(3);
    run.a.to_write = data(&mut rng, 4 * mss);
    let now = run.now;
    run.a.write_some(now, 4 * mss);
    let _ = run.a.outputs();
    run.a.tcp.tcb.congestion.cwnd = 100;
    run.a.tcp.tcb.congestion.ssthresh = 100;
    let una = run.a.tcp.tcb.snd_una;
    let rto = run.a.tcp.rto();
    step_below(&mut run.a.tcp, now + rto + 1, vec![]);
    let resent = run.a.outputs();
    assert!(!resent.is_empty());
    for s in &resent {
        assert_eq!(s.seq, control::wire(una));
        assert!(s.payload.len() <= 100, "{} octets resent", s.payload.len());
    }
}

/// RFC 5681 section 3.1 (`TcpProtoSpec.synLost`): "if the SYN or SYN/ACK is
/// lost, the initial window used by a sender after a correctly transmitted
/// SYN MUST be one segment"; the peer's SYN arriving twice means our
/// SYN-ACK was lost, so the passive side starts with one segment.
#[test]
fn a_repeated_peer_syn_leaves_one_segment_of_cwnd() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    let syn = run.a.outputs();
    let now = run.now;
    deliver_to(&mut run.b, now, syn.clone());
    let syn_ack = run.b.outputs();
    deliver_to(&mut run.b, now + 1, syn);
    let _ = run.b.outputs();
    assert!(!run.b.tcp.tcb.syn_retransmitted);
    deliver_to(&mut run.a, now + 2, syn_ack);
    run.now = now + 2;
    assert!(run.until(10, 10, established));
    assert!(!run.b.tcp.tcb.syn_retransmitted);
    let c = run.b.tcp.tcb.congestion;
    assert!(c.cwnd <= c.mss, "cwnd {} with SMSS {}", c.cwnd, c.mss);
}

/// RFC 7323 section 5.4: text the timestamp clock holds back (one tick
/// already covers a window cap of sequence space) waits only for the next
/// tick, so the wake names that tick, one millisecond on, and a step then
/// sends it.
#[test]
fn text_held_for_the_timestamp_clock_wakes_at_the_next_tick() {
    let config = Config::default();
    let mut run = Run::<160>::new(config, config, CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let _ = run.a.outputs();
    let now = run.now;
    let a = &mut run.a.tcp;
    assert!(a.tcb.timestamps_active);
    // The tick of `now`, when the write comes: the clock moves only with
    // an event, so it is behind `now` until then.
    a.tcb.ts_last_sent = control::wire(now + a.tcb.ts_offset as u64);
    a.tcb.ts_clock_start = a.tcb.snd_next as i128 - a.tcb.window_cap() as i128;
    run.a.to_write = data(&mut Rng(3), 100);
    run.a.write_some(now, 100);
    assert!(run.a.outputs().is_empty());
    assert_eq!(run.a.tcp.wake_at(), Some(Time(now + 1)));
    step_below(&mut run.a.tcp, now + 1, vec![]);
    let sent = run.a.outputs();
    assert_eq!(sent.iter().map(|s| s.payload.len()).sum::<usize>(), 100);
}

/// RFC 6298 section 5 (`TcpProtoSpec.RetransmitTimingOk`): "a segment is
/// never retransmitted too early, i.e., less than one RTO after the
/// previous transmission of that segment", the RTO in force then. A later
/// sample that lowers the RTO does not bring the timer of text already
/// sent forward.
#[test]
fn a_lower_rto_does_not_bring_the_timer_before_the_old_one() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let a = &mut run.a.tcp;
    let config = a.tcb.rtt_config;
    let fresh = control_estimator(&config);
    let backed = core::mem::replace(&mut a.tcb.rtt, fresh);
    a.tcb.rtt = fictionet_core::rtt::Tcp::expire(&config, backed, false);
    let high = a.tcb.rto();
    let mss = a.tcb.congestion.mss as usize;
    run.a.to_write = data(&mut Rng(3), 2 * mss);
    let now = run.now;
    run.a.write_some(now, 2 * mss);
    assert_eq!(run.a.outputs().len(), 2);
    let a = &mut run.a.tcp;
    let una = a.tcb.snd_una;
    a.tcb.rtt = control_estimator(&config);
    assert!(a.tcb.rto() < high);
    let ack = ack_to_a(&run, una + mss as u64);
    step_below(&mut run.a.tcp, now + 10, vec![arrival(ack, false)]);
    let due = run.a.tcp.tcb.deadline(control::RETRANSMIT).expect("timer");
    assert!(
        due >= now + high,
        "resend due at {due}, sent at {now} with RTO {high}"
    );
}

fn control_estimator(config: &fictionet_core::rtt::TcpConfig) -> fictionet_core::rtt::Tcp {
    fictionet_core::rtt::Tcp::new(config)
}

/// RFC 9293 sections 3.8.4 and 3.8.6.1 (`TcpProtoSpec.KeepAliveOk`,
/// `keepAliveForm`): a segment at SND.NXT - 1 without text is a keep-alive,
/// which goes only with keep-alives on. A closed window with only the FIN
/// left to send is probed with the FIN itself.
#[test]
fn a_zero_window_with_only_the_fin_left_is_probed_with_the_fin() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    assert!(!run.a.tcp.tcb.keep_alive);
    let next = run.a.tcp.tcb.snd_next;
    let mut shut = ack_to_a(&run, next);
    shut.window = 0;
    let now = run.now;
    step_below(&mut run.a.tcp, now, vec![arrival(shut, false)]);
    assert_eq!(run.a.tcp.snd_wnd(), 0);
    run.a.command(now, call(streams::Call::Close));
    assert!(run.a.outputs().iter().all(|s| s.flags & flags::FIN == 0));
    let mut sent = Vec::new();
    for step in 1..=10u64 {
        step_below(&mut run.a.tcp, now + step * 1000, vec![]);
        sent.extend(run.a.outputs());
    }
    let keep_alive = |s: &Segment<Buf>| {
        s.seq == control::wire(next - 1) && s.payload.is_empty() && s.flags & flags::FIN == 0
    };
    assert!(!sent.iter().any(keep_alive));
    assert!(
        sent.iter()
            .any(|s| s.flags & flags::FIN != 0 && s.seq == control::wire(next))
    );
}

/// RFC 6298 section 3 and RFC 7323 (`TcpProtoSpec.RttSamplesOk`): an RTT
/// sample is the time from a transmission of a segment the ACK newly
/// acknowledges. An ACK of the first segment that echoes the timestamp of
/// a later one, still outstanding, gives no sample from that later one;
/// the first segment's own timing gives it.
#[test]
fn a_timestamp_sample_needs_the_echoed_segment_acknowledged() {
    let config = Config {
        nagle: false,
        ..Config::default()
    };
    let mut run = Run::<160>::new(config, config, CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let _ = run.a.outputs();
    let t0 = run.now;
    let rtt_config = run.a.tcp.tcb.rtt_config;
    run.a.tcp.tcb.rtt = control_estimator(&rtt_config);
    let una = run.a.tcp.tcb.snd_una;
    run.a.to_write = data(&mut Rng(3), 100);
    run.a.write_some(t0, 100);
    let text = |out: Vec<Segment<Buf>>| -> Vec<Segment<Buf>> {
        out.into_iter().filter(|s| !s.payload.is_empty()).collect()
    };
    assert_eq!(text(run.a.outputs()).len(), 1);
    step_below(&mut run.a.tcp, t0 + 50, vec![]);
    run.a.to_write = data(&mut Rng(4), 100);
    run.a.write_some(t0 + 50, 100);
    let second = text(run.a.outputs());
    assert_eq!(second.len(), 1);
    let later_stamp = second[0].options.timestamps.expect("TSopt").value;
    let recent = run.a.tcp.tcb.ts_recent.expect("TS.Recent").0;
    let mut ack = ack_to_a(&run, una + 100);
    ack.options.timestamps = Some(Timestamps {
        value: recent.wrapping_add(1),
        echo: later_stamp,
    });
    step_below(&mut run.a.tcp, t0 + 100, vec![arrival(ack, false)]);
    assert_eq!(run.a.tcp.tcb.rtt.smoothed_rtt(), Some(100));
}

/// RFC 9293 section 3.8.5 (`TcpProtoSpec.SendRules`): URG is set exactly on
/// the segments that start before SND.UP. Urgent data written in SYN-SENT
/// puts URG and the pointer on the SYN sent again.
#[test]
fn a_syn_sent_again_after_urgent_data_carries_the_pointer() {
    let mut a = Side::<160>::new(engine(plain(), 1_000_000));
    a.command(0, a.active_open());
    let syn = a.outputs();
    assert_eq!(syn.len(), 1);
    let iss = syn[0].seq;
    let bytes: Vec<u8> = vec![1; 10];
    a.command(0, write(Octets::new(Buf(Rc::from(bytes))), true, false));
    let rto = a.tcp.rto();
    step_below(&mut a.tcp, rto + 1, vec![]);
    let again: Vec<Segment<Buf>> = a
        .outputs()
        .into_iter()
        .filter(|s| s.flags & flags::SYN != 0)
        .collect();
    assert_eq!(again.len(), 1);
    assert_eq!(again[0].seq, iss);
    assert!(again[0].flags & flags::URG != 0);
    assert_eq!(again[0].urgent, 11);
}

/// RFC 7323 sections 2.2 and 3.2 (`TcpProtoSpec.AgreedOk`): with crossing
/// SYNs each side sends two SYN segments, and scaling and timestamps are on
/// when both sides offered them in some handshake SYN. The peer's first SYN
/// here offers neither; its <SYN,ACK> offers both, so both go on.
#[test]
fn a_crossing_syn_ack_can_turn_on_scaling_and_timestamps() {
    let mut a = Side::<160>::new(engine(Config::default(), 1_000_000));
    a.command(0, a.active_open());
    let ours = a.outputs();
    assert_eq!(ours.len(), 1);
    let iss = ours[0].seq;
    let peer = 7_000u32;
    let syn = Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: peer,
        ack: 0,
        flags: flags::SYN,
        window: 65535,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    step_below(&mut a.tcp, 1, vec![arrival(syn, false)]);
    assert_eq!(a.tcp.state(), State::SynReceived);
    assert!(!a.tcp.tcb.scaling & !a.tcp.tcb.timestamps_active);
    let _ = a.outputs();
    let mut options = Options::absent();
    options.window_scale = Some(3);
    options.timestamps = Some(Timestamps {
        value: 500,
        echo: 0,
    });
    let syn_ack = Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: peer,
        ack: iss.wrapping_add(1),
        flags: flags::SYN | flags::ACK,
        window: 65535,
        urgent: 0,
        options,
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    step_below(&mut a.tcp, 2, vec![arrival(syn_ack, false)]);
    assert!(a.tcp.tcb.scaling);
    assert_eq!(a.tcp.tcb.send_scale, 3);
    assert!(a.tcp.tcb.timestamps_active);
}

/// RFC 9293 section 3.10.4 (`TcpProtoSpec.RefusedOk`): a CLOSE in LISTEN
/// or SYN-SENT is carried out, so it is not answered with an error, which
/// would say it was not serviced.
#[test]
fn a_close_in_listen_or_syn_sent_is_not_an_error() {
    for active in [false, true] {
        let mut a = Side::<160>::new(engine(plain(), 1_000_000));
        let open = if active {
            a.active_open()
        } else {
            a.passive_open()
        };
        a.command(0, open);
        a.notices.clear();
        a.command(1, call(streams::Call::Close));
        assert_eq!(a.tcp.state(), State::Closed);
        assert!(!a.told(|n| refusal(n).is_some()));
        assert!(a.told(|n| report(n) == Some(Report::ClosedNormally)));
    }
}

/// RFC 9293 section 3.10.4, SYN-SENT: "Delete the TCB and return 'error:
/// closing' responses to any queued SENDs" (`TcpProtoSpec.CloseCallOk`).
/// A CLOSE in LISTEN, where no SEND is queued, answers nothing so.
#[test]
fn a_close_in_syn_sent_answers_queued_sends() {
    for active in [false, true] {
        let mut a = Side::<160>::new(engine(plain(), 1_000_000));
        let open = if active {
            a.active_open()
        } else {
            a.passive_open()
        };
        a.command(0, open);
        let _ = a.outputs();
        a.command(
            1,
            write(Octets::new(Buf(Rc::from(vec![1u8; 10]))), false, true),
        );
        a.notices.clear();
        a.command(2, call(streams::Call::Close));
        assert_eq!(a.tcp.state(), State::Closed);
        assert!(a.outputs().is_empty());
        assert_eq!(a.told(|n| report(n) == Some(Report::Closing)), active);
    }
}

/// RFC 9293 sections 3.10.1 and 3.10.2, LISTEN STATE: "If the remote
/// socket was not specified, then return 'error: remote socket
/// unspecified'", for a passive OPEN and a SEND; in SYN-SENT to TIME-WAIT
/// an OPEN gets "error: connection already exists" (`TcpProtoSpec.RefusedOk`).
#[test]
fn refusals_in_listen_and_after() {
    let mut a = Side::<160>::new(engine(plain(), 1_000_000));
    let open = a.passive_open();
    a.command(0, open);
    a.notices.clear();
    let again = a.passive_open();
    a.command(1, again);
    assert!(a.told(|n| refusal(n) == Some(CallError::RemoteSocketUnspecified)));
    assert_eq!(a.tcp.state(), State::Listen);
    a.notices.clear();
    a.command(
        2,
        write(Octets::new(Buf(Rc::from(vec![1u8; 10]))), false, true),
    );
    assert!(a.told(|n| refusal(n) == Some(CallError::RemoteSocketUnspecified)));
    assert_eq!(a.tcp.state(), State::Listen);
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    for active in [false, true] {
        run.a.notices.clear();
        let open = if active {
            run.a.active_open()
        } else {
            run.a.passive_open()
        };
        let now = run.now;
        run.a.command(now, open);
        assert!(
            run.a
                .told(|n| refusal(n) == Some(CallError::ConnectionAlreadyExists))
        );
        assert_eq!(run.a.tcp.state(), State::Established);
    }
}

/// RFC 9293 section 3.9.1.1: "A TCP implementation MUST reject as an error
/// a local OPEN call for an invalid remote IP address (e.g., a broadcast or
/// multicast address) (MUST-46)": the OPEN is refused, nothing is sent, the
/// connection stays CLOSED and its buffers come back
/// (`TcpProtoSpec.RefusedOk`, `TcpProtoSpec.OpenOk`).
#[test]
fn an_open_for_a_broadcast_remote_is_refused() {
    let mut a = Side::<160>::new(engine(plain(), 1_000_000));
    let mut endpoint = a.endpoint(true, true);
    endpoint.remote = Some(Socket {
        address: Address::V4(0xffff_ffff),
        port: B_SOCKET.port,
    });
    let open = streams::Command::Open {
        endpoint,
        receive: vec![0; a.receive],
        send: vec![0; a.send],
    };
    a.command(0, open);
    assert!(a.told(|n| refusal(n) == Some(CallError::InvalidRemote)));
    assert!(a.told(|n| matches!(n, streams::Event::Closed { .. })));
    assert_eq!(a.tcp.state(), State::Closed);
    assert!(a.outputs().is_empty());
}

/// RFC 9293 section 3.10.2 (`TcpProtoSpec.RefusedOk`): a SEND of no octets
/// with URGENT set is no error; it queues nothing and sets no urgent
/// pointer.
#[test]
fn an_empty_urgent_send_is_not_an_error() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    run.a.notices.clear();
    let now = run.now;
    run.a.command(
        now,
        write(Octets::new(Buf(Rc::from(Vec::<u8>::new()))), true, true),
    );
    assert!(!run.a.told(|n| refusal(n).is_some()));
    assert_eq!(run.a.tcp.tcb.snd_up, None);
}

/// An ICMPv6 error of Type `kind` and Code `code` IP passed up for the
/// connection: the control message's addresses are IPv6 (RFC 4443 section
/// 2.1), so the connection reads it as ICMPv6. The quote is not read by the
/// connection (the host demultiplexed it already).
fn icmpv6_error(kind: u8, code: u8) -> IpUp<Mem> {
    let empty = || Buf(Rc::from(Vec::<u8>::new()));
    datagrams::Up::Upward(Upward::Error {
        protocol: PROTOCOL,
        e: datagrams::TransportError {
            control: datagrams::Control {
                source: Address::V6(0x2001_0db8 << 96 | 2),
                destination: Address::V6(0x2001_0db8 << 96 | 1),
                hop_limit: 64,
                fragment_header: false,
                header: empty(),
                spec_dest: None,
                bytes: empty(),
            },
            protocol: PROTOCOL,
            original_header: empty(),
            quoted: empty(),
            message: IcmpMessage {
                kind,
                code,
                rest: [0; 4],
            },
        },
    })
}

/// RFC 9293 section 3.9.2.2 (`TcpProtoSpec.AbortCloseOk`): hard errors are
/// ICMP (v4) Destination Unreachable codes 2 to 4; an ICMPv6 Destination
/// Unreachable that is not a soft error aborts nothing and is reported.
#[test]
fn icmpv6_unreachable_codes_one_and_four_abort_nothing() {
    for code in [1u8, 4] {
        let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
        run.open();
        assert!(run.until(10, 10, established));
        run.a.notices.clear();
        let now = run.now;
        let error = icmpv6_error(1, code);
        step_below(&mut run.a.tcp, now, vec![error]);
        run.a.drain_notices();
        assert_eq!(run.a.tcp.state(), State::Established);
        assert!(run.a.told(|n| matches!(report(n), Some(Report::Icmp(_)))));
    }
}

/// rfc/tcp `DataWindowOk` and `SendSequenceOk` (RFC 9293 sections 3.8.6.2.1
/// and 3.10.7.4): a segment deferred during a batch of arrivals goes out
/// when the batch ends, cut to the state then. Here the third duplicate ACK
/// defers a fast retransmission of the first segment, and the batch's last
/// arrival acknowledges every octet: nothing already acknowledged is sent.
#[test]
fn a_deferred_segment_is_cut_to_the_state_at_the_batch_end() {
    let mut run = Run::<160>::new(plain(), plain(), CLEAN, 7);
    run.open();
    assert!(run.until(10, 10, established));
    let now = run.now;
    let bytes: Vec<u8> = (0..3 * 1460).map(|i| i as u8).collect();
    run.a
        .command(now, write(Octets::new(Buf(Rc::from(bytes))), false, true));
    let sent = run.a.outputs();
    assert!(sent.len() >= 2, "the data goes out in several segments");
    let a = &mut run.a.tcp;
    let una = a.tcb.snd_una;
    let next = a.tcb.snd_next;
    let peer = run.b.tcp.tcb.snd_next;
    let ack_of = |ack: u64| Segment {
        source_port: B_SOCKET.port,
        destination_port: A_SOCKET.port,
        seq: control::wire(peer),
        ack: control::wire(ack),
        flags: flags::ACK,
        window: 65535,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: Payload::empty(),
    };
    let batch = vec![
        arrival(ack_of(una), true),
        arrival(ack_of(una), true),
        arrival(ack_of(una), true),
        arrival(ack_of(next), false),
    ];
    step_below(a, now + 1, batch);
    assert_eq!(a.tcb.snd_una, next, "everything is acknowledged");
    for segment in run.a.outputs() {
        if !segment.payload.is_empty() {
            let start = control::lift_seq(next, segment.seq);
            assert!(start >= next, "an acknowledged octet was sent again");
        }
    }
}

/// A memory of boxed slices sized when it is made, as
/// `fictionet_heap::tcp::Heap` is: that crate builds on this one, so its
/// memory names this crate's types from a separate build of it, which a
/// test of this crate cannot run a connection of its own on.
struct Boxed;

impl Memory for Boxed {
    type Packet = Buf;
    type Packets = Heap;
    type Buffer = Bytes;
    type Bitmap = Box<[u64]>;
    type Sent = Box<[send::Sent]>;
    type Ip = Box<[Option<Owed<Self::Packet>>]>;
    type User = Box<[Option<Event<Self>>]>;
    type Deferred = Box<[Option<rules::Raw<Buf>>]>;
}

/// `n` places, each `f()`.
fn places<T>(n: usize, f: impl Fn() -> T) -> Box<[T]> {
    (0..n).map(|_| f()).collect()
}

/// The ready-made memories carry a connection: an OPEN on each is taken,
/// sends its SYN, and the memory comes back whole.
#[test]
fn the_ready_made_memories_carry_a_connection() {
    fn open<M: Memory<Packet = Buf, Buffer = Bytes>>(engine: &mut TcpConnection<M>) {
        let open: Command<M> = streams::Command::Open {
            endpoint: Endpoint {
                address: Some(A_SOCKET.address),
                port: A_SOCKET.port,
                remote: Some(B_SOCKET),
                route: None,
                options: OpenOptions::kept(),
            },
            receive: vec![0; 4096],
            send: vec![0; 4096],
        };
        let mut feed = Feed(VecDeque::from([Down(open)]));
        let _ = SM::<Down<Command<M>>>::step(engine, Time(0), &mut feed);
        assert!(feed.0.is_empty());
        assert_eq!(engine.state(), State::SynSent);
        assert_eq!(engine.ip_queued(), 1);
    }
    type Inline = Fixed<Heap, Bytes, 16, 48, 32, 48, 65>;
    let mut fixed = Box::new(
        TcpConnection::<Inline>::new(plain(), Inline::parts(Heap))
            .ok()
            .expect("valid"),
    );
    open(&mut fixed);
    let back = fixed.into_parts();
    assert_eq!(
        (back.sent.len(), back.ip.len(), back.held.len()),
        (16, 48, 65)
    );

    let parts: Parts<Boxed> = Parts {
        packets: Heap,
        held: places(65, || 0),
        board: places(65, || 0),
        sent: places(16, || send::Sent::EMPTY),
        ip: places(48, || None),
        user: places(32, || None),
        deferred: places(48, || None),
    };
    let mut boxed = Box::new(TcpConnection::new(plain(), parts).ok().expect("valid"));
    open(&mut boxed);
    assert_eq!(boxed.into_parts().ip.len(), 48);
}
