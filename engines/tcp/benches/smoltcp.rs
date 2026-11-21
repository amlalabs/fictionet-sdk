//! Fictionet's TCP against smoltcp 0.14.0, per packet, in one binary.
//!
//! Every row puts whole IPv4 packets, both checksums written and checked,
//! on each side. Fictionet reads and writes them with the workspace's IPv4
//! and TCP codecs; smoltcp with its own `Interface` (medium IP, MTU 1500,
//! checksums on). Each endpoint has its own interface, so a smoltcp poll
//! does one endpoint's work only. Both sides: no Nagle, every ACK sent at
//! once, 1460-octet MSS, the application's buffers and the packets taken
//! from the benchmark's pool (`Pooled`), so a warm row allocates nothing
//! (`Bench::steady_state` checks it).
//!
//! - `receive`: one established connection's receiver takes one in-order
//!   data packet, gives its text to the application (one copy into the
//!   application's buffer), and sends one ACK. The data packets are made
//!   before counting, as the peer would send them.
//! - `send`: one established connection's sender takes one application
//!   write of one MSS, sends it as one packet, and takes the ACK for it.
//!   The ACKs are made before counting, as the peer would send them.
//! - `bulk`: 64 KiB written in two 32 KiB writes on one established
//!   connection, each carried until all of it is acknowledged and read.
//!   Both endpoints are counted, and each stack runs its own window and
//!   congestion control. The unit is a data packet the sender put on the
//!   wire; the row's name gives the packets per call.
//! - `many`: as `receive`, for 64-octet packets on one of N established
//!   connections, round robin, in one host: Fictionet's `Tcp`, smoltcp's
//!   `Interface` with N sockets in one `SocketSet`.
//!
//! The instruction table after divan's is the number to compare; divan's
//! own table gives the wall time per call. For a profiler, set
//! `TCP_BENCH_PROFILE` to a number of calls: each row selected then makes
//! that many calls and nothing else (see `profile`).

use std::collections::VecDeque;
use std::hint::black_box;
use std::sync::{Mutex, PoisonError};

use divan::Bencher;
use fictionet_bench_support::{Bench, Pooled};
use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::{Emit, Parse};
use fictionet_core::Address;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::endpoints::One;
use fictionet_core::pool::{FreeList, Id, Slot};
use fictionet_core::{Down, Piece, SM, Source, Stream, Time, Up};
use fictionet_engine_tcp::host::{self, Arenas, Bucket, HostConfig, Ip, Row, Tcp};
use fictionet_engine_tcp::rules::Raw;
use fictionet_engine_tcp::send::{Owed, Sent};
use fictionet_engine_tcp::{
    Arrival, Call, Command, Config, Endpoint, Event, Incoming, IpRequest, IpUp, Memory, Mptcp,
    Notice, OpenOptions, Options, PROTOCOL, Parts, Payload, Report, SackBlock, Segment, SendParams,
    Socket, SocketPair, State, TcpConnection, Upward, flags, piece_of,
};
use fictionet_interface_datagrams as datagrams;
use fictionet_interface_streams::{self as streams, Command as Many, Event as Told};
use fictionet_proto_ip::ip::{Ipv4, PutIpv4, ReadIpv4};
use fictionet_proto_tcp::tcp::Header;
use smoltcp::iface::{Config as InterfaceConfig, Interface, PollResult, SocketHandle, SocketSet};
use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::tcp;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr};

/// A segment as IP hands it up, from `from` to `to`, alone or the last of
/// its batch unless `more`.
fn received<M: Memory<Packet = Buf>>(
    from: End,
    to: End,
    segment: Segment<Buf>,
    more: bool,
) -> IpUp<M> {
    IpUp::<M>::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d: Incoming::<M> {
            options: fictionet_engine_tcp::Options4::NONE,
            source: v4(from.address),
            destination: v4(to.address),
            arrival: Arrival::<M> {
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

fn main() {
    // The `many` rows build hosts of up to 1024 connections in place.
    std::thread::Builder::new()
        .stack_size(1 << 31)
        .spawn(fictionet_bench_support::main)
        .expect("a thread")
        .join()
        .expect("the benchmarks ran");
    println!();
    println!("Packets each stack sent per call, over every call a row made:");
    for note in NOTES.lock().unwrap_or_else(PoisonError::into_inner).iter() {
        println!("  {note}");
    }
}

/// For a profiler: with `TCP_BENCH_PROFILE` set to a number of calls, a
/// row makes that many calls and nothing else (no timing, no counting),
/// its inputs made in batches of 256 (as `Bench::run_with` makes them) before each batch's calls; with
/// `TCP_BENCH_ROW` set too, only the row of that name (as in the
/// instruction table, "receive fictionet 1460") runs. Gives whether the
/// row is done.
fn profile<I, O>(row: &str, mut input: impl FnMut() -> I, mut call: impl FnMut(I) -> O) -> bool {
    let Ok(calls) = std::env::var("TCP_BENCH_PROFILE") else {
        return false;
    };
    if std::env::var("TCP_BENCH_ROW").is_ok_and(|only| only != row) {
        return true;
    }
    let calls: usize = calls
        .parse()
        .expect("TCP_BENCH_PROFILE is a number of calls");
    let mut batch = Vec::with_capacity(256);
    let mut left = calls;
    while left > 0 {
        let take = left.min(256);
        batch.extend((0..take).map(|_| input()));
        for one in batch.drain(..) {
            black_box(call(one));
        }
        left -= take;
    }
    true
}

/// One line per row: the packets its stack sent per call.
static NOTES: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// Notes that row `row` sent `packets` packets over `calls` calls.
fn note(row: &str, calls: u64, packets: u64) {
    #[allow(clippy::cast_precision_loss, reason = "counts stay below 2^52")]
    let per = packets as f64 / calls as f64;
    NOTES
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .push(format!("{row}: {per:.4} ({packets} over {calls} calls)"));
}

const MSS: usize = 1460;
const CAPACITY: usize = 65535;
/// What one `bulk` call writes, in writes of `BULK_WRITE`.
const BULK: usize = 64 * 1024;
const BULK_WRITE: usize = 32 * 1024;
/// The text of one `many` packet, and each connection's buffers there.
const SMALL: usize = 64;
const MANY_CAPACITY: usize = 4096;

/// An IPv4 address and a port.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct End {
    address: [u8; 4],
    port: u16,
}

const CLIENT: End = End {
    address: [10, 0, 0, 1],
    port: 49152,
};
const SERVER: End = End {
    address: [10, 0, 0, 2],
    port: 80,
};

/// The text of byte `i` of a stream.
fn pattern(i: usize) -> u8 {
    ((i * 37 + i / 251) % 256) as u8
}

// ---- the wire, shared by both stacks

/// A packet on the wire, from the benchmark's pool.
type Packet = Pooled;

/// The TCP checksum over `tcp`, its IPv4 pseudo-header in one run.
fn checksum(source: [u8; 4], destination: [u8; 4], tcp: &[u8]) -> u16 {
    let [high, low] = u16::try_from(tcp.len()).expect("a segment").to_be_bytes();
    let [s0, s1, s2, s3] = source;
    let [d0, d1, d2, d3] = destination;
    let mut sum = Internet::new();
    sum.run(&[s0, s1, s2, s3, d0, d1, d2, d3, 0, 6, high, low]);
    sum.run(tcp);
    sum.value()
}

/// The TCP option area of segment `p`, as the workspace codec writes it:
/// its octets in `space`, and how many, padded to a multiple of four.
fn option_area(p: &Segment<Buf>, space: &mut [u8; 40]) -> usize {
    let mut len = 0;
    let mut put = |bytes: &[u8]| {
        space[len..len + bytes.len()].copy_from_slice(bytes);
        len += bytes.len();
    };
    if let Some(mss) = p.options.mss {
        put(&[2, 4]);
        put(&mss.to_be_bytes());
    }
    if let Some(scale) = p.options.window_scale {
        put(&[3, 3, scale]);
    }
    if p.options.sack_permitted {
        put(&[4, 2]);
    }
    if p.options.sack_len > 0 {
        put(&[5, 2 + 8 * p.options.sack_len]);
        for block in &p.options.sack[..usize::from(p.options.sack_len)] {
            put(&block.left.to_be_bytes());
            put(&block.right.to_be_bytes());
        }
    }
    len.next_multiple_of(4)
}

/// Writes the IPv4 and TCP headers of segment `p` from `from` to `to` in
/// front of its text, which `bytes` already holds after them, both
/// checksums set, with the workspace codecs. Options are written in
/// place: no allocation.
fn put_headers(bytes: &mut [u8], p: &Segment<Buf>, options: &[u8], from: End, to: End) {
    let tcp_len = bytes.len() - 20;
    let ip = Ipv4 {
        traffic_class: 0,
        payload_length: u16::try_from(tcp_len).expect("a segment"),
        identification: 0,
        dont_fragment: true,
        more_fragments: false,
        fragment_offset: 0,
        ttl: 64,
        protocol: 6,
        source: from.address,
        destination: to.address,
        options: Span { start: 0, end: 0 },
    };
    assert_eq!(
        PutIpv4::new(ip, &[])
            .expect("a header")
            .emit(&mut bytes[..20]),
        (20, true)
    );
    let h = Header {
        source: from.port,
        destination: to.port,
        sequence: p.seq,
        acknowledgment: p.ack,
        flags: p.flags,
        window: p.window,
        checksum: 0,
        urgent_pointer: p.urgent,
        options: Span {
            start: 0,
            end: options.len(),
        },
    };
    let (_, done) = h.emitter(options).expect("a header").emit(&mut bytes[20..]);
    assert!(done);
    let check = checksum(from.address, to.address, &bytes[20..]);
    bytes[36..38].copy_from_slice(&check.to_be_bytes());
}

/// Segment `p` from `from` to `to` as an IPv4 packet, with text `text`
/// (two pieces when it wraps): a packet of the pool, the text copied in.
#[inline(never)]
fn encode(p: &Segment<Buf>, text: (&[u8], &[u8]), from: End, to: End) -> Packet {
    let mut space = [0u8; 40];
    let area = option_area(p, &mut space);
    let at = 40 + area;
    let (first, second) = text;
    let mut packet = Pooled::take(at + first.len() + second.len());
    let bytes = packet.as_mut();
    bytes[at..at + first.len()].copy_from_slice(first);
    bytes[at + first.len()..].copy_from_slice(second);
    put_headers(bytes, p, &space[..area], from, to);
    packet
}

/// Segment `p` from `from` to `to` as an IPv4 packet: the packet the
/// engine wrote its text into, the headers written in front of the text
/// where the engine left room for them, when it left exactly that room;
/// else a packet with the text copied in (`encode`).
#[inline(never)]
fn frame(p: Segment<Buf>, from: End, to: End) -> Packet {
    let mut space = [0u8; 40];
    let area = option_area(&p, &mut space);
    let at = 40 + area;
    let fits = match &p.payload {
        Payload::Range(piece) => {
            (piece.start() == at) & (piece.buffer().as_ref().len() == at + piece.len())
        }
        _ => false,
    };
    if !fits {
        return encode(&p, (p.payload.bytes(), &[]), from, to);
    }
    let header = Segment {
        payload: Payload::Empty,
        ..p
    };
    let Payload::Range(piece) = p.payload else {
        unreachable!("a range fits")
    };
    let Buf(mut packet) = piece.into_buffer();
    put_headers(packet.as_mut(), &header, &space[..area], from, to);
    packet
}

fn parsed<P: Parse>(mut parser: P, bytes: &[u8]) -> P::Out
where
    P::Error: std::fmt::Debug,
{
    parser.step(Time(0), &mut Piece::new(bytes));
    parser
        .next()
        .expect("a complete header")
        .expect("a valid header")
        .found()
}

/// An IPv4 packet read and checked with the workspace codecs, as IP hands
/// it to TCP: the segment, its text a view of the packet (no copy), and
/// its two ends.
#[inline(never)]
fn decode(packet: Packet) -> (Segment<Buf>, End, End) {
    let ip = parsed(ReadIpv4::new(), &packet);
    assert_eq!(ip.protocol, 6);
    assert_eq!(
        checksum(ip.source, ip.destination, &packet[20..]),
        0,
        "TCP checksum"
    );
    let h = parsed(Header::parser(), &packet[20..]);
    let mut options = Options::absent();
    let mut at = 40;
    let end = 20 + h.options.end;
    while at < end {
        let kind = packet[at];
        if kind == 0 {
            break;
        }
        if kind == 1 {
            at += 1;
            continue;
        }
        let len = usize::from(packet[at + 1]);
        let be32 = |from: usize| {
            u32::from_be_bytes(packet[from..from + 4].try_into().expect("four octets"))
        };
        match kind {
            2 => options.mss = Some(u16::from_be_bytes([packet[at + 2], packet[at + 3]])),
            3 => options.window_scale = Some(packet[at + 2]),
            4 => options.sack_permitted = true,
            5 => {
                options.sack_len = u8::try_from((len - 2) / 8).expect("at most four blocks");
                for i in 0..usize::from(options.sack_len) {
                    let start = at + 2 + 8 * i;
                    options.sack[i] = SackBlock {
                        left: be32(start),
                        right: be32(start + 4),
                    };
                }
            }
            _ => panic!("unexpected TCP option {kind}"),
        }
        at += len;
    }
    let from = End {
        address: ip.source,
        port: h.source,
    };
    let to = End {
        address: ip.destination,
        port: h.destination,
    };
    let total = usize::from(ip.payload_length) + 20;
    let payload = if end == packet.len() {
        Payload::empty()
    } else {
        Payload::one(piece_of(Buf(packet), end, total))
    };
    let segment = Segment {
        source_port: h.source,
        destination_port: h.destination,
        seq: h.sequence,
        ack: h.acknowledgment,
        flags: h.flags,
        window: h.window,
        urgent: h.urgent_pointer,
        options,
        mptcp: Mptcp::empty(),
        payload,
    };
    (segment, from, to)
}

/// The application copies `bytes` into its buffer at `at`, wrapping round.
fn copy_in(app: &mut [u8], at: &mut usize, mut bytes: &[u8]) {
    while !bytes.is_empty() {
        let from = *at % app.len();
        let n = bytes.len().min(app.len() - from);
        app[from..from + n].copy_from_slice(&bytes[..n]);
        *at += n;
        bytes = &bytes[n..];
    }
}

/// What the benchmark reads off a packet, outside counting.
#[derive(Clone, Copy, Debug)]
struct Seen {
    from: u16,
    seq: u32,
    flags: u8,
    text: usize,
}

fn seen(p: &[u8]) -> Seen {
    let header = usize::from(p[32] >> 4) * 4;
    Seen {
        from: u16::from_be_bytes([p[20], p[21]]),
        seq: u32::from_be_bytes([p[24], p[25], p[26], p[27]]),
        flags: p[33],
        text: p.len() - 20 - header,
    }
}

/// A packet from the peer, made before counting: `text` octets at `seq`,
/// acknowledging `ack`, with a 65535-octet window.
fn craft(from: End, to: End, seq: u32, ack: u32, text: &[u8]) -> Packet {
    let payload = if text.is_empty() {
        Payload::empty()
    } else {
        Payload::one(Piece::new(Buf(Pooled::copy_of(text))))
    };
    let segment = Segment {
        source_port: from.port,
        destination_port: to.port,
        seq,
        ack,
        flags: flags::ACK,
        window: u16::MAX,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload,
    };
    let text = (segment.payload.bytes(), &[][..]);
    encode(&segment, text, from, to)
}

/// The sequence numbers each end sends next, from the handshake's SYNs.
#[derive(Clone, Copy, Default, Debug)]
struct Next {
    client: u32,
    server: u32,
}

impl Next {
    fn watch(&mut self, packet: &[u8], client_port: u16) {
        let s = seen(packet);
        if s.flags & flags::SYN != 0 {
            let next = s.seq.wrapping_add(1);
            if s.from == client_port {
                self.client = next;
            } else {
                self.server = next;
            }
        }
    }
}

// ---- Fictionet: one connection

/// Fictionet's buffers: a packet's text is a view of the packet, and an
/// application's write is copied into one, both from the pool.
#[derive(Clone)]
struct Buf(Pooled);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        self.0.as_mut()
    }
}

impl fictionet_core::pool::Packet for Buf {
    fn part(self, start: usize, end: usize) -> Option<Self> {
        if (start > end) | (end > self.0.as_ref().len()) {
            return None;
        }
        let mut part = Pooled::take(end - start);
        part.as_mut().copy_from_slice(&self.0.as_ref()[start..end]);
        Some(Buf(part))
    }
}

/// Fictionet's packet pool: buffers from the benchmark's pool.
struct Pool;

impl fictionet_core::pool::Packets for Pool {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf(Pooled::take(len)))
    }
}

/// The receive and send buffers an open hands over, and the bitmap words.
type Bytes = Box<[u8]>;
type Words = Box<[u64]>;

/// One connection's memory: boxed bitmaps, and `SENT` retransmission
/// entries, `IPQ` requests for IP, `USERQ` notices and `DEFER` deferred
/// segments inline.
struct Mem<const SENT: usize, const IPQ: usize, const USERQ: usize, const DEFER: usize>;

impl<const SENT: usize, const IPQ: usize, const USERQ: usize, const DEFER: usize> Memory
    for Mem<SENT, IPQ, USERQ, DEFER>
{
    type Packet = Buf;
    type Packets = Pool;
    type Buffer = Bytes;
    type Bitmap = Words;
    type Sent = [Sent; SENT];
    type Ip = [Option<Owed<Self::Packet>>; IPQ];
    type User = [Option<Event<Self>>; USERQ];
    type Deferred = [Option<Raw<Buf>>; DEFER];
}

/// One connection's memory with bitmaps of `held` and `board` words.
fn parts<const SENT: usize, const IPQ: usize, const USERQ: usize, const DEFER: usize>(
    held: usize,
    board: usize,
) -> Parts<Mem<SENT, IPQ, USERQ, DEFER>> {
    Parts {
        packets: Pool,
        held: vec![0u64; held].into_boxed_slice(),
        board: vec![0u64; board].into_boxed_slice(),
        sent: [Sent::EMPTY; SENT],
        ip: core::array::from_fn(|_| None),
        user: core::array::from_fn(|_| None),
        deferred: core::array::from_fn(|_| None),
    }
}

/// One connection's memory, as the one-connection rows have it.
type ConnMem = Mem<256, 128, 64, 128>;

type Engine = TcpConnection<ConnMem>;

/// A buffer of `CAPACITY` octets for an open (made in setup).
fn buffer() -> Bytes {
    vec![0u8; CAPACITY].into_boxed_slice()
}

struct Feed<T>(Option<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
}

/// The inputs of one step, taken in order.
struct Drain<'a, T>(&'a mut VecDeque<T>);

impl<T> Source<T> for Drain<'_, T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

/// One Fictionet endpoint: its engine, its ends, the packets it was sent,
/// and its application's buffer.
struct OurEnd {
    engine: Box<Engine>,
    me: End,
    peer: End,
    /// Packets for this end, not yet taken.
    inbox: VecDeque<Packet>,
    /// The arrivals of one step (allocated in setup).
    batch: VecDeque<Up<IpUp<ConnMem>>>,
    app: Box<[u8]>,
    /// Octets the application has been given since it last looked.
    delivered: usize,
}

impl OurEnd {
    fn new(me: End, peer: End, iss: u32) -> Self {
        let config = Config {
            nagle: false,
            timestamps_enabled: false,
            offered_scale: 0,
            ecn_enabled: false,
            ack_mitigation: true,
            ack_delay: None,
            ..Config::default()
        };
        Self {
            engine: Box::new(
                Engine::new(
                    Config {
                        iss_offset: iss,
                        ..config
                    },
                    parts(1024, 1040),
                )
                .ok()
                .expect("a valid config"),
            ),
            me,
            peer,
            inbox: VecDeque::with_capacity(128),
            batch: VecDeque::with_capacity(128),
            app: vec![0; BULK].into_boxed_slice(),
            delivered: 0,
        }
    }

    fn command(&mut self, now: u64, command: Command<ConnMem>, wire: &mut VecDeque<Packet>) {
        let mut feed = Feed(Some(Down(command)));
        SM::<Down<Command<ConnMem>>>::step(&mut *self.engine, Time(now), &mut feed);
        assert!(feed.0.is_none(), "the engine took the command");
        self.outputs(wire);
    }

    fn write(&mut self, now: u64, bytes: &[u8], wire: &mut VecDeque<Packet>) {
        let data = Octets::new(Buf(Pooled::copy_of(bytes)));
        let urgent = false;
        self.command(
            now,
            Command::<ConnMem>::Stream {
                slot: (),
                call: Call::<ConnMem>::Send {
                    data,
                    params: SendParams::flags(urgent, true),
                },
            },
            wire,
        );
    }

    /// Takes every packet in the inbox in one step, each but the last
    /// marked `more`, then steps again while the engine has work now.
    #[inline(never)]
    fn poll(&mut self, now: u64, wire: &mut VecDeque<Packet>) {
        while let Some(packet) = self.inbox.pop_front() {
            let (segment, from, to) = decode(packet);
            debug_assert_eq!((from, to), (self.peer, self.me));
            let more = !self.inbox.is_empty();
            self.batch
                .push_back(Up(received::<ConnMem>(from, to, segment, more)));
        }
        if !self.batch.is_empty() {
            let mut feed = Drain(&mut self.batch);
            SM::<Up<IpUp<ConnMem>>>::step(&mut *self.engine, Time(now), &mut feed);
            assert!(self.batch.is_empty(), "the engine took every arrival");
            self.outputs(wire);
        }
        let mut empty = Feed(None::<Up<IpUp<ConnMem>>>);
        for _ in 0..64 {
            if self.engine.wake_at() != Some(Time(0)) {
                return;
            }
            SM::<Up<IpUp<ConnMem>>>::step(&mut *self.engine, Time(now), &mut empty);
            self.outputs(wire);
        }
        panic!("the engine kept asking for a step now");
    }

    /// Everything the engine has: the ready text, read where it lies into
    /// the application's buffer and consumed (`readable`, then
    /// a RECEIVE), then packets onto `wire`, each request pulled and
    /// framed in the packet its text was written into (`frame`).
    fn outputs(&mut self, wire: &mut VecDeque<Packet>) {
        let ready = self.engine.ready();
        if ready > 0 {
            let (first, second) = self.engine.readable();
            copy_in(&mut self.app, &mut self.delivered, first);
            copy_in(&mut self.app, &mut self.delivered, second);
            let now = self.engine.now();
            let mut feed = Feed(Some(Down(Command::<ConnMem>::Stream {
                slot: (),
                call: Call::<ConnMem>::Receive { count: ready },
            })));
            SM::<Down<Command<ConnMem>>>::step(&mut *self.engine, Time(now), &mut feed);
            assert!(feed.0.is_none(), "the engine took the command");
        }
        while let Some(Down(output)) = Source::<Down<IpRequest<ConnMem>>>::next(&mut *self.engine) {
            if let datagrams::Request::Send(send) = output {
                wire.push_back(frame(send.payload.segment, self.me, self.peer));
            }
        }
        while let Some(Up(event)) = Source::<Up<Event<ConnMem>>>::next(&mut *self.engine) {
            match event {
                streams::Event::Stream {
                    notice: Notice::Refused(error),
                    ..
                } => panic!("TCP error: {error:?}"),
                streams::Event::Stream {
                    notice: Notice::Report(Report::Aborted),
                    ..
                } => panic!("TCP error: aborted"),
                _ => {}
            }
        }
    }

    fn sending(&self) -> bool {
        self.engine.in_flight() + self.engine.unsent() != 0
    }
}

// ---- smoltcp: one connection

/// One smoltcp interface's device: the packets sent to it, and where its
/// own go. Each packet comes from the benchmark's pool.
struct Port {
    inbox: VecDeque<Packet>,
    wire: VecDeque<Packet>,
}

struct Receive(Packet);

impl RxToken for Receive {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

struct Transmit<'a>(&'a mut VecDeque<Packet>);

impl TxToken for Transmit<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = Pooled::take(len);
        let out = f(packet.as_mut());
        self.0.push_back(packet);
        out
    }
}

impl Device for Port {
    type RxToken<'a> = Receive;
    type TxToken<'a> = Transmit<'a>;
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
    fn receive(&mut self, _: Instant) -> Option<(Receive, Transmit<'_>)> {
        let packet = self.inbox.pop_front()?;
        Some((Receive(packet), Transmit(&mut self.wire)))
    }
    fn transmit(&mut self, _: Instant) -> Option<Transmit<'_>> {
        Some(Transmit(&mut self.wire))
    }
}

/// One smoltcp endpoint: an interface, its device and its sockets.
struct SmolEnd {
    iface: Interface,
    port: Port,
    sockets: SocketSet<'static>,
    handles: Vec<SocketHandle>,
    app: Box<[u8]>,
    delivered: usize,
}

impl SmolEnd {
    fn new(me: End, seed: u64) -> Self {
        let mut port = Port {
            inbox: VecDeque::with_capacity(128),
            wire: VecDeque::with_capacity(128),
        };
        let mut config = InterfaceConfig::new(HardwareAddress::Ip);
        config.random_seed = seed;
        let mut iface = Interface::new(config, &mut port, Instant::from_millis(0));
        let [a, b, c, d] = me.address;
        iface.update_ip_addrs(|addresses| {
            addresses
                .push(IpCidr::new(IpAddress::v4(a, b, c, d), 24))
                .expect("an address");
        });
        Self {
            iface,
            port,
            sockets: SocketSet::new(Vec::new()),
            handles: Vec::new(),
            app: vec![0; BULK].into_boxed_slice(),
            delivered: 0,
        }
    }

    fn socket(capacity: usize) -> tcp::Socket<'static> {
        let mut s = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; capacity]),
            tcp::SocketBuffer::new(vec![0; capacity]),
        );
        s.set_nagle_enabled(false);
        s.set_ack_delay(None);
        s
    }

    /// One poll: every waiting packet in, then what the sockets send.
    #[inline(never)]
    fn poll(&mut self, now: u64) -> bool {
        let now = Instant::from_millis(i64::try_from(now).expect("a time"));
        self.iface.poll(now, &mut self.port, &mut self.sockets) != PollResult::None
    }

    /// The application reads everything socket `at` holds.
    fn read(&mut self, at: usize) {
        let s = self.sockets.get_mut::<tcp::Socket<'_>>(self.handles[at]);
        while s.can_recv() {
            let from = self.delivered % self.app.len();
            let n = s
                .recv_slice(&mut self.app[from..])
                .expect("a readable socket");
            self.delivered += n;
        }
    }

    fn write(&mut self, at: usize, bytes: &[u8]) {
        let s = self.sockets.get_mut::<tcp::Socket<'_>>(self.handles[at]);
        assert_eq!(s.send_slice(bytes).expect("a writable socket"), bytes.len());
    }

    fn sending(&self) -> bool {
        self.sockets
            .get::<tcp::Socket<'_>>(self.handles[0])
            .send_queue()
            != 0
    }

    fn established(&self, at: usize) -> bool {
        self.sockets
            .get::<tcp::Socket<'_>>(self.handles[at])
            .state()
            == tcp::State::Established
    }
}

// ---- one established connection, on either stack

/// One established connection: a client and a server end with the wire
/// between them.
trait Pair: Sized {
    const NAME: &'static str;
    /// A connection, established, with the sequence numbers each end
    /// sends next.
    fn new() -> (Self, Next);
    /// The client's application writes `bytes`.
    fn write(&mut self, now: u64, bytes: &[u8]);
    /// The client takes what waits for it and sends.
    fn client(&mut self, now: u64);
    /// The server takes what waits for it, sends, and its application
    /// reads.
    fn server(&mut self, now: u64);
    /// Packets for the server.
    fn to_server(&mut self) -> &mut VecDeque<Packet>;
    /// Packets for the client.
    fn to_client(&mut self) -> &mut VecDeque<Packet>;
    /// The packets the client sent, not yet moved.
    fn client_sent(&mut self) -> &mut VecDeque<Packet>;
    /// The packets the server sent, not yet moved.
    fn server_sent(&mut self) -> &mut VecDeque<Packet>;
    /// Whether the client has data unsent or unacknowledged.
    fn sending(&self) -> bool;
    /// The octets the server's application has read, and its buffer.
    fn delivered(&self) -> (usize, &[u8]);
}

/// Fictionet's pair. Each end's packets go straight to the other's inbox.
struct Ours {
    client: OurEnd,
    server: OurEnd,
    client_sent: VecDeque<Packet>,
    server_sent: VecDeque<Packet>,
}

impl Pair for Ours {
    const NAME: &'static str = "fictionet";
    fn new() -> (Self, Next) {
        let mut p = Self {
            client: OurEnd::new(CLIENT, SERVER, 1000),
            server: OurEnd::new(SERVER, CLIENT, 2_000_000),
            client_sent: VecDeque::with_capacity(128),
            server_sent: VecDeque::with_capacity(128),
        };
        let passive = Command::<ConnMem>::Listen {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: None,
                port: SERVER.port,
                remote: None,
                route: None,
                options: OpenOptions::kept(),
            },
            receive: buffer(),
            send: buffer(),
        };
        p.server.command(0, passive, &mut p.server_sent);
        let active = Command::<ConnMem>::Open {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: Some(v4(CLIENT.address)),
                port: CLIENT.port,
                remote: Some(Socket {
                    address: v4(SERVER.address),
                    port: SERVER.port,
                }),
                route: None,
                options: OpenOptions::kept(),
            },
            receive: buffer(),
            send: buffer(),
        };
        p.client.command(0, active, &mut p.client_sent);
        let next = handshake(&mut p, |p| {
            p.client.engine.state() == State::Established
                && p.server.engine.state() == State::Established
        });
        (p, next)
    }
    fn write(&mut self, now: u64, bytes: &[u8]) {
        self.client.write(now, bytes, &mut self.client_sent);
    }
    fn client(&mut self, now: u64) {
        self.client.poll(now, &mut self.client_sent);
    }
    fn server(&mut self, now: u64) {
        self.server.poll(now, &mut self.server_sent);
    }
    fn to_server(&mut self) -> &mut VecDeque<Packet> {
        &mut self.server.inbox
    }
    fn to_client(&mut self) -> &mut VecDeque<Packet> {
        &mut self.client.inbox
    }
    fn client_sent(&mut self) -> &mut VecDeque<Packet> {
        &mut self.client_sent
    }
    fn server_sent(&mut self) -> &mut VecDeque<Packet> {
        &mut self.server_sent
    }
    fn sending(&self) -> bool {
        self.client.sending()
    }
    fn delivered(&self) -> (usize, &[u8]) {
        (self.server.delivered, &self.server.app)
    }
}

/// smoltcp's pair: two interfaces, one socket each.
struct Smol {
    client: SmolEnd,
    server: SmolEnd,
}

impl Pair for Smol {
    const NAME: &'static str = "smoltcp";
    fn new() -> (Self, Next) {
        let mut client = SmolEnd::new(CLIENT, 1);
        let mut server = SmolEnd::new(SERVER, 2);
        let mut s = SmolEnd::socket(CAPACITY);
        s.listen(SERVER.port).expect("listen");
        server.handles.push(server.sockets.add(s));
        let mut c = SmolEnd::socket(CAPACITY);
        let [a, b, cc, d] = SERVER.address;
        c.connect(
            client.iface.context(),
            (IpAddress::v4(a, b, cc, d), SERVER.port),
            CLIENT.port,
        )
        .expect("connect");
        client.handles.push(client.sockets.add(c));
        let mut p = Self { client, server };
        let next = handshake(&mut p, |p| {
            p.client.established(0) && p.server.established(0)
        });
        (p, next)
    }
    fn write(&mut self, _: u64, bytes: &[u8]) {
        self.client.write(0, bytes);
    }
    fn client(&mut self, now: u64) {
        self.client.poll(now);
    }
    fn server(&mut self, now: u64) {
        self.server.poll(now);
        self.server.read(0);
    }
    fn to_server(&mut self) -> &mut VecDeque<Packet> {
        &mut self.server.port.inbox
    }
    fn to_client(&mut self) -> &mut VecDeque<Packet> {
        &mut self.client.port.inbox
    }
    fn client_sent(&mut self) -> &mut VecDeque<Packet> {
        &mut self.client.port.wire
    }
    fn server_sent(&mut self) -> &mut VecDeque<Packet> {
        &mut self.server.port.wire
    }
    fn sending(&self) -> bool {
        self.client.sending()
    }
    fn delivered(&self) -> (usize, &[u8]) {
        (self.server.delivered, &self.server.app)
    }
}

/// Moves what each end sent to the other; gives how many packets moved
/// and how many of the client's carried text.
fn carry<P: Pair>(p: &mut P) -> (usize, usize) {
    let mut moved = 0;
    let mut data = 0;
    while let Some(packet) = p.client_sent().pop_front() {
        if seen(&packet).text > 0 {
            data += 1;
        }
        p.to_server().push_back(packet);
        moved += 1;
    }
    while let Some(packet) = p.server_sent().pop_front() {
        p.to_client().push_back(packet);
        moved += 1;
    }
    (moved, data)
}

fn handshake<P: Pair>(p: &mut P, done: impl Fn(&P) -> bool) -> Next {
    let mut next = Next::default();
    for now in 0..100 {
        for packet in p.client_sent().iter() {
            next.watch(packet, CLIENT.port);
        }
        for packet in p.server_sent().iter() {
            next.watch(packet, CLIENT.port);
        }
        carry(p);
        p.server(now);
        p.client(now);
        if done(p) && p.client_sent().is_empty() && p.server_sent().is_empty() {
            return next;
        }
    }
    panic!("{}: the handshake did not finish", P::NAME);
}

// ---- receive

/// The server takes one data packet, its application reads the text, and
/// it sends what it sends (an ACK). Gives the octets read; adds the
/// packets sent to `sent`.
#[inline(never)]
fn receive_one<P: Pair>(p: &mut P, now: &mut u64, sent: &mut u64, packet: Packet) -> usize {
    *now += 1;
    p.to_server().push_back(packet);
    let before = p.delivered().0;
    p.server(*now);
    let acks = p.server_sent();
    *sent += acks.len() as u64;
    acks.clear();
    p.delivered().0 - before
}

fn receive<P: Pair>(bencher: Bencher<'_, '_>, size: usize) {
    let (mut p, next) = P::new();
    let text: Vec<u8> = (0..size).map(pattern).collect();
    let mut seq = next.client;
    let mut input = || {
        let packet = craft(CLIENT, SERVER, seq, next.server, &text);
        seq = seq.wrapping_add(size as u32);
        packet
    };
    let mut now = 0;
    let mut sent = 0;
    // Check the work once before counting it.
    assert_eq!(receive_one(&mut p, &mut now, &mut sent, input()), size);
    assert_eq!(&p.delivered().1[..size], text.as_slice());
    assert!(sent >= 1, "an ACK for the data");
    sent = 0;
    let row = format!("receive {} {size}", P::NAME);
    let mut call = |packet| {
        let got = receive_one(&mut p, &mut now, &mut sent, packet);
        assert_eq!(got, size);
        got
    };
    if profile(&row, &mut input, &mut call) {
        return;
    }
    let calls = Bench::new(bencher)
        .case(&row)
        .items(1)
        .steady_state()
        .run_with(&mut input, &mut call);
    assert_eq!(p.delivered().0, size * (calls as usize + 1));
    note(&row, calls, sent);
}

#[divan::bench(args = [64, MSS])]
fn receive_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    receive::<Ours>(bencher, size);
}

#[divan::bench(args = [64, MSS])]
fn receive_smoltcp(bencher: Bencher<'_, '_>, size: usize) {
    receive::<Smol>(bencher, size);
}

// ---- send

/// The client's application writes `text`, the client sends it, then
/// takes the ACK for it. Gives the octets sent; adds the packets sent to
/// `sent`.
#[inline(never)]
fn send_one<P: Pair>(p: &mut P, now: &mut u64, sent: &mut u64, text: &[u8], ack: Packet) -> usize {
    *now += 1;
    p.write(*now, text);
    p.client(*now);
    p.to_client().push_back(ack);
    p.client(*now);
    let out = p.client_sent();
    let mut octets = 0;
    for packet in out.iter() {
        octets += seen(packet).text;
    }
    *sent += out.len() as u64;
    out.clear();
    octets
}

fn send<P: Pair>(bencher: Bencher<'_, '_>) {
    let (mut p, next) = P::new();
    let text: Vec<u8> = (0..MSS).map(pattern).collect();
    let mut acked = next.client;
    let mut input = || {
        acked = acked.wrapping_add(MSS as u32);
        craft(SERVER, CLIENT, next.server, acked, &[])
    };
    let mut now = 0;
    let mut sent = 0;
    assert_eq!(send_one(&mut p, &mut now, &mut sent, &text, input()), MSS);
    assert!(sent >= 1, "the write sent");
    assert!(!p.sending(), "the ACK covered the write");
    sent = 0;
    let row = format!("send {} {MSS}", P::NAME);
    let mut call = |ack| {
        let got = send_one(&mut p, &mut now, &mut sent, &text, ack);
        assert_eq!(got, MSS);
        got
    };
    if profile(&row, &mut input, &mut call) {
        return;
    }
    let calls = Bench::new(bencher)
        .case(&row)
        .items(1)
        .steady_state()
        .run_with(&mut input, &mut call);
    assert!(!p.sending(), "every write acknowledged");
    note(&row, calls, sent);
}

#[divan::bench]
fn send_fictionet(bencher: Bencher<'_, '_>) {
    send::<Ours>(bencher);
}

#[divan::bench]
fn send_smoltcp(bencher: Bencher<'_, '_>) {
    send::<Smol>(bencher);
}

// ---- bulk

/// `BULK` octets from the client to the server's application, in writes
/// of `BULK_WRITE`, each carried until it is all acknowledged and read.
/// Gives the data packets the client sent and the packets both sent.
#[inline(never)]
fn bulk_one<P: Pair>(p: &mut P, now: &mut u64, text: &[u8]) -> (usize, usize) {
    let mut data = 0;
    let mut all = 0;
    for write in text.chunks(BULK_WRITE) {
        p.write(*now, write);
        for _ in 0..10_000 {
            *now += 1;
            p.client(*now);
            let (moved, sent) = carry(p);
            data += sent;
            all += moved;
            p.server(*now);
            let (moved, _) = carry(p);
            all += moved;
            if moved == 0 && p.to_server().is_empty() && !p.sending() {
                break;
            }
        }
        assert!(!p.sending(), "{}: the write was not acknowledged", P::NAME);
    }
    (data, all)
}

fn bulk<P: Pair>(bencher: Bencher<'_, '_>) {
    let (mut p, _) = P::new();
    let text: Vec<u8> = (0..BULK).map(pattern).collect();
    let mut now = 0;
    // Warm: the congestion window opens on the first transfers.
    for _ in 0..8 {
        bulk_one(&mut p, &mut now, &text);
    }
    let before = p.delivered().0;
    let (packets, _) = bulk_one(&mut p, &mut now, &text);
    assert_eq!(p.delivered().0 - before, BULK);
    assert_eq!(p.delivered().1, text.as_slice(), "every octet delivered");
    let (mut fewest, mut most, mut all) = (usize::MAX, 0, 0);
    let row = format!("bulk {} {packets} data packets", P::NAME);
    let mut call = || {
        let (data, both) = bulk_one(&mut p, &mut now, &text);
        fewest = fewest.min(data);
        most = most.max(data);
        all += both;
        data
    };
    if profile(&row, || (), |()| call()) {
        return;
    }
    let calls = Bench::new(bencher)
        .case(&row)
        .items(packets)
        .steady_state()
        .run(&mut call);
    assert_eq!(
        (fewest, most),
        (packets, packets),
        "{}: the data packets per call changed",
        P::NAME
    );
    note(&format!("{row}, both ways"), calls, all as u64);
}

#[divan::bench]
fn bulk_fictionet(bencher: Bencher<'_, '_>) {
    bulk::<Ours>(bencher);
}

#[divan::bench]
fn bulk_smoltcp(bencher: Bencher<'_, '_>) {
    bulk::<Smol>(bencher);
}

// ---- many: Fictionet's host

const fn v4(a: [u8; 4]) -> Address {
    Address::V4(u32::from_be_bytes(a))
}

struct Net(Address);

impl Ip for Net {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        address.same(&self.0)
    }
    fn source(&self, _: &Address, _: u8) -> Option<Address> {
        Some(self.0)
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
    }
}

/// A receive and a send buffer for one open.
fn buffers() -> (Bytes, Bytes) {
    let one = || vec![0u8; MANY_CAPACITY].into_boxed_slice();
    (one(), one())
}

/// A host's connection memory.
type HostMem = Mem<16, 48, 32, 48>;

type HostConn = TcpConnection<HostMem>;

impl fictionet_engine_tcp::host::Memory for HostMem {
    type Handle = Id;
    type Rows = FreeList<Row<HostConn, Id>, Box<[Slot<Row<HostConn, Id>>]>>;
    type Buckets = Box<[Bucket<Id>]>;
    type Spare = Box<[Option<Parts<HostMem>>]>;
}

/// A host; its records' room is set where its memory is made (`host`).
type Host = Tcp<Net, HostMem>;

fn end_of(address: Address, port: u16) -> End {
    let Address::V4(a) = address else {
        panic!("the hosts are IPv4");
    };
    End {
        address: a.to_be_bytes(),
        port,
    }
}

fn host<const M: usize, const H: usize>(address: [u8; 4], seed: u8) -> Box<Host> {
    let settings = Config {
        nagle: false,
        timestamps_enabled: false,
        sack_enabled: false,
        ecn_enabled: false,
        scale_enabled: false,
        ack_mitigation: true,
        ack_delay: None,
        ..Config::default()
    };
    let config = HostConfig {
        ephemeral_low: 10000,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
    };
    let mut entropy = Stream::new([seed; 32]);
    let slots: Vec<Slot<Row<HostConn, Id>>> = (0..M).map(|_| Slot::empty()).collect();
    let words = MANY_CAPACITY.div_ceil(64);
    let board = (MANY_CAPACITY + 2).div_ceil(64);
    let memory = Arenas {
        rows: FreeList::new(slots.into_boxed_slice()),
        buckets: vec![Bucket::empty(); H].into_boxed_slice(),
        spare: (0..M).map(|_| Some(parts(words, board))).collect(),
    };
    Box::new(
        Tcp::new(config, Net(v4(address)), settings, memory, &mut entropy).expect("a valid host"),
    )
}

/// Gives `h` an OPEN and takes its answer: the slot it made.
fn host_open(h: &mut Host, c: host::Command<HostMem>) -> Id {
    let mut one = One(Some(c));
    let _ = SM::<host::Command<HostMem>>::step(h, Time(0), &mut one);
    match Source::<host::Event<HostMem>>::next(h) {
        Some(Told::Named { slot }) => slot,
        _ => panic!("an OPEN refused"),
    }
}

/// What an OPEN names, the host choosing the rest.
const fn endpoint(port: u16, remote: Option<Socket>) -> Endpoint {
    Endpoint {
        remote_broadcast: false,
        address: None,
        port,
        remote,
        route: None,
        options: OpenOptions::kept(),
    }
}

/// The wire into a host: each packet read as IP hands it over.
struct Decoding<'a>(&'a mut VecDeque<Packet>);

impl Source<IpUp<HostMem>> for Decoding<'_> {
    fn next(&mut self) -> Option<IpUp<HostMem>> {
        let (segment, from, to) = decode(self.0.pop_front()?);
        Some(received::<HostMem>(from, to, segment, false))
    }
}

/// Everything `h` has for IP, as packets onto `wire`, each request built
/// when it is pulled, its text in its own packet.
fn host_drain(h: &mut Host, wire: &mut VecDeque<Packet>) {
    while let Some(sent) = Source::<IpRequest<HostMem>>::next(h) {
        if let datagrams::Request::Send(send) = sent {
            let from = end_of(send.source, send.payload.segment.source_port);
            let to = end_of(send.destination, send.payload.segment.destination_port);
            wire.push_back(frame(send.payload.segment, from, to));
        }
    }
}

/// One connection of a `many` row: the client's end, and the sequence
/// numbers each end sends next.
#[derive(Clone, Copy)]
struct Conn {
    client: End,
    next: Next,
}

/// The connections' ends and next sequence numbers, from the handshake's
/// packets.
fn conns(ports: &[u16], packets: &[Packet]) -> Vec<Conn> {
    ports
        .iter()
        .map(|&port| {
            let mut next = Next::default();
            for packet in packets {
                let p = &packet[..];
                let to = u16::from_be_bytes([p[22], p[23]]);
                if seen(p).from == port || to == port {
                    next.watch(p, port);
                }
            }
            Conn {
                client: End {
                    address: CLIENT.address,
                    port,
                },
                next,
            }
        })
        .collect()
}

/// A server host with `M` established connections, its client gone.
struct OurMany<const M: usize, const H: usize> {
    server: Box<Host>,
    /// The server's record of each connection.
    slots: Vec<Id>,
    conns: Vec<Conn>,
    inbox: VecDeque<Packet>,
    sent: VecDeque<Packet>,
    app: Box<[u8]>,
    delivered: usize,
}

impl<const M: usize, const H: usize> OurMany<M, H> {
    fn new() -> Self {
        let mut client = host::<M, H>(CLIENT.address, 1);
        let mut server = host::<M, H>(SERVER.address, 2);
        // One record in LISTEN per connection to come.
        for _ in 0..M {
            let (receive, send) = buffers();
            let listen = Many::Listen {
                endpoint: endpoint(SERVER.port, None),
                receive,
                send,
            };
            let _ = host_open(&mut server, listen);
        }
        let mut ports = Vec::new();
        for _ in 0..M {
            let remote = Socket {
                address: v4(SERVER.address),
                port: SERVER.port,
            };
            let (receive, send) = buffers();
            let open = Many::Open {
                endpoint: endpoint(0, Some(remote)),
                receive,
                send,
            };
            let slot = host_open(&mut client, open);
            let p = client.pair(&slot).expect("a pair");
            ports.push(p.local.port);
        }
        let mut to_server = VecDeque::new();
        let mut to_client = VecDeque::new();
        let mut log = Vec::new();
        for _ in 0..100 {
            host_drain(&mut client, &mut to_server);
            host_drain(&mut server, &mut to_client);
            log.extend(to_server.iter().chain(to_client.iter()).cloned());
            if to_server.is_empty() && to_client.is_empty() {
                break;
            }
            let _ = SM::<IpUp<HostMem>>::step(&mut *server, Time(0), &mut Decoding(&mut to_server));
            let _ = SM::<IpUp<HostMem>>::step(&mut *client, Time(0), &mut Decoding(&mut to_client));
        }
        assert!(to_server.is_empty() && to_client.is_empty());
        let conns = conns(&ports, &log);
        let pairs: Vec<SocketPair> = conns
            .iter()
            .map(|c| SocketPair {
                local: Socket {
                    address: v4(SERVER.address),
                    port: SERVER.port,
                },
                remote: Socket {
                    address: v4(c.client.address),
                    port: c.client.port,
                },
            })
            .collect();
        // Every application reads its connection's handshake notices.
        while Source::<host::Event<HostMem>>::next(&mut *server).is_some() {}
        let slots = pairs
            .iter()
            .map(|p| server.find(p).expect("the server's end"))
            .collect();
        Self {
            server,
            slots,
            conns,
            inbox: VecDeque::with_capacity(16),
            sent: VecDeque::with_capacity(16),
            app: vec![0; MANY_CAPACITY].into_boxed_slice(),
            delivered: 0,
        }
    }

    /// The server takes one packet for connection `at`, sends its ACK,
    /// and that connection's application reads. Gives the octets read.
    #[inline(never)]
    fn receive(&mut self, now: u64, at: usize, packet: Packet) -> usize {
        self.inbox.push_back(packet);
        let _ =
            SM::<IpUp<HostMem>>::step(&mut *self.server, Time(now), &mut Decoding(&mut self.inbox));
        let before = self.delivered;
        let slot = self.slots[at];
        let (first, second) = self.server.readable(&slot);
        let ready = first.len() + second.len();
        if ready > 0 {
            copy_in(&mut self.app, &mut self.delivered, first);
            copy_in(&mut self.app, &mut self.delivered, second);
            let consumed = Many::Stream {
                slot,
                call: host::Call::<HostMem>::Receive {
                    count: ready as u64,
                },
            };
            let mut one = One(Some(consumed));
            let _ = SM::<host::Command<HostMem>>::step(&mut *self.server, Time(now), &mut one);
        }
        host_drain(&mut self.server, &mut self.sent);
        // Only connection `at` has events, and none is a refused call.
        while let Some(event) = Source::<host::Event<HostMem>>::next(&mut *self.server) {
            debug_assert!(!matches!(
                event,
                Told::Stream {
                    notice: streams::Notice::Refused(_),
                    ..
                }
            ));
        }
        self.delivered - before
    }
}

/// A server interface with `n` established sockets, its client gone.
struct SmolMany {
    server: SmolEnd,
    conns: Vec<Conn>,
}

impl SmolMany {
    fn new(n: usize) -> Self {
        let mut client = SmolEnd::new(CLIENT, 1);
        let mut server = SmolEnd::new(SERVER, 2);
        for _ in 0..n {
            let mut s = SmolEnd::socket(MANY_CAPACITY);
            s.listen(SERVER.port).expect("listen");
            server.handles.push(server.sockets.add(s));
        }
        let [a, b, c, d] = SERVER.address;
        let mut ports = Vec::new();
        for i in 0..n {
            let port = 10000 + u16::try_from(i).expect("a port");
            let mut s = SmolEnd::socket(MANY_CAPACITY);
            s.connect(
                client.iface.context(),
                (IpAddress::v4(a, b, c, d), SERVER.port),
                port,
            )
            .expect("connect");
            client.handles.push(client.sockets.add(s));
            ports.push(port);
        }
        let mut log = Vec::new();
        for now in 0..(4 * n as u64 + 16) {
            client.poll(now);
            server.poll(now);
            log.extend(
                client
                    .port
                    .wire
                    .iter()
                    .chain(server.port.wire.iter())
                    .cloned(),
            );
            server.port.inbox.extend(client.port.wire.drain(..));
            client.port.inbox.extend(server.port.wire.drain(..));
        }
        assert!(server.port.inbox.is_empty() && client.port.inbox.is_empty());
        // Order the server's sockets as the connections, so socket `i`
        // holds the connection from port `ports[i]`.
        let mut handles = Vec::with_capacity(n);
        for &port in &ports {
            let h = *server
                .handles
                .iter()
                .find(|h| {
                    server
                        .sockets
                        .get::<tcp::Socket<'_>>(**h)
                        .remote_endpoint()
                        .is_some_and(|r| r.port == port)
                })
                .expect("a socket for each connection");
            handles.push(h);
        }
        server.handles = handles;
        for i in 0..n {
            assert!(server.established(i));
        }
        Self {
            server,
            conns: conns(&ports, &log),
        }
    }

    #[inline(never)]
    fn receive(&mut self, now: u64, at: usize, packet: Packet) -> usize {
        self.server.port.inbox.push_back(packet);
        self.server.poll(now);
        let before = self.server.delivered;
        self.server.read(at);
        self.server.delivered - before
    }
}

/// A server with established connections, its client gone.
trait Server {
    const NAME: &'static str;
    /// Its connections.
    fn conns(&self) -> &[Conn];
    /// It takes one packet for connection `at`, sends its ACK, and that
    /// connection's application reads. Gives the octets read.
    fn receive(&mut self, now: u64, at: usize, packet: Packet) -> usize;
    /// The packets it sent, now gone.
    fn sent(&mut self) -> usize;
}

impl<const M: usize, const H: usize> Server for OurMany<M, H> {
    const NAME: &'static str = "fictionet";
    fn conns(&self) -> &[Conn] {
        &self.conns
    }
    fn receive(&mut self, now: u64, at: usize, packet: Packet) -> usize {
        Self::receive(self, now, at, packet)
    }
    fn sent(&mut self) -> usize {
        let n = self.sent.len();
        self.sent.clear();
        n
    }
}

impl Server for SmolMany {
    const NAME: &'static str = "smoltcp";
    fn conns(&self) -> &[Conn] {
        &self.conns
    }
    fn receive(&mut self, now: u64, at: usize, packet: Packet) -> usize {
        Self::receive(self, now, at, packet)
    }
    fn sent(&mut self) -> usize {
        let n = self.server.port.wire.len();
        self.server.port.wire.clear();
        n
    }
}

/// One 64-octet packet on the next connection, round robin. Adds the
/// packets sent to `sent`.
#[inline(never)]
fn many_one<S: Server>(
    s: &mut S,
    now: &mut u64,
    sent: &mut u64,
    (at, packet): (usize, Packet),
) -> usize {
    *now += 1;
    let got = s.receive(*now, at, packet);
    *sent += s.sent() as u64;
    got
}

fn many<S: Server>(bencher: Bencher<'_, '_>, mut s: S) {
    let conns = s.conns().to_vec();
    let n = conns.len();
    let text = [7u8; SMALL];
    let mut seqs: Vec<u32> = conns.iter().map(|c| c.next.client).collect();
    let mut k = 0usize;
    let mut input = || {
        let at = k % n;
        k += 1;
        let c = conns[at];
        let packet = craft(c.client, SERVER, seqs[at], c.next.server, &text);
        seqs[at] = seqs[at].wrapping_add(SMALL as u32);
        (at, packet)
    };
    let mut now = 0;
    let mut sent = 0;
    // One round over every connection before counting, and at least as many
    // calls as the steady-state check counts, so the packet pool holds every
    // buffer a call can need at once (two packets can be alive together).
    for _ in 0..n.max(64) {
        assert_eq!(many_one(&mut s, &mut now, &mut sent, input()), SMALL);
    }
    assert!(sent >= n as u64, "an ACK for each packet");
    sent = 0;
    let row = format!("many {} N={n}", S::NAME);
    let mut call = |one| {
        let got = many_one(&mut s, &mut now, &mut sent, black_box(one));
        assert_eq!(got, SMALL);
        got
    };
    if profile(&row, &mut input, &mut call) {
        return;
    }
    let calls = Bench::new(bencher)
        .case(&row)
        .items(1)
        .steady_state()
        .run_with(&mut input, &mut call);
    note(&row, calls, sent);
}

#[divan::bench]
fn many_fictionet_1(bencher: Bencher<'_, '_>) {
    many(bencher, OurMany::<1, 2>::new());
}

#[divan::bench]
fn many_fictionet_64(bencher: Bencher<'_, '_>) {
    many(bencher, OurMany::<64, 128>::new());
}

#[divan::bench]
fn many_fictionet_1024(bencher: Bencher<'_, '_>) {
    many(bencher, OurMany::<1024, 2048>::new());
}

#[divan::bench(args = [1, 64, 1024])]
fn many_smoltcp(bencher: Bencher<'_, '_>, n: usize) {
    many(bencher, SmolMany::new(n));
}
