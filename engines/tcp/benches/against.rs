//! Full TCP pairs with identical deterministic payloads, 1460-byte MSS,
//! 65535-byte application send/receive capacities, Nagle disabled and
//! immediate ACKs. The clock is externally scheduled in milliseconds.
//! Fictionet also encodes and decodes IPv4 and TCP with workspace codecs,
//! including generation and validation of both checksums. smoltcp uses its
//! full IP interface over a scheduled version of its loopback queue, with
//! checksums enabled and MTU 1500 (the stock Loopback disables checksums
//! and has MTU 65535). Neither side includes Ethernet or routing tables.
//!
//! Each sample starts with a fresh established pair, except the handshake
//! sample, which starts closed. Construction and teardown are outside time.
//! Complete transfers include the last ACK and full byte comparison in time.
//! SACK rows time only receipt of one short held run or its duplicate;
//! closing the gap and checking all bytes happens in input teardown.
//! Instruction counting is a separate replay on separate fresh pairs; no
//! counter exists in a timed pair. Divan reports allocations and allocated
//! bytes, time and throughput; the replay reports instructions and actual
//! repeated data transmissions, not elapsed simulated time.
//!
//! The packetdrill rows (ChallengeRst, ChallengeSyn, OldAck, PastWindow)
//! time one crafted client segment that the server must refuse with one
//! ACK; the ACK's numbers, that no text was taken and that the pair is still
//! established are checked in input teardown, outside time.
//!
//! Held ranges withhold the first and third data packets until the second
//! clock tick. Loss drops only the first data packet. Persist fills the
//! receiver before measurement, waits for probes, then reopens its window:
//! both leave their received text unread (Fictionet's receive buffer,
//! smoltcp's receive ring). Prefill comparison, read in place, is outside
//! measurement on both; reopening takes the already verified prefill
//! without copying it (Fictionet's RECEIVE, smoltcp's `recv`).
//! TCP implementations can choose different
//! packetization, initial congestion windows, SACK and RTO behavior; the
//! packet policy, buffers and clock schedule are shared, not packet counts.
//! smoltcp's poll takes every waiting packet before it sends; Fictionet
//! gets the same packets in one step, each but the last marked `more`,
//! and is stepped again at once while `wake_at` says work waits now.
//! Once the wire is empty, settling advances to the next timer deadline
//! advertised by either endpoint; retransmission deadlines can differ.
//! smoltcp's pinned feature set has its default no-congestion-controller
//! implementation; Fictionet runs its RFC 5681 controller. These are costs
//! of the specified builds, not evidence of equal congestion algorithms.

use fictionet_engine_tcp::send::Owed;
use std::collections::VecDeque;
use std::fmt;
use std::sync::Mutex;

use divan::{Bencher, counter::BytesCount};
use fictionet_bench_support::{Counter, Counts, Pooled};
use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::{Emit, Parse};
use fictionet_core::Address;
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Down, Piece, SM, Source, Time, Up};
use fictionet_engine_tcp::{
    Arrival, Call, Command, Config, Endpoint, Event, Incoming, IpRequest, IpUp, Memory, Mptcp,
    Notice, OpenOptions, Options, PROTOCOL, Parts, Payload, Report, SackBlock, Segment, SendParams,
    Socket, State, TcpConnection, Upward, flags, piece_of,
};
use fictionet_interface_datagrams as datagrams;
use fictionet_interface_streams as streams;
use fictionet_proto_ip::ip::{Ipv4, PutIpv4, ReadIpv4};
use fictionet_proto_tcp::tcp::Header;
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::tcp;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr};

/// Both endpoints' address, 127.0.0.1, as the link's IPv4 headers carry it.
const LOOPBACK: Address = Address::V4(0x7f00_0001);
/// The client's port and the server's.
const CLIENT_PORT: u16 = 49152;
const SERVER_PORT: u16 = 1234;

/// A segment as IP hands it up, from and to this host's address.
fn received(arrival: Arrival<Mem>) -> IpUp<Mem> {
    IpUp::<Mem>::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d: Incoming::<Mem> {
            options: fictionet_engine_tcp::Options4::NONE,
            source: LOOPBACK,
            destination: LOOPBACK,
            arrival,
        },
    })
}

/// Whether an event tells of an error or an abort.
fn failed(event: &Event<Mem>) -> bool {
    matches!(
        event,
        streams::Event::Stream {
            notice: Notice::Refused(_) | Notice::Report(Report::Aborted),
            ..
        }
    )
}

const CAPACITY: usize = 65535;
const MSS: usize = 1460;
static PREFILL: [u8; CAPACITY] = [113; CAPACITY];
const CASES: [Case; 15] = [
    Case::Clean64,
    Case::Clean1460,
    Case::Clean16384,
    Case::Bulk,
    Case::SmallWrites,
    Case::Held,
    Case::Loss,
    Case::Persist,
    Case::Handshake,
    Case::SackNew,
    Case::SackDuplicate,
    Case::ChallengeRst,
    Case::ChallengeSyn,
    Case::OldAck,
    Case::PastWindow,
];
/// The cases smoltcp 0.14 does the same work in. It has no RFC 5961
/// handling, which RFC 9293 conditions on a stack implementing it: an RST
/// inside the window resets the pair, and a SYN in ESTABLISHED or text
/// with an ancient ACK is dropped with no answer. Those rows run on
/// Fictionet alone.
const SMOLTCP_CASES: [Case; 12] = [
    Case::Clean64,
    Case::Clean1460,
    Case::Clean16384,
    Case::Bulk,
    Case::SmallWrites,
    Case::Held,
    Case::Loss,
    Case::Persist,
    Case::Handshake,
    Case::SackNew,
    Case::SackDuplicate,
    Case::PastWindow,
];
static ROWS: Mutex<Vec<String>> = Mutex::new(Vec::new());

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Case {
    Clean64,
    Clean1460,
    Clean16384,
    Bulk,
    SmallWrites,
    Held,
    Loss,
    Persist,
    Handshake,
    SackNew,
    SackDuplicate,
    /// The packetdrill rows: one crafted segment from the client that the
    /// server must refuse with one ACK and nothing else. An RST inside the
    /// window but not at RCV.NXT (RFC 5961 section 3.2).
    ChallengeRst,
    /// A SYN in ESTABLISHED (RFC 5961 section 4.2).
    ChallengeSyn,
    /// Text whose ACK is far below SND.UNA (RFC 5961 section 5.2).
    OldAck,
    /// Text wholly past the receive window (RFC 9293 section 3.10.7.4).
    PastWindow,
}

impl Case {
    /// The packetdrill rows' crafted segment, from the client's next
    /// sequence number `seq` and the server's `ack`.
    fn crafted(self, seq: u32, ack: u32) -> Option<Segment<Buf>> {
        let (seq, ack, bits, text) = match self {
            Self::ChallengeRst => (seq.wrapping_add(100), 0, flags::RST, 0),
            Self::ChallengeSyn => (seq.wrapping_sub(1), 0, flags::SYN, 0),
            Self::OldAck => (seq, ack.wrapping_sub(1 << 30), flags::ACK, 16),
            Self::PastWindow => (seq.wrapping_add(1 << 20), ack, flags::ACK, 16),
            _ => return None,
        };
        let payload = if text == 0 {
            Payload::empty()
        } else {
            Payload::one(Piece::new(Buf(Pooled::copy_of(&vec![55; text]))))
        };
        Some(Segment {
            source_port: CLIENT_PORT,
            destination_port: SERVER_PORT,
            seq,
            ack,
            flags: bits,
            window: CAPACITY as u16,
            urgent: 0,
            options: Options::absent(),
            mptcp: Mptcp::empty(),
            payload,
        })
    }

    fn challenge(self) -> bool {
        matches!(
            self,
            Self::ChallengeRst | Self::ChallengeSyn | Self::OldAck | Self::PastWindow
        )
    }

    fn size(self) -> usize {
        match self {
            Self::Clean64 => 64,
            Self::Clean1460 | Self::Loss | Self::Persist => MSS,
            Self::Clean16384 => 16384,
            Self::Bulk => 1024 * 1024,
            Self::SmallWrites => 200,
            Self::Held => 8 * MSS,
            Self::Handshake
            | Self::SackNew
            | Self::SackDuplicate
            | Self::ChallengeRst
            | Self::ChallengeSyn
            | Self::OldAck
            | Self::PastWindow => 0,
        }
    }
}

impl fmt::Display for Case {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

fn main() {
    // The engine's object and its two bitmaps, and the receive and send
    // buffers its open hands over. Queue and connection descriptors are
    // already in size_of.
    println!(
        "connection bytes: fictionet {} = object {} + receive {} + send {} + receive bitmap 8192 + SACK bitmap 8320; smoltcp {} = object {} + RX {} + TX {}. Allocator headers, shared interface, wire queues and test output excluded.",
        size_of::<Engine>() + CAPACITY * 2 + 8192 + 8320,
        size_of::<Engine>(),
        CAPACITY,
        CAPACITY,
        size_of::<tcp::Socket<'static>>() + 2 * CAPACITY,
        size_of::<tcp::Socket<'static>>(),
        CAPACITY,
        CAPACITY
    );
    if let Ok(name) = std::env::var("FORK_P_TRACE") {
        let case = CASES
            .into_iter()
            .find(|case| case.to_string() == name)
            .expect("FORK_P_TRACE must name a paired case");
        println!("trace {case}:");
        let ours = trace::<Ours>("fictionet", case);
        let smol = trace::<Smol>("smoltcp", case);
        println!("trace packets: fictionet {ours}; smoltcp {smol}");
    }
    if let Ok(name) = std::env::var("FORK_P_PROFILE") {
        // For a profiler: one pair refuses the row's crafted segment again
        // and again, so nearly every sample is the timed work.
        let case = CASES
            .into_iter()
            .filter(|c| c.challenge())
            .find(|case| case.to_string() == name)
            .expect("FORK_P_PROFILE must name a packetdrill row");
        let side = std::env::var("FORK_P_SIDE").unwrap_or_default();
        let rounds: usize = 200_000;
        if side == "smoltcp" {
            profile::<Smol>(case, rounds);
        } else {
            profile::<Ours>(case, rounds);
        }
        println!("profiled {side} {case}: {rounds} rounds");
        return;
    }
    fictionet_bench_support::main();
    for row in ROWS.lock().unwrap().iter() {
        println!("{row}");
    }
}

/// Packets on the shared link: each side takes the packet from the
/// world's pool, as Fictionet's packet pool does, and decoding views
/// the packet without a copy. The storage goes back to the pool when the
/// last handle goes, so neither side's link allocates once warm.
type Packet = Pooled;

/// Fictionet's buffers: its packet pool takes them from the benchmark's
/// pool, and their storage goes back to it when the last handle goes. A
/// received segment's text is a view of its link packet; an application's
/// write is a copy taken from the pool.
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
/// Fictionet's packet pool: buffers from the benchmark's pool, counted.
struct Pool;
impl fictionet_core::pool::Packets for Pool {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        BUFFERS.set(BUFFERS.get() + 1);
        Some(Buf(Pooled::take(len)))
    }
}
/// The receive and send buffers an open hands over, and the bitmap words.
type Bytes = Box<[u8]>;
type Words = Box<[u64]>;
/// The engine's memory: boxed bitmaps, and 256 retransmission entries,
/// 128 requests for IP, 64 notices and 128 deferred segments inline.
struct Mem;
impl Memory for Mem {
    type Packet = Buf;
    type Packets = Pool;
    type Buffer = Bytes;
    type Bitmap = Words;
    type Sent = [fictionet_engine_tcp::send::Sent; 256];
    type Ip = [Option<Owed<Self::Packet>>; 128];
    type User = [Option<Event<Mem>>; 64];
    type Deferred = [Option<fictionet_engine_tcp::rules::Raw<Buf>>; 128];
}
type Engine = TcpConnection<Mem>;

/// An engine with bitmaps for 65536 octets received and 66558 sent, whose
/// ISS at time 0 is `iss`.
fn engine(config: Config, iss: u32) -> Box<Engine> {
    let parts = Parts {
        packets: Pool,
        held: vec![0u64; 1024].into_boxed_slice(),
        board: vec![0u64; 1040].into_boxed_slice(),
        sent: [fictionet_engine_tcp::send::Sent::EMPTY; 256],
        ip: core::array::from_fn(|_| None),
        user: core::array::from_fn(|_| None),
        deferred: core::array::from_fn(|_| None),
    };
    let config = Config {
        iss_offset: iss,
        ..config
    };
    Box::new(Engine::new(config, parts).ok().unwrap())
}

/// A buffer of `CAPACITY` octets for an open.
fn buffer() -> Bytes {
    vec![0u8; CAPACITY].into_boxed_slice()
}
struct Feed<T>(Option<T>);
impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
}

fn checksum(bytes: &[u8]) -> u16 {
    // The IPv4 pseudo-header in one run, as smoltcp sums it.
    let [high, low] = (bytes.len() as u16).to_be_bytes();
    let mut sum = Internet::new();
    sum.run(&[127, 0, 0, 1, 127, 0, 0, 1, 0, 6, high, low]);
    sum.run(bytes);
    sum.value()
}

#[inline(never)]
fn encode(p: Segment<Buf>, from_client: bool) -> Packet {
    // Options are written in place, as smoltcp does: no allocation.
    let mut space = [0u8; 40];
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
        for block in &p.options.sack[..p.options.sack_len as usize] {
            put(&block.left.to_be_bytes());
            put(&block.right.to_be_bytes());
        }
    }
    let options = &space[..len.next_multiple_of(4)];
    let tcp_len = 20 + options.len() + p.payload.len();
    let mut packet = Pooled::take(20 + tcp_len);
    let bytes = packet.as_mut();
    let ip = Ipv4 {
        traffic_class: 0,
        payload_length: tcp_len as u16,
        identification: 0,
        dont_fragment: true,
        more_fragments: false,
        fragment_offset: 0,
        ttl: 64,
        protocol: 6,
        source: [127, 0, 0, 1],
        destination: [127, 0, 0, 1],
        options: Span { start: 0, end: 0 },
    };
    assert_eq!(
        PutIpv4::new(ip, &[]).unwrap().emit(&mut bytes[..20]),
        (20, true)
    );
    let h = Header {
        source: if from_client { 49152 } else { 1234 },
        destination: if from_client { 1234 } else { 49152 },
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
    let (header_len, done) = h.emitter(options).unwrap().emit(&mut bytes[20..]);
    assert!(done);
    let at = 20 + header_len;
    bytes[at..].copy_from_slice(p.payload.bytes());
    let check = checksum(&bytes[20..]);
    bytes[36..38].copy_from_slice(&check.to_be_bytes());
    packet
}

fn parsed<P: Parse>(mut parser: P, bytes: &[u8]) -> P::Out
where
    P::Error: fmt::Debug,
{
    parser.step(Time(0), &mut Piece::new(bytes));
    parser
        .next()
        .expect("complete header")
        .expect("valid header")
        .found()
}

#[inline(never)]
fn decode(bytes: Packet) -> (Segment<Buf>, bool) {
    let ip = parsed(ReadIpv4::new(), &bytes);
    assert_eq!(ip.protocol, 6);
    assert_eq!(checksum(&bytes[20..]), 0, "TCP checksum");
    let h = parsed(Header::parser(), &bytes[20..]);
    let mut options = Options::absent();
    let mut at = 40;
    let end = 20 + h.options.end;
    while at < end {
        let kind = bytes[at];
        if kind == 0 {
            break;
        }
        if kind == 1 {
            at += 1;
            continue;
        }
        let len = bytes[at + 1] as usize;
        match kind {
            2 => {
                options.mss = Some(u16::from_be_bytes(
                    bytes[at + 2..at + 4].try_into().unwrap(),
                ))
            }
            3 => options.window_scale = Some(bytes[at + 2]),
            4 => options.sack_permitted = true,
            5 => {
                options.sack_len = ((len - 2) / 8) as u8;
                for i in 0..options.sack_len as usize {
                    let start = at + 2 + 8 * i;
                    options.sack[i] = SackBlock {
                        left: u32::from_be_bytes(bytes[start..start + 4].try_into().unwrap()),
                        right: u32::from_be_bytes(bytes[start + 4..start + 8].try_into().unwrap()),
                    };
                }
            }
            _ => panic!("unexpected TCP option"),
        }
        at += len;
    }
    let payload = if end == bytes.len() {
        Payload::empty()
    } else {
        let octets = piece_of(Buf(bytes), end, ip.payload_length as usize + 20);
        Payload::one(octets)
    };
    (
        Segment {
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
        },
        h.destination == SERVER_PORT,
    )
}

/// The packet policy is shared by the two implementations.
struct Link {
    ready: VecDeque<Packet>,
    held: Vec<Packet>,
    case: Option<Case>,
    originals: usize,
    high: Option<u32>,
    retransmissions: u64,
    /// Every packet either side put on the link, outside counting.
    packets: u64,
    trace: Option<Vec<Vec<u8>>>,
    probes: u64,
    closed: bool,
    client_seq: u32,
    server_seq: u32,
    sack: Option<SackBlock>,
    /// The server's packets in a packetdrill row: flags, SEQ and ACK.
    answers: Vec<(u8, u32, u32)>,
}
impl Link {
    fn new() -> Self {
        Self {
            ready: VecDeque::new(),
            held: Vec::new(),
            case: None,
            originals: 0,
            high: None,
            retransmissions: 0,
            packets: 0,
            trace: None,
            probes: 0,
            closed: false,
            client_seq: 0,
            server_seq: 0,
            sack: None,
            answers: Vec::with_capacity(4),
        }
    }
    fn arm(&mut self, case: Case) {
        self.case = Some(case);
        self.originals = 0;
        self.high = None;
        self.retransmissions = 0;
        self.packets = 0;
        self.probes = 0;
        self.answers.clear();
    }
    fn push(&mut self, bytes: Packet) {
        if let Some(trace) = &mut self.trace {
            trace.push(bytes.to_vec());
        }
        self.packets += 1;
        let from_client = u16::from_be_bytes([bytes[20], bytes[21]]) == 49152;
        if bytes[33] & flags::SYN != 0 {
            let next = u32::from_be_bytes(bytes[24..28].try_into().unwrap()).wrapping_add(1);
            if from_client {
                self.client_seq = next;
            } else {
                self.server_seq = next;
            }
        }
        if !from_client && matches!(self.case, Some(Case::SackNew | Case::SackDuplicate)) {
            let mut at = 40;
            let end = 20 + (bytes[32] >> 4) as usize * 4;
            self.sack = None;
            while at < end {
                match bytes[at] {
                    0 => break,
                    1 => at += 1,
                    5 => {
                        assert_eq!(bytes[at + 1], 10, "exactly one held SACK run");
                        self.sack = Some(SackBlock {
                            left: u32::from_be_bytes(bytes[at + 2..at + 6].try_into().unwrap()),
                            right: u32::from_be_bytes(bytes[at + 6..at + 10].try_into().unwrap()),
                        });
                        at += 10;
                    }
                    _ => at += bytes[at + 1] as usize,
                }
            }
        }
        if !from_client && self.case.is_some_and(Case::challenge) {
            self.answers.push((
                bytes[33],
                u32::from_be_bytes(bytes[24..28].try_into().unwrap()),
                u32::from_be_bytes(bytes[28..32].try_into().unwrap()),
            ));
        }
        let payload = bytes.len() - 20 - ((bytes[32] >> 4) as usize * 4);
        if !from_client {
            self.closed = bytes[34..36] == [0, 0];
        }
        if from_client && payload > 0 {
            let seq = u32::from_be_bytes(bytes[24..28].try_into().unwrap());
            let repeated = self
                .high
                .is_some_and(|high| (seq.wrapping_sub(high) as i32) < 0);
            if repeated {
                self.retransmissions += 1;
            } else {
                self.high = Some(seq.wrapping_add(payload as u32));
                self.originals += 1;
            }
            if self.closed {
                self.probes += 1;
            }
            if !repeated {
                if self.case == Some(Case::Loss) && self.originals == 1 {
                    return;
                }
                if self.case == Some(Case::Held) && matches!(self.originals, 1 | 3) {
                    self.held.push(bytes);
                    return;
                }
                if matches!(self.case, Some(Case::SackNew | Case::SackDuplicate)) {
                    self.held.push(bytes);
                    return;
                }
            }
        }
        self.ready.push_back(bytes);
    }
    fn release(&mut self) {
        self.ready.extend(self.held.drain(..));
    }
}

struct Receive(Packet);
impl RxToken for Receive {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}
struct Transmit<'a>(&'a mut Link);
impl TxToken for Transmit<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let a = fictionet_bench_support::allocations_made();
        let mut bytes = Pooled::take(len);
        let b = fictionet_bench_support::allocations_made();
        let out = f(bytes.as_mut());
        let c = fictionet_bench_support::allocations_made();
        self.0.push(bytes);
        let d = fictionet_bench_support::allocations_made();
        HARNESS_ALLOCS.set(HARNESS_ALLOCS.get() + (b - a) + (d - c));
        out
    }
}
impl Device for Link {
    type RxToken<'a> = Receive;
    type TxToken<'a> = Transmit<'a>;
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        caps
    }
    fn receive(&mut self, _: Instant) -> Option<(Receive, Transmit<'_>)> {
        let packet = self.ready.pop_front()?;
        Some((Receive(packet), Transmit(self)))
    }
    fn transmit(&mut self, _: Instant) -> Option<Transmit<'_>> {
        Some(Transmit(self))
    }
}

trait Pair: Sized {
    fn new(capacity: usize) -> Self;
    fn open(&mut self);
    fn established(&self) -> bool;
    fn write(&mut self, bytes: &[u8]);
    fn tick(&mut self, ms: u64);
    fn pending(&self) -> bool;
    fn next_delay(&mut self) -> u64;
    fn read(&mut self);
    fn received(&self) -> &[u8];
    fn link(&mut self) -> &mut Link;
    fn freeze(&mut self);
    fn reopen(&mut self);
    fn check_prefill(&mut self);
}

struct Ours<const E: bool = false> {
    a: Box<Engine>,
    b: Box<Engine>,
    now: u64,
    link: Link,
    received: Vec<u8>,
    /// The receiver leaves its text unread (`Pair::freeze`).
    frozen: bool,
    /// The arrivals of one step, reused (allocated in setup).
    batch: VecDeque<Up<IpUp<Mem>>>,
    /// The four buffers the opens hand over, allocated in setup as
    /// smoltcp's socket buffers are.
    buffers: Vec<Bytes>,
}

/// An arrival as the link hands it to the engine.
fn arrival(segment: Segment<Buf>) -> Arrival<Mem> {
    Arrival::<Mem> {
        segment,
        broadcast_destination: false,
        source_valid: true,
        more: false,
        ce: false,
        return_route: None,
    }
}

/// The inputs of one step, taken in order.
struct Drain<'a, T>(&'a mut VecDeque<T>);
impl<T> Source<T> for Drain<'_, T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

thread_local! {
    /// Set only in the engine-only replay: counts the instructions spent
    /// inside the engine's own calls, none of the codec or the link.
    static ENGINE: std::cell::RefCell<Option<Counter>> = const { std::cell::RefCell::new(None) };
    /// The allocations made inside each stack's own calls (Fictionet's
    /// engine calls, smoltcp's poll and socket calls), counted in the
    /// allocation replay only.
    static STACK_ALLOCS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Of those, the ones the bench's own code made from inside a stack
    /// call: smoltcp's transmit token allocating the link packet.
    static HARNESS_ALLOCS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Packets Fictionet's pool gave.
    static BUFFERS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Whether smoltcp's calls are being counted.
    static SMOL_SCOPE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// `Call::Receive` reads Fictionet's receiving application made.
    static READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Runs `call` and adds the allocations it made to `STACK_ALLOCS`.
#[inline(always)]
fn counted_allocs<R>(call: impl FnOnce() -> R) -> R {
    let before = fictionet_bench_support::allocations_made();
    let out = call();
    let made = fictionet_bench_support::allocations_made() - before;
    STACK_ALLOCS.set(STACK_ALLOCS.get() + made);
    out
}

/// Runs one smoltcp call, its allocations counted while `SMOL_SCOPE` is on.
#[inline(always)]
fn in_smol<R>(call: impl FnOnce() -> R) -> R {
    if SMOL_SCOPE.get() {
        counted_allocs(call)
    } else {
        call()
    }
}

/// Runs one engine call; in the engine-only replay (`E`), under its counter.
/// The paired runs (`E` false) compile to the bare call. Its allocations
/// are counted outside the instruction counter.
#[inline(always)]
fn in_engine<const E: bool, R>(call: impl FnOnce() -> R) -> R {
    if !E {
        return call();
    }
    counted_allocs(|| {
        ENGINE.with_borrow(|counter| {
            if let Some(c) = counter {
                c.enable();
            }
            let out = call();
            if let Some(c) = counter {
                c.disable();
            }
            out
        })
    })
}

impl<const E: bool> Ours<E> {
    fn command(engine: &mut Engine, now: u64, command: Command<Mem>) {
        let mut feed = Feed(Some(Down(command)));
        in_engine::<E, _>(|| SM::<Down<Command<Mem>>>::step(engine, Time(now), &mut feed));
        assert!(feed.0.is_none());
    }
    /// Steps the engine again at once while it says work waits now
    /// (`wake_at` is `Time(0)`), as a driver must: an ACK the batch held,
    /// or a settle it owes.
    fn service<const F: bool>(
        engine: &mut Engine,
        client: bool,
        now: u64,
        link: &mut Link,
        received: &mut Option<&mut Vec<u8>>,
    ) {
        let mut empty = Feed(None::<Up<IpUp<Mem>>>);
        for _ in 0..64 {
            if in_engine::<F, _>(|| engine.wake_at()) != Some(Time(0)) {
                return;
            }
            in_engine::<F, _>(|| SM::<Up<IpUp<Mem>>>::step(engine, Time(now), &mut empty));
            Self::outputs(engine, client, link, received);
        }
        panic!("the engine kept asking for a step now");
    }
    /// The ready text, read where it lies and consumed, unless the
    /// receiver is frozen (`received` none), then every request for IP onto
    /// the link, then the notices.
    fn outputs(
        engine: &mut Engine,
        client: bool,
        link: &mut Link,
        received: &mut Option<&mut Vec<u8>>,
    ) {
        let ready = in_engine::<E, _>(|| engine.ready());
        if let (true, Some(received)) = (ready > 0, received.as_mut()) {
            assert!(!client);
            READS.set(READS.get() + 1);
            {
                let (first, second) = engine.readable();
                received.extend_from_slice(first);
                received.extend_from_slice(second);
            }
            let now = engine.now();
            let mut feed = Feed(Some(Down(Command::<Mem>::Stream {
                slot: (),
                call: Call::<Mem>::Receive { count: ready },
            })));
            in_engine::<E, _>(|| {
                SM::<Down<Command<Mem>>>::step(&mut *engine, Time(now), &mut feed)
            });
            assert!(feed.0.is_none(), "the engine took the command");
        }
        while let Some(Down(output)) =
            in_engine::<E, _>(|| Source::<Down<IpRequest<Mem>>>::next(engine))
        {
            if let datagrams::Request::Send(send) = output {
                link.push(encode(send.payload.segment, client));
            }
        }
        while let Some(Up(event)) = in_engine::<E, _>(|| Source::<Up<Event<Mem>>>::next(engine)) {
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
}
impl<const E: bool> Pair for Ours<E> {
    fn new(capacity: usize) -> Self {
        let config = Config {
            nagle: false,
            timestamps_enabled: false,
            offered_scale: 0,
            ecn_enabled: false,
            // RFC 5961 section 5.2 (RFC 9293 MAY-12), which the OldAck row
            // times (smoltcp has no such check; that row runs on Fictionet alone).
            ack_mitigation: true,
            ..Config::default()
        };
        Self {
            a: engine(config, 1000),
            b: engine(config, 2_000_000),
            now: 0,
            link: Link::new(),
            received: Vec::with_capacity(capacity),
            frozen: false,
            batch: VecDeque::with_capacity(128),
            buffers: vec![buffer(), buffer(), buffer(), buffer()],
        }
    }
    fn open(&mut self) {
        let mut take = || self.buffers.pop().expect("a buffer for each open");
        let passive = Command::<Mem>::Listen {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: None,
                port: SERVER_PORT,
                remote: None,
                route: None,
                options: OpenOptions::kept(),
            },
            receive: take(),
            send: take(),
        };
        let active = Command::<Mem>::Open {
            endpoint: Endpoint {
                remote_broadcast: false,
                address: Some(LOOPBACK),
                port: CLIENT_PORT,
                remote: Some(Socket {
                    address: LOOPBACK,
                    port: SERVER_PORT,
                }),
                route: None,
                options: OpenOptions::kept(),
            },
            receive: take(),
            send: take(),
        };
        Self::command(&mut self.b, self.now, passive);
        Self::command(&mut self.a, self.now, active);
    }
    fn established(&self) -> bool {
        self.a.state() == State::Established && self.b.state() == State::Established
    }
    fn write(&mut self, bytes: &[u8]) {
        Self::command(
            &mut self.a,
            self.now,
            Command::<Mem>::Stream {
                slot: (),
                call: Call::<Mem>::Send {
                    data: Octets::new(Buf(Pooled::copy_of(bytes))),
                    params: SendParams::flags(false, true),
                },
            },
        );
    }
    fn tick(&mut self, ms: u64) {
        self.now += ms;
        let mut empty = Feed(None::<Up<IpUp<Mem>>>);
        for (engine, client) in [(&mut self.a, true), (&mut self.b, false)] {
            in_engine::<E, _>(|| {
                SM::<Up<IpUp<Mem>>>::step(&mut **engine, Time(self.now), &mut empty)
            });
            let mut received = (!self.frozen).then_some(&mut self.received);
            Self::outputs(engine, client, &mut self.link, &mut received);
            Self::service::<E>(engine, client, self.now, &mut self.link, &mut received);
        }
        for _ in 0..10000 {
            let Some(bytes) = self.link.ready.pop_front() else {
                return;
            };
            // Like smoltcp's poll, which takes every received packet before
            // it sends: the packets waiting in a row for one endpoint go in
            // one step, each but the last marked `more` (IP holds further
            // arrivals for the connection now).
            let (segment, to_server) = decode(bytes);
            self.batch.push_back(Up(received(arrival(segment))));
            while let Some(next) = self.link.ready.front() {
                if (u16::from_be_bytes([next[22], next[23]]) == 1234) != to_server {
                    break;
                }
                if let Some(Up(datagrams::Up::Upward(Upward::Transport { d, .. }))) =
                    self.batch.back_mut()
                {
                    d.arrival.more = true;
                }
                let (segment, _) = decode(self.link.ready.pop_front().unwrap());
                self.batch.push_back(Up(received(arrival(segment))));
            }
            let engine = if to_server { &mut self.b } else { &mut self.a };
            let mut feed = Drain(&mut self.batch);
            in_engine::<E, _>(|| {
                SM::<Up<IpUp<Mem>>>::step(&mut **engine, Time(self.now), &mut feed)
            });
            assert!(self.batch.is_empty());
            let mut received = (!self.frozen).then_some(&mut self.received);
            Self::outputs(engine, !to_server, &mut self.link, &mut received);
            Self::service::<E>(engine, !to_server, self.now, &mut self.link, &mut received);
        }
        panic!("packet exchange did not quiesce");
    }
    fn pending(&self) -> bool {
        self.a.in_flight() + self.a.unsent() != 0
    }
    fn next_delay(&mut self) -> u64 {
        if !self.link.ready.is_empty() || self.a.ip_queued() > 0 || self.b.ip_queued() > 0 {
            return 1;
        }
        [self.a.wake_at(), self.b.wake_at()]
            .into_iter()
            .flatten()
            .map(|Time(at)| at.saturating_sub(self.now))
            .min()
            .expect("pending work has a deadline")
            .max(1)
    }
    fn read(&mut self) {}
    fn received(&self) -> &[u8] {
        &self.received
    }
    fn link(&mut self) -> &mut Link {
        &mut self.link
    }
    fn freeze(&mut self) {
        self.frozen = true;
    }
    fn reopen(&mut self) {
        let ready = self.b.ready();
        assert_eq!(ready, CAPACITY as u64);
        Self::command(
            &mut self.b,
            self.now,
            Command::<Mem>::Stream {
                slot: (),
                call: Call::<Mem>::Receive { count: ready },
            },
        );
        self.frozen = false;
    }
    fn check_prefill(&mut self) {
        let (first, second) = self.b.readable();
        let mut bytes = first.to_vec();
        bytes.extend_from_slice(second);
        assert_eq!(bytes, PREFILL);
        assert!(self.received.is_empty());
    }
}

struct Smol {
    iface: Interface,
    sockets: SocketSet<'static>,
    client: SocketHandle,
    server: SocketHandle,
    now: u64,
    link: Link,
    received: Vec<u8>,
}
impl Smol {
    fn socket() -> tcp::Socket<'static> {
        let mut s = tcp::Socket::new(
            tcp::SocketBuffer::new(vec![0; CAPACITY]),
            tcp::SocketBuffer::new(vec![0; CAPACITY]),
        );
        s.set_nagle_enabled(false);
        s.set_ack_delay(None);
        s
    }
}
impl Pair for Smol {
    fn new(capacity: usize) -> Self {
        let mut link = Link::new();
        let mut config = InterfaceConfig::new(HardwareAddress::Ip);
        config.random_seed = 1;
        let mut iface = Interface::new(config, &mut link, Instant::from_millis(0));
        iface.update_ip_addrs(|addresses| {
            addresses
                .push(IpCidr::new(IpAddress::v4(127, 0, 0, 1), 8))
                .unwrap()
        });
        let mut sockets = SocketSet::new(Vec::new());
        let client = sockets.add(Self::socket());
        let server = sockets.add(Self::socket());
        Self {
            iface,
            sockets,
            client,
            server,
            now: 0,
            link,
            received: Vec::with_capacity(capacity),
        }
    }
    fn open(&mut self) {
        self.sockets
            .get_mut::<tcp::Socket>(self.server)
            .listen(1234)
            .unwrap();
        self.sockets
            .get_mut::<tcp::Socket>(self.client)
            .connect(
                self.iface.context(),
                (IpAddress::v4(127, 0, 0, 1), 1234),
                49152,
            )
            .unwrap();
    }
    fn established(&self) -> bool {
        [self.client, self.server]
            .iter()
            .all(|&h| self.sockets.get::<tcp::Socket>(h).state() == tcp::State::Established)
    }
    fn write(&mut self, bytes: &[u8]) {
        assert_eq!(
            in_smol(|| self
                .sockets
                .get_mut::<tcp::Socket>(self.client)
                .send_slice(bytes)
                .unwrap()),
            bytes.len()
        );
    }
    fn tick(&mut self, ms: u64) {
        self.now += ms;
        for _ in 0..10000 {
            in_smol(|| {
                self.iface.poll(
                    Instant::from_millis(self.now as i64),
                    &mut self.link,
                    &mut self.sockets,
                )
            });
            if self.link.ready.is_empty() {
                return;
            }
        }
        panic!("packet exchange did not quiesce");
    }
    fn pending(&self) -> bool {
        self.sockets.get::<tcp::Socket>(self.client).send_queue() != 0
    }
    fn next_delay(&mut self) -> u64 {
        if !self.link.ready.is_empty() {
            return 1;
        }
        self.iface
            .poll_delay(Instant::from_millis(self.now as i64), &self.sockets)
            .expect("pending work has a deadline")
            .total_millis()
            .max(1)
    }
    fn read(&mut self) {
        let s = self.sockets.get_mut::<tcp::Socket>(self.server);
        while s.can_recv() {
            s.recv(|bytes| {
                self.received.extend_from_slice(bytes);
                (bytes.len(), ())
            })
            .unwrap();
        }
    }
    fn received(&self) -> &[u8] {
        &self.received
    }
    fn link(&mut self) -> &mut Link {
        &mut self.link
    }
    fn freeze(&mut self) {}
    fn reopen(&mut self) {
        let s = self.sockets.get_mut::<tcp::Socket>(self.server);
        let mut consumed = 0;
        while s.can_recv() {
            consumed += s.recv(|bytes| (bytes.len(), bytes.len())).unwrap();
        }
        assert_eq!(consumed, CAPACITY);
    }
    fn check_prefill(&mut self) {
        let s = self.sockets.get_mut::<tcp::Socket>(self.server);
        let mut bytes = vec![0; CAPACITY];
        assert_eq!(s.peek_slice(&mut bytes).unwrap(), CAPACITY);
        assert_eq!(bytes, PREFILL);
    }
}

fn establish<P: Pair>(p: &mut P) {
    p.open();
    for _ in 0..100 {
        p.tick(1);
        if p.established() {
            return;
        }
    }
    panic!("handshake did not finish");
}

fn settle<P: Pair>(p: &mut P, read: bool) {
    if !p.pending() {
        if read {
            p.read();
        }
        return;
    }
    for _ in 0..1000 {
        let delay = p.next_delay();
        p.tick(delay);
        if read {
            p.read();
        }
        if !p.pending() {
            return;
        }
    }
    panic!("final ACK did not arrive");
}

struct Input<P: Pair> {
    pair: P,
    bytes: Vec<u8>,
    packet: Option<Packet>,
}

impl<P: Pair> Drop for Input<P> {
    fn drop(&mut self) {
        let case = self.pair.link().case;
        if let Some(case) = case.filter(|c| c.challenge()) {
            if self.packet.is_some() || std::thread::panicking() {
                return;
            }
            // After timing: exactly one ACK of RCV.NXT from SND.NXT, the
            // crafted text not delivered, and the connection still up.
            let link = self.pair.link();
            let (seq, ack) = (link.server_seq, link.client_seq);
            assert_eq!(
                link.answers.as_slice(),
                [(flags::ACK, seq, ack)],
                "{case}: one ACK <SEQ=SND.NXT><ACK=RCV.NXT>"
            );
            self.pair.read();
            assert!(self.pair.received().is_empty(), "{case}: no text taken");
            assert!(self.pair.established(), "{case}: still established");
            return;
        }
        if self.packet.is_some()
            || !matches!(
                self.pair.link().case,
                Some(Case::SackNew | Case::SackDuplicate)
            )
        {
            return;
        }
        // After timing, close the gap and verify every held byte.
        let link = self.pair.link();
        link.case = None;
        link.release();
        self.pair.tick(1);
        self.pair.read();
        assert!(!self.pair.pending(), "all held data acknowledged");
        let received = self.pair.received();
        assert_eq!(received.len(), MSS + 16);
        assert_eq!(&received[..MSS], [19; MSS]);
        assert_eq!(&received[MSS..], [37; 16]);
    }
}
fn prepare<P: Pair>(case: Case) -> Input<P> {
    prepare_with_trace(case, None)
}

fn prepare_with_trace<P: Pair>(case: Case, trace: Option<Vec<Vec<u8>>>) -> Input<P> {
    let mut p = P::new(if case == Case::Persist {
        CAPACITY
    } else {
        case.size()
    });
    if case != Case::Handshake {
        establish(&mut p);
    }
    if case == Case::Persist {
        p.freeze();
        p.write(&PREFILL);
        settle(&mut p, false);
        p.check_prefill();
        assert!(p.link().closed, "prefill closes the advertised window");
    }
    p.link().trace = trace;
    p.link().arm(case);
    let packet = if matches!(case, Case::SackNew | Case::SackDuplicate) {
        let mut bytes = vec![19; MSS];
        bytes.extend_from_slice(&[37; 16]);
        p.write(&bytes);
        p.tick(1);
        assert_eq!(p.link().held.len(), 2);
        let packet = p.link().held.pop().unwrap();
        assert_eq!(&packet[40..], [37; 16]);
        if case == Case::SackDuplicate {
            p.link().ready.push_back(packet.clone());
            p.tick(1);
            check_sack(&mut p);
        }
        p.link().sack = None;
        Some(packet)
    } else if case.challenge() {
        let (seq, ack) = (p.link().client_seq, p.link().server_seq);
        Some(encode(case.crafted(seq, ack).unwrap(), true))
    } else {
        None
    };
    Input {
        pair: p,
        bytes: (0..case.size())
            .map(|i| ((i * 37 + i / 251) % 256) as u8)
            .collect(),
        packet,
    }
}

fn trace<P: Pair>(side: &str, case: Case) -> u64 {
    let mut input = prepare_with_trace::<P>(case, Some(Vec::new()));
    exercise(&mut input, case);
    let packets = input.pair.link().trace.take().unwrap();
    let count = input.pair.link().packets;
    assert_eq!(packets.len() as u64, count);
    for bytes in packets {
        let (packet, from_client) = decode(Pooled::copy_of(&bytes));
        let direction = if from_client { "C>S" } else { "S>C" };
        let letters: String = [
            (flags::SYN, 'S'),
            (flags::ACK, 'A'),
            (flags::FIN, 'F'),
            (flags::RST, 'R'),
            (flags::PSH, 'P'),
            (flags::URG, 'U'),
            (flags::ECE, 'E'),
            (flags::CWR, 'C'),
        ]
        .into_iter()
        .filter_map(|(flag, letter)| (packet.flags & flag != 0).then_some(letter))
        .collect();
        let sack: Vec<_> = packet.options.sack[..packet.options.sack_len as usize]
            .iter()
            .map(|block| format!("{}..{}", block.left, block.right))
            .collect();
        println!(
            "{side} {direction} flags={letters} seq={} ack={} window={} payload={} sack=[{}]",
            packet.seq,
            packet.ack,
            packet.window,
            packet.payload.len(),
            sack.join(", ")
        );
    }
    count
}

/// `FORK_P_PROFILE`: `rounds` refusals of `case`'s segment on one pair,
/// each checked like a timed sample's teardown.
fn profile<P: Pair>(case: Case, rounds: usize) {
    let mut input = prepare::<P>(case);
    let packet = input.packet.take().unwrap();
    for _ in 0..rounds {
        input.pair.link().answers.clear();
        input.pair.link().ready.push_back(packet.clone());
        input.pair.tick(1);
        let link = input.pair.link();
        assert_eq!(link.answers.len(), 1, "{case}: one answer per round");
    }
    assert!(input.pair.established());
}

#[inline(never)]
fn exercise<P: Pair>(input: &mut Input<P>, case: Case) {
    let Input {
        pair: p,
        bytes,
        packet,
    } = input;
    match case {
        Case::Handshake => establish(p),
        Case::SackNew | Case::SackDuplicate => {
            p.link().ready.push_back(packet.take().unwrap());
            p.tick(1);
            check_sack(p);
        }
        Case::ChallengeRst | Case::ChallengeSyn | Case::OldAck | Case::PastWindow => {
            p.link().ready.push_back(packet.take().unwrap());
            p.tick(1);
        }
        Case::SmallWrites => {
            for byte in bytes.chunks(1) {
                p.write(byte);
                p.tick(1);
                p.read();
            }
            settle(p, true);
        }
        Case::Held => {
            p.write(bytes);
            p.tick(1);
            assert!(!p.link().held.is_empty());
            p.link().release();
            settle(p, true);
        }
        Case::Loss => {
            p.write(bytes);
            p.tick(1);
            assert!(p.pending());
            p.tick(1000);
            settle(p, true);
            assert!(p.link().retransmissions >= 1);
        }
        Case::Persist => {
            p.write(bytes);
            p.tick(1000);
            p.tick(2000);
            assert!(p.link().probes >= 1, "a probe actually left");
            assert!(p.pending());
            assert!(p.established());
            p.reopen();
            settle(p, true);
        }
        _ => {
            for chunk in bytes.chunks(32768) {
                p.write(chunk);
                settle(p, true);
            }
        }
    }
    if matches!(case, Case::SackNew | Case::SackDuplicate) {
        assert!(p.pending(), "the first data segment is still held");
    } else {
        assert!(!p.pending(), "all data acknowledged");
    }
    p.read();
    assert_eq!(
        p.received(),
        bytes,
        "every delivered byte matches the application write"
    );
    assert!(p.established());
}

fn check_sack<P: Pair>(p: &mut P) {
    let link = p.link();
    let sack = link.sack.expect("out-of-order data produces a SACK");
    assert_eq!(sack.left, link.client_seq.wrapping_add(MSS as u32));
    assert_eq!(sack.right, sack.left.wrapping_add(16));
    assert!(p.received().is_empty(), "the gap prevents delivery");
}

#[derive(Clone, Copy, Debug)]
struct Control {
    entries: usize,
    data: bool,
}

impl fmt::Display for Control {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}-{}",
            self.entries,
            if self.data { "data" } else { "idle" }
        )
    }
}

struct ControlInput {
    engine: Box<Engine>,
    arrival: Option<Arrival<Mem>>,
    flight: u64,
}

fn control_ack(seq: u32, ack: u32, window: u16) -> Arrival<Mem> {
    Arrival::<Mem> {
        segment: Segment {
            source_port: SERVER_PORT,
            destination_port: CLIENT_PORT,
            seq,
            ack,
            flags: flags::ACK,
            window,
            urgent: 0,
            options: Options::absent(),
            mptcp: Mptcp::empty(),
            payload: Payload::empty(),
        },
        broadcast_destination: false,
        source_valid: true,
        more: false,
        ce: false,
        return_route: None,
    }
}

fn control_step(engine: &mut Engine, arrival: Arrival<Mem>) {
    let mut feed = Feed(Some(Up(received(arrival))));
    SM::<Up<IpUp<Mem>>>::step(engine, Time(engine.now()), &mut feed);
    assert!(feed.0.is_none());
}

fn prepare_control(case: Control) -> ControlInput {
    let mut p = Ours::<false>::new(0);
    establish(&mut p);
    let mut packets = 0;
    for _ in 0..case.entries {
        p.write(&[37]);
        while let Some(Down(output)) = Source::<Down<IpRequest<Mem>>>::next(&mut *p.a) {
            if let datagrams::Request::Send(send) = output {
                assert_eq!(send.payload.segment.payload.len(), 1);
                packets += 1;
            }
        }
        while let Some(Up(event)) = Source::<Up<Event<Mem>>>::next(&mut *p.a) {
            assert!(!failed(&event));
        }
    }
    assert_eq!(packets, case.entries, "one outstanding entry per packet");
    assert_eq!(p.a.in_flight(), case.entries as u64);
    let seq = p.link.server_seq;
    let ack = p.link.client_seq;
    control_step(&mut p.a, control_ack(seq, ack, 0));
    if case.data {
        p.write(&[91]);
    }
    assert_eq!(p.a.unsent(), u64::from(case.data));
    while let Some(Down(_)) = Source::<Down<IpRequest<Mem>>>::next(&mut *p.a) {}
    while let Some(Up(event)) = Source::<Up<Event<Mem>>>::next(&mut *p.a) {
        assert!(!failed(&event));
    }
    ControlInput {
        engine: p.a,
        arrival: Some(control_ack(seq, ack, CAPACITY as u16)),
        flight: case.entries as u64,
    }
}

#[inline(never)]
fn exercise_control(input: &mut ControlInput, case: Control) {
    control_step(&mut input.engine, input.arrival.take().unwrap());
    let mut packets = 0;
    while let Some(Down(output)) = Source::<Down<IpRequest<Mem>>>::next(&mut *input.engine) {
        if let datagrams::Request::Send(send) = output {
            assert_eq!(send.payload.segment.payload.bytes(), [91]);
            packets += 1;
        }
    }
    while let Some(Up(event)) = Source::<Up<Event<Mem>>>::next(&mut *input.engine) {
        assert!(!failed(&event));
    }
    assert_eq!(packets, usize::from(case.data));
    assert_eq!(input.engine.unsent(), 0);
    assert_eq!(
        input.engine.in_flight(),
        input.flight + u64::from(case.data)
    );
}

#[divan::bench(args = [
    Control { entries: 0, data: false },
    Control { entries: 1, data: false },
    Control { entries: 255, data: false },
    Control { entries: 0, data: true },
    Control { entries: 1, data: true },
    Control { entries: 255, data: true },
], sample_count = 100, sample_size = 1)]
fn control(bencher: Bencher, case: Control) {
    if std::env::args().any(|a| a == "--bench") {
        let mut counts = Vec::new();
        for replay in 0..20 {
            let mut input = prepare_control(case);
            let Some(counter) = Counter::open() else {
                eprintln!(
                    "replay control {case}: counter unavailable, skipping replay {} of 20",
                    replay + 1
                );
                continue;
            };
            counter.enable();
            exercise_control(&mut input, case);
            counter.disable();
            counts.push(counter.read());
        }
        ROWS.lock().unwrap().push(format!(
            "replay control {case}: {}; counted {}/20",
            spread(&counts),
            counts.len()
        ));
    }
    bencher
        .with_inputs(|| prepare_control(case))
        .bench_local_refs(|input| exercise_control(input, case));
}

fn record<P: Pair>(name: &str, case: Case) {
    if !std::env::args().any(|a| a == "--bench") {
        return;
    }
    // Only these separate replay pairs ever run under an instruction
    // counter. Setup, counter creation, recording and teardown are outside.
    let mut counts = Vec::new();
    let mut retransmissions = Vec::new();
    let mut packets = Vec::new();
    for replay in 0..20 {
        let mut input = prepare::<P>(case);
        let Some(counter) = Counter::open() else {
            eprintln!(
                "replay {name} {case}: counter unavailable, skipping replay {} of 20",
                replay + 1
            );
            continue;
        };
        counter.enable();
        exercise(&mut input, case);
        counter.disable();
        counts.push(counter.read());
        retransmissions.push(input.pair.link().retransmissions);
        packets.push(input.pair.link().packets);
    }
    retransmissions.sort_unstable();
    ROWS.lock().unwrap().push(format!(
        "replay {name} {case}: {}; counted {}/20; retransmissions {:?}..{:?}; packets {:?}..{:?}",
        spread(&counts),
        counts.len(),
        retransmissions.first(),
        retransmissions.last(),
        packets.iter().min(),
        packets.iter().max()
    ));
}

/// A third replay, on separate fresh pairs, that counts only the
/// instructions inside Fictionet's engine calls (steps and output
/// draining), leaving out the codec, the link and the adapter. The
/// counter's own enable and disable cost a few instructions per call.
fn record_engine(case: Case) {
    if !std::env::args().any(|a| a == "--bench") {
        return;
    }
    let mut counts = Vec::new();
    for _ in 0..20 {
        let mut input = prepare::<Ours<true>>(case);
        let Some(counter) = Counter::open() else {
            continue;
        };
        ENGINE.set(Some(counter));
        exercise(&mut input, case);
        let counter = ENGINE.take().expect("the engine counter");
        counts.push(counter.read());
    }
    ROWS.lock().unwrap().push(format!(
        "replay fictionet-engine {case}: {}; counted {}/20",
        median_range(
            "instructions",
            counts.iter().map(|c| c.instructions).collect()
        ),
        counts.len()
    ));
}

/// The median and range of each count over the replays, as
/// `instructions M [least..most]; cycles M [..]; stlf M [..]`.
fn spread(counts: &[Counts]) -> String {
    let all = |pick: fn(&Counts) -> Option<u64>| counts.iter().filter_map(pick).collect();
    format!(
        "{}; {}; {}",
        median_range("instructions", all(|c| Some(c.instructions))),
        median_range("cycles", all(|c| c.cycles)),
        median_range("stlf", all(|c| c.store_forward_failures)),
    )
}

/// `name M [least..most]` over `values`.
fn median_range(name: &str, mut values: Vec<u64>) -> String {
    if values.is_empty() {
        return format!("{name} unavailable");
    }
    values.sort_unstable();
    let n = values.len();
    format!(
        "{name} {} [{}..{}]",
        (values[(n - 1) / 2] + values[n / 2]) / 2,
        values[0],
        values[n - 1]
    )
}

/// A fourth replay, on fresh pairs, that counts allocations: every one the
/// whole exercise makes (both endpoints, the codec and the link), and the
/// ones made inside the stack's own calls (Fictionet: engine steps and
/// drains, the packet pool's takes included; smoltcp: poll and
/// `send_slice`, less the link packet its transmit token allocates).
fn record_allocs<P: Pair>(name: &str, case: Case, smol: bool) {
    if !std::env::args().any(|a| a == "--bench") {
        return;
    }
    let mut input = prepare::<P>(case);
    STACK_ALLOCS.set(0);
    HARNESS_ALLOCS.set(0);
    BUFFERS.set(0);
    READS.set(0);
    SMOL_SCOPE.set(smol);
    let before = fictionet_bench_support::allocations_made();
    exercise(&mut input, case);
    let total = fictionet_bench_support::allocations_made() - before;
    SMOL_SCOPE.set(false);
    let link = input.pair.link();
    let data = link.originals as u64 + link.retransmissions;
    let packets = link.packets;
    let stack = STACK_ALLOCS.get() - HARNESS_ALLOCS.get();
    let per = |n: u64, d: u64| {
        if d == 0 {
            "-".to_owned()
        } else {
            format!("{:.3}", n as f64 / d as f64)
        }
    };
    ROWS.lock().unwrap().push(format!(
        "allocs {name} {case}: packets {packets}; data segments {data}; total {total} ({} per packet); stack {stack} ({} per data segment); pool packets {}; reads {}",
        per(total, packets),
        per(stack, data),
        BUFFERS.get(),
        READS.get(),
    ));
}

#[divan::bench(args = CASES, sample_count = 100, sample_size = 1)]
fn fictionet(bencher: Bencher, case: Case) {
    record::<Ours>("fictionet", case);
    record_engine(case);
    record_allocs::<Ours<true>>("fictionet", case, false);
    bencher
        .counter(BytesCount::new(case.size()))
        .with_inputs(|| prepare::<Ours>(case))
        .bench_local_refs(|input| exercise(input, case));
}

#[divan::bench(args = SMOLTCP_CASES, sample_count = 100, sample_size = 1)]
fn smoltcp(bencher: Bencher, case: Case) {
    record::<Smol>("smoltcp", case);
    record_allocs::<Smol>("smoltcp", case, true);
    bencher
        .counter(BytesCount::new(case.size()))
        .with_inputs(|| prepare::<Smol>(case))
        .bench_local_refs(|input| exercise(input, case));
}
