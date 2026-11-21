//! Routing cost per segment as the number of connections grows.
//!
//! `lookup`: finding a connection's row from its socket pair, with N
//! connections: the host's keyed hash index against core's `Table::find`,
//! a scan of every row. Each call looks up every one of the N pairs once.
//!
//! `segment`: one 64-octet segment end to end on one of N established
//! connections, round robin: the sender's write, the segment to the
//! receiver, its delivery, and the acknowledgment back. Fictionet runs two
//! `Tcp`s, one for each end, handing each other decoded segments.
//! smoltcp runs one `Interface` over a loopback device (MTU 65535,
//! checksums off, as smoltcp's own `Loopback`) with N client and N server
//! sockets in one `SocketSet`, polled until it has nothing left to do.
//! Fictionet's segments skip the IPv4 and TCP codecs; smoltcp's loopback
//! skips checksums. Both costs are the same for every N, so the growth with
//! N is the routing.
//!
//! `wire`: the same, with every segment a whole IPv4 packet on both sides.
//! Fictionet writes the IPv4 and TCP headers with the workspace codecs and
//! both checksums, and reads and checks them on arrival. smoltcp's device
//! has checksums on and MTU 1500.
//!
//! `wire_in_place`: as `wire`, with Fictionet's packets written from each
//! request where it lies in its connection's queue (`Tcp::front`, then
//! `discard`), as smoltcp's are written from its socket buffers. `wire`
//! pulls each request out by value first.
//!
//! In every row each side's packets come from the world's pool, as do
//! Fictionet's buffers.

use std::collections::VecDeque;
use std::fmt;
use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::{Bench, Pooled};
use fictionet_codec::checksum::Internet;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_codec::{Emit, Parse};
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::endpoints::One;
use fictionet_core::net::Address;
use fictionet_core::pool::{FreeList, Id, Pool, Slot};
use fictionet_core::{Matches, Piece, SM, Source, Stream, Table, Time};
use fictionet_engine_tcp::host::{
    Arenas, Bucket, Command, Endpoint, Event, Front, HostConfig, Incoming, Index, Ip, IpInput,
    IpOutput as Output, Key, OpenOptions, Row, SendParams, Socket, SocketPair, Tcp,
};
use fictionet_engine_tcp::{
    Arrival, Memory, Mptcp, Options, Parts, Payload, SackBlock, Segment, SegmentIn, TcpConnection,
    ToIp, ToUser, piece_of,
};
use fictionet_interface_streams::{Call, Command as Many, Event as Told, Notice};
use fictionet_proto_ip::ip::{Ipv4, PutIpv4, ReadIpv4};
use fictionet_proto_tcp::tcp::Header;
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{ChecksumCapabilities, Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::tcp;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr};

fn main() {
    std::thread::Builder::new()
        .stack_size(1 << 31)
        .spawn(fictionet_bench_support::main)
        .expect("thread")
        .join()
        .expect("benchmarks ran");
}

const A: Address = Address::V4(0x0a00_0001);
const B: Address = Address::V4(0x0a00_0002);

fn pair(i: usize) -> SocketPair {
    let port = u16::try_from(10000 + i).expect("a port");
    SocketPair {
        local: Socket {
            address: B,
            port: 80,
        },
        remote: Socket { address: A, port },
    }
}

// ---- lookup

struct Same(SocketPair);

impl Matches<SocketPair> for Same {
    fn matches(&self, key: &SocketPair) -> bool {
        key.same(&self.0)
    }
}

/// A record with nothing in it but its key.
type Bare = Row<(), Id>;
type BarePool = FreeList<Bare, Box<[Slot<Bare>]>>;
type BareIndex = Index<Id, Box<[Bucket<Id>]>>;

/// Every pair found in the index once; the sum of their slots' places in
/// the order they were made.
fn hashed(index: &BareIndex, rows: &BarePool, ids: &[Id], pairs: &[SocketPair]) -> usize {
    let mut sum = 0;
    for p in pairs {
        sum += match index.find_pair(rows, p) {
            Some(id) => ids.iter().position(|x| *x == id).unwrap_or(usize::MAX),
            None => usize::MAX,
        };
    }
    sum
}

/// Every pair found by core's table scan once; the sum of their rows.
fn scan<const M: usize>(table: &Table<SocketPair, (), M>, pairs: &[SocketPair]) -> usize {
    let mut sum = 0;
    for p in pairs {
        sum += table.find(&Same(*p)).unwrap_or(usize::MAX);
    }
    sum
}

fn lookup<const M: usize, const H: usize>(bencher: Bencher<'_, '_>, name: &str) {
    let slots: Vec<Slot<Bare>> = (0..M).map(|_| Slot::empty()).collect();
    let mut rows: BarePool = FreeList::new(slots.into_boxed_slice());
    let mut index: BareIndex = Index::new(
        vec![Bucket::empty(); H].into_boxed_slice(),
        0x0123_4567_89ab_cdef,
        0xfedc_ba98_7654_3210,
    )
    .expect("a power of two");
    let mut table: Table<SocketPair, (), M> = Table::new();
    let pairs: Vec<SocketPair> = (0..M).map(pair).collect();
    let mut ids = Vec::new();
    for (row, p) in pairs.iter().enumerate() {
        let id = rows.take(Row::new((), Key::Pair(*p), None)).expect("room");
        index.link(&mut rows, id);
        ids.push(id);
        assert_eq!(table.insert(*p, ()).ok(), Some(row));
    }
    let expected: usize = (0..M).sum();
    // Positions only check the answers; the timed call sums found slots.
    assert_eq!(hashed(&index, &rows, &ids, &pairs), expected);
    assert_eq!(scan(&table, &pairs), expected);
    let bench = Bench::new(bencher)
        .case(format!("{name} N={M}"))
        .items(M)
        .steady_state();
    if name == "hashed" {
        bench.run(|| found(black_box(&index), black_box(&rows), black_box(&pairs)));
    } else {
        bench.run(|| scan(black_box(&table), black_box(&pairs)));
    }
}

/// Every pair found in the index once; how many were found.
fn found(index: &BareIndex, rows: &BarePool, pairs: &[SocketPair]) -> usize {
    let mut count = 0;
    for p in pairs {
        if index.find_pair(rows, p).is_some() {
            count += 1;
        }
    }
    count
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_16(bencher: Bencher<'_, '_>, name: &str) {
    lookup::<16, 32>(bencher, name);
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_256(bencher: Bencher<'_, '_>, name: &str) {
    lookup::<256, 512>(bencher, name);
}

#[divan::bench(args = ["hashed", "scan"])]
fn lookup_4096(bencher: Bencher<'_, '_>, name: &str) {
    lookup::<4096, 8192>(bencher, name);
}

// ---- segment: Fictionet

/// The world's buffers, from its pool (see `fictionet_bench_support::pool`).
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

/// A packet pool whose buffers are recycled.
struct Recycling;

impl fictionet_core::pool::Packets for Recycling {
    type Packet = Buf;
    fn take(&mut self, len: usize) -> Option<Buf> {
        Some(Buf(Pooled::take(len)))
    }
}

/// The receive and send buffers an open hands over, and the bitmap words.
type Bytes = Box<[u8]>;
type Words = Box<[u64]>;

/// A receive and a send buffer for one open.
fn buffers() -> (Bytes, Bytes) {
    (
        vec![0; 4096].into_boxed_slice(),
        vec![0; 4096].into_boxed_slice(),
    )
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

/// A host's memory: boxed bitmaps and pools, and each connection's 16
/// retransmission entries, 48 requests for IP, 32 notices and 48
/// deferred segments inline.
struct Mem;

impl Memory for Mem {
    type Packet = Buf;
    type Packets = Recycling;
    type Buffer = Bytes;
    type Bitmap = Words;
    type Sent = [fictionet_engine_tcp::send::Sent; 16];
    type Ip = [Option<ToIp<Buf>>; 48];
    type User = [Option<ToUser<Bytes>>; 32];
    type Deferred = [Option<fictionet_engine_tcp::rules::Raw<Buf>>; 48];
}

type Conn = TcpConnection<Mem>;

impl fictionet_engine_tcp::host::Memory for Mem {
    type Handle = Id;
    type Rows = FreeList<Row<Conn, Id>, Box<[Slot<Row<Conn, Id>>]>>;
    type Buckets = Box<[Bucket<Id>]>;
    type Spare = Box<[Option<Parts<Mem>>]>;
}

/// One connection's memory.
fn parts() -> Parts<Mem> {
    Parts {
        packets: Recycling,
        held: vec![0; 64].into_boxed_slice(),
        board: vec![0; 65].into_boxed_slice(),
        sent: [fictionet_engine_tcp::send::Sent::EMPTY; 16],
        ip: core::array::from_fn(|_| None),
        user: core::array::from_fn(|_| None),
        deferred: core::array::from_fn(|_| None),
    }
}

/// A host; its records' room is set where its memory is made (`host`).
type Host = Tcp<Net, Mem>;

/// How a segment crosses from one host to the other.
trait Wire {
    /// The row's name in the table.
    const NAME: &'static str;
    /// What waits on the wire.
    type Item;
    /// What a host's output puts on the wire, if anything.
    fn send(sent: Output<Buf>) -> Option<Self::Item>;
    /// What the other host is given.
    fn arrive(item: Self::Item) -> IpInput<Buf>;
    /// Everything `host` has for IP, onto the wire: pulled by value.
    fn drain(host: &mut Host, wire: &mut VecDeque<Self::Item>) {
        while let Some(s) = Source::<Output<Buf>>::next(host) {
            wire.extend(Self::send(s));
        }
    }
}

/// Segments handed over decoded, skipping the codecs.
struct Decoded;

impl Wire for Decoded {
    const NAME: &'static str = "fictionet";
    type Item = IpInput<Buf>;
    fn send(sent: Output<Buf>) -> Option<IpInput<Buf>> {
        wire(sent)
    }
    fn arrive(item: IpInput<Buf>) -> IpInput<Buf> {
        item
    }
    /// Each request read where it lies in its connection's queue
    /// (`Tcp::front`, then `discard`), not pulled out by value.
    fn drain(host: &mut Host, wire: &mut VecDeque<IpInput<Buf>>) {
        while let Some(s) = host.front() {
            wire.extend(wire_in_place(s));
            host.discard();
        }
    }
}

/// What the other host is given for a request read in place: its segment, decoded.
fn wire_in_place(sent: Front<'_, Buf>) -> Option<IpInput<Buf>> {
    let Front::Send {
        pair,
        request: ToIp::Segment { segment: out, .. },
        text,
        ..
    } = sent
    else {
        return None;
    };
    // What crosses owns the text read in place.
    let mut segment = out.clone();
    if !segment.payload.is_empty() {
        let mut bytes = text.0.to_vec();
        bytes.extend_from_slice(text.1);
        segment.payload = Payload::one(Piece::new(Buf(Pooled::copy_of(&bytes))));
    }
    Some(IpInput::Segment(Incoming {
        source: pair.local.address,
        destination: pair.remote.address,
        arrival: SegmentIn {
            source_port: pair.local.port,
            destination_port: pair.remote.port,
            arrival: Arrival {
                segment,
                broadcast_destination: false,
                source_valid: true,
                more: false,
                ce: false,
                return_route: None,
            },
            ip_options: Payload::empty(),
            mptcp: Mptcp::empty(),
        },
    }))
}

/// Segments written as IPv4 packets and read back, checksums included.
struct Encoded;

impl Wire for Encoded {
    const NAME: &'static str = "fictionet wire";
    type Item = Packet;
    fn send(sent: Output<Buf>) -> Option<Packet> {
        encode(sent)
    }
    fn arrive(packet: Packet) -> IpInput<Buf> {
        decode(packet)
    }
}

/// As `Encoded`, with each packet written from the request where it lies
/// in its connection's queue (`Tcp::front`, then `discard`), as a
/// reader that only writes the packet takes it.
struct EncodedInPlace;

impl Wire for EncodedInPlace {
    const NAME: &'static str = "fictionet wire in place";
    type Item = Packet;
    fn send(sent: Output<Buf>) -> Option<Packet> {
        encode(sent)
    }
    fn arrive(packet: Packet) -> IpInput<Buf> {
        decode(packet)
    }
    fn drain(host: &mut Host, wire: &mut VecDeque<Packet>) {
        while let Some(s) = host.front() {
            wire.extend(encode_in_place(s));
            host.discard();
        }
    }
}

/// The wire: what waits, taken in order and handed over as it is taken.
/// Kept across calls.
struct Feed<'a, W: Wire>(&'a mut VecDeque<W::Item>);

impl<W: Wire> Source<IpInput<Buf>> for Feed<'_, W> {
    fn next(&mut self) -> Option<IpInput<Buf>> {
        self.0.pop_front().map(W::arrive)
    }
}

struct Pair<const M: usize, const H: usize, W: Wire> {
    client: Box<Host>,
    server: Box<Host>,
    slots: Vec<(Id, Id)>,
    now: u64,
    next: usize,
    text: Buf,
    to_server: VecDeque<W::Item>,
    to_client: VecDeque<W::Item>,
}

fn host<const M: usize, const H: usize>(address: Address, seed: u8) -> Box<Host> {
    let settings = fictionet_engine_tcp::Config {
        nagle: false,
        timestamps_enabled: false,
        sack_enabled: false,
        ecn_enabled: false,
        scale_enabled: false,
        ..fictionet_engine_tcp::Config::default()
    };
    let config = HostConfig {
        ephemeral_low: 10000,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
    };
    let mut entropy = Stream::new([seed; 32]);
    let slots: Vec<Slot<Row<Conn, Id>>> = (0..M).map(|_| Slot::empty()).collect();
    let memory = Arenas {
        rows: FreeList::new(slots.into_boxed_slice()),
        buckets: vec![Bucket::empty(); H].into_boxed_slice(),
        spare: (0..M).map(|_| Some(parts())).collect(),
    };
    Box::new(Tcp::new(config, Net(address), settings, memory, &mut entropy).expect("valid"))
}

/// Gives `h` the command `c` and takes its first event: the answer to an
/// OPEN, or for a call whatever `h` tells first, which is not a refusal.
fn command(h: &mut Host, now: u64, c: Command<Id, Buf, Bytes>) -> Option<Event<Id, Bytes>> {
    let mut one = One(Some(c));
    let _ = SM::<Command<Id, Buf, Bytes>>::step(h, Time(now), &mut one);
    let event = Source::<Event<Id, Bytes>>::next(h);
    assert!(!matches!(
        event,
        Some(Told::Stream {
            notice: Notice::Refused(_),
            ..
        })
    ));
    event
}

/// What an OPEN names, the host choosing the rest.
const fn endpoint(port: u16, remote: Option<Socket>) -> Endpoint {
    Endpoint {
        address: None,
        port,
        remote,
        options: OpenOptions::kept(),
    }
}

fn wire(sent: Output<Buf>) -> Option<IpInput<Buf>> {
    let Output::Send { pair, request, .. } = sent else {
        return None;
    };
    match request {
        ToIp::Segment { segment: out, .. } => Some(IpInput::Segment(Incoming {
            source: pair.local.address,
            destination: pair.remote.address,
            arrival: SegmentIn {
                source_port: pair.local.port,
                destination_port: pair.remote.port,
                arrival: Arrival {
                    segment: out,
                    broadcast_destination: false,
                    source_valid: true,
                    more: false,
                    ce: false,
                    return_route: None,
                },
                ip_options: Payload::empty(),
                mptcp: Mptcp::empty(),
            },
        })),
        _ => None,
    }
}

impl<const M: usize, const H: usize, W: Wire> Pair<M, H, W> {
    fn new() -> Self {
        let mut client = host::<M, H>(A, 1);
        let mut server = host::<M, H>(B, 2);
        // One record in LISTEN per connection to come.
        for _ in 0..M {
            let listening = command(&mut server, 0, {
                let (receive, send) = buffers();
                Many::Listen {
                    endpoint: endpoint(80, None),
                    receive,
                    send,
                }
            });
            assert!(matches!(listening, Some(Told::Named { .. })));
        }
        let mut opened = Vec::new();
        for _ in 0..M {
            let remote = Socket {
                address: B,
                port: 80,
            };
            match command(&mut client, 0, {
                let (receive, send) = buffers();
                Many::Open {
                    endpoint: endpoint(0, Some(remote)),
                    receive,
                    send,
                }
            }) {
                Some(Told::Named { slot }) => {
                    opened.push((slot, client.pair(&slot).expect("a pair")));
                }
                _ => panic!("open"),
            }
        }
        let mut this = Self {
            client,
            server,
            slots: Vec::new(),
            now: 0,
            next: 0,
            text: Buf(Pooled::copy_of(&[7; 64])),
            to_server: VecDeque::with_capacity(64),
            to_client: VecDeque::with_capacity(64),
        };
        // Every application reads its connection's handshake notices.
        assert_eq!(this.settle(None), 0);
        for (mine, p) in opened {
            let theirs = SocketPair {
                local: p.remote,
                remote: p.local,
            };
            let there = this.server.find(&theirs).expect("the server's end");
            this.slots.push((mine, there));
        }
        this
    }

    /// Moves segments both ways until neither host sends; gives the octets
    /// the server's applications were given.
    /// The server's application on `reader` takes its ready text where it
    /// lies (it only counts it) and consumes it with a RECEIVE.
    fn settle(&mut self, reader: Option<Id>) -> usize {
        let mut delivered = 0;
        loop {
            if let Some(there) = reader {
                let (first, second) = self.server.readable(&there);
                let ready = first.len() + second.len();
                if ready > 0 {
                    let call = Call::Receive {
                        count: ready as u64,
                    };
                    let _ = command(
                        &mut self.server,
                        self.now,
                        Many::Stream { slot: there, call },
                    );
                    delivered += ready;
                }
            }
            W::drain(&mut self.client, &mut self.to_server);
            W::drain(&mut self.server, &mut self.to_client);
            while Source::<Event<Id, Bytes>>::next(&mut *self.server).is_some() {}
            while Source::<Event<Id, Bytes>>::next(&mut *self.client).is_some() {}
            if self.to_server.is_empty() && self.to_client.is_empty() {
                return delivered;
            }
            let now = Time(self.now);
            let _ = SM::<IpInput<Buf>>::step(
                &mut *self.server,
                now,
                &mut Feed::<W>(&mut self.to_server),
            );
            let _ = SM::<IpInput<Buf>>::step(
                &mut *self.client,
                now,
                &mut Feed::<W>(&mut self.to_client),
            );
        }
    }

    /// One 64-octet write on the next connection, carried to the end.
    fn segment(&mut self) -> usize {
        let (slot, there) = self.slots[self.next];
        self.next = (self.next + 1) % self.slots.len();
        self.now += 1;
        let call = Call::Send {
            data: Octets::new(self.text.clone()),
            params: SendParams::flags(false, true),
        };
        let _ = command(&mut self.client, self.now, Many::Stream { slot, call });
        self.settle(Some(there))
    }
}

fn ours<const M: usize, const H: usize, W: Wire>(bencher: Bencher<'_, '_>) {
    let mut pair = Pair::<M, H, W>::new();
    assert_eq!(pair.segment(), 64);
    Bench::new(bencher)
        .case(format!("{} N={M}", W::NAME))
        .items(1)
        .run(|| {
            let got = pair.segment();
            assert_eq!(got, 64);
            got
        });
}

// ---- wire: IPv4 and TCP written and read

/// A packet on the wire, from the world's pool.
type Packet = Pooled;

fn v4(address: Address) -> [u8; 4] {
    match address {
        Address::V4(a) => a.to_be_bytes(),
        Address::V6(_) => panic!("the hosts are IPv4"),
    }
}

/// The TCP checksum over `tcp`, its pseudo-header in one run.
fn checksum(source: [u8; 4], destination: [u8; 4], tcp: &[u8]) -> u16 {
    let len = u16::try_from(tcp.len()).expect("a segment").to_be_bytes();
    let [s0, s1, s2, s3] = source;
    let [d0, d1, d2, d3] = destination;
    let mut sum = Internet::new();
    sum.run(&[s0, s1, s2, s3, d0, d1, d2, d3, 0, 6, len[0], len[1]]);
    sum.run(tcp);
    sum.value()
}

/// A host's segment written as an IPv4 packet, both checksums set. Options
/// are written in place, as smoltcp does: no allocation.
#[inline(never)]
fn encode(sent: Output<Buf>) -> Option<Packet> {
    let Output::Send {
        pair,
        request: ToIp::Segment { segment: out, .. },
        ..
    } = sent
    else {
        return None;
    };
    Some(write_packet(pair, &out, (out.payload.bytes(), &[])))
}

/// As `encode`, from the request where it lies: nothing is moved.
#[inline(never)]
fn encode_in_place(sent: Front<'_, Buf>) -> Option<Packet> {
    let Front::Send {
        pair,
        request: ToIp::Segment { segment: out, .. },
        text,
        ..
    } = sent
    else {
        return None;
    };
    Some(write_packet(pair, out, text))
}

/// The packet for segment `p` of the connection on `pair`, with text
/// `text` (two pieces when it wraps in the sender's buffer).
#[inline(always)]
fn write_packet(pair: SocketPair, p: &Segment<Buf>, text: (&[u8], &[u8])) -> Packet {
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
        for block in &p.options.sack[..usize::from(p.options.sack_len)] {
            put(&block.left.to_be_bytes());
            put(&block.right.to_be_bytes());
        }
    }
    let options = &space[..len.next_multiple_of(4)];
    let tcp_len = 20 + options.len() + p.payload.len();
    let (source, destination) = (v4(pair.local.address), v4(pair.remote.address));
    let mut packet = Pooled::take(20 + tcp_len);
    let bytes = packet.as_mut();
    let ip = Ipv4 {
        traffic_class: 0,
        payload_length: u16::try_from(tcp_len).expect("a segment"),
        identification: 0,
        dont_fragment: true,
        more_fragments: false,
        fragment_offset: 0,
        ttl: 64,
        protocol: 6,
        source,
        destination,
        options: Span { start: 0, end: 0 },
    };
    assert_eq!(
        PutIpv4::new(ip, &[])
            .expect("a header")
            .emit(&mut bytes[..20]),
        (20, true)
    );
    let h = Header {
        source: pair.local.port,
        destination: pair.remote.port,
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
    let (header_len, done) = h.emitter(options).expect("a header").emit(&mut bytes[20..]);
    assert!(done);
    let at = 20 + header_len;
    bytes[at..at + text.0.len()].copy_from_slice(text.0);
    bytes[at + text.0.len()..].copy_from_slice(text.1);
    let check = checksum(source, destination, &bytes[20..]);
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

/// An IPv4 packet read and checked, as the host is given it. The text is
/// a view of the packet, not a copy.
#[inline(never)]
fn decode(packet: Packet) -> IpInput<Buf> {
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
            2 => {
                options.mss = Some(u16::from_be_bytes([packet[at + 2], packet[at + 3]]));
            }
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
            _ => panic!("unexpected TCP option"),
        }
        at += len;
    }
    let total = usize::from(ip.payload_length) + 20;
    let segment = |payload| Segment {
        seq: h.sequence,
        ack: h.acknowledgment,
        flags: h.flags,
        window: h.window,
        urgent: h.urgent_pointer,
        options,
        payload,
    };
    let segment = if end == packet.len() {
        segment(Payload::empty())
    } else {
        segment(Payload::one(piece_of(Buf(packet), end, total)))
    };
    IpInput::Segment(Incoming {
        source: Address::V4(u32::from_be_bytes(ip.source)),
        destination: Address::V4(u32::from_be_bytes(ip.destination)),
        arrival: SegmentIn {
            source_port: h.source,
            destination_port: h.destination,
            arrival: Arrival {
                segment,
                broadcast_destination: false,
                source_valid: true,
                more: false,
                ce: false,
                return_route: None,
            },
            ip_options: Payload::empty(),
            mptcp: Mptcp::empty(),
        },
    })
}

/// smoltcp's device: its loopback with the packets taken from the world's
/// pool. As the loopback for the `segment` rows (MTU 65535, checksums
/// off); with checksums on (smoltcp's defaults) and MTU 1500 for `wire`.
struct PooledWire {
    queue: VecDeque<Packet>,
    caps: DeviceCapabilities,
}

impl PooledWire {
    /// As smoltcp's `Loopback`.
    fn loopback() -> Self {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 65535;
        caps.checksum = ChecksumCapabilities::ignored();
        Self {
            queue: VecDeque::new(),
            caps,
        }
    }

    /// An IPv4 link: MTU 1500, every checksum written and checked.
    fn wire() -> Self {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = 1500;
        Self {
            queue: VecDeque::new(),
            caps,
        }
    }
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

impl Device for PooledWire {
    type RxToken<'a> = Receive;
    type TxToken<'a> = Transmit<'a>;
    fn capabilities(&self) -> DeviceCapabilities {
        self.caps.clone()
    }
    fn receive(&mut self, _: Instant) -> Option<(Receive, Transmit<'_>)> {
        let packet = self.queue.pop_front()?;
        Some((Receive(packet), Transmit(&mut self.queue)))
    }
    fn transmit(&mut self, _: Instant) -> Option<Transmit<'_>> {
        Some(Transmit(&mut self.queue))
    }
}

// ---- segment: smoltcp

struct Smol {
    iface: Interface,
    device: PooledWire,
    sockets: SocketSet<'static>,
    clients: Vec<SocketHandle>,
    servers: Vec<SocketHandle>,
    now: i64,
    next: usize,
}

impl Smol {
    fn new(n: usize, mut device: PooledWire) -> Self {
        let config = InterfaceConfig::new(HardwareAddress::Ip);
        let mut iface = Interface::new(config, &mut device, Instant::from_millis(0));
        iface.update_ip_addrs(|addrs| {
            addrs
                .push(IpCidr::new(IpAddress::v4(10, 0, 0, 1), 8))
                .expect("address");
        });
        let mut sockets = SocketSet::new(Vec::new());
        let mut servers = Vec::new();
        let mut clients = Vec::new();
        for _ in 0..n {
            let mut s = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 4096]),
                tcp::SocketBuffer::new(vec![0; 4096]),
            );
            s.set_nagle_enabled(false);
            s.set_ack_delay(None);
            s.listen(80).expect("listen");
            servers.push(sockets.add(s));
        }
        for i in 0..n {
            let mut c = tcp::Socket::new(
                tcp::SocketBuffer::new(vec![0; 4096]),
                tcp::SocketBuffer::new(vec![0; 4096]),
            );
            c.set_nagle_enabled(false);
            c.set_ack_delay(None);
            c.connect(
                iface.context(),
                (IpAddress::v4(10, 0, 0, 1), 80),
                10000 + u16::try_from(i).expect("port"),
            )
            .expect("connect");
            clients.push(sockets.add(c));
        }
        let mut this = Self {
            iface,
            device,
            sockets,
            clients,
            servers,
            now: 0,
            next: 0,
        };
        for _ in 0..(4 * n + 16) {
            this.poll();
        }
        for h in &this.clients {
            assert_eq!(
                this.sockets.get::<tcp::Socket<'_>>(*h).state(),
                tcp::State::Established
            );
        }
        // Pair each client with the server socket that took its connection,
        // once, so a write is read from exactly that socket.
        let mut paired = Vec::with_capacity(n);
        for c in &this.clients {
            let local = this
                .sockets
                .get::<tcp::Socket<'_>>(*c)
                .local_endpoint()
                .expect("bound");
            let server = *this
                .servers
                .iter()
                .find(|s| {
                    this.sockets
                        .get::<tcp::Socket<'_>>(**s)
                        .remote_endpoint()
                        .is_some_and(|r| r.port == local.port)
                })
                .expect("a server for each client");
            paired.push(server);
        }
        this.servers = paired;
        this
    }

    fn poll(&mut self) -> bool {
        self.iface.poll(
            Instant::from_millis(self.now),
            &mut self.device,
            &mut self.sockets,
        ) != smoltcp::iface::PollResult::None
    }

    fn segment(&mut self) -> usize {
        let i = self.next;
        self.next = (self.next + 1) % self.clients.len();
        self.now += 1;
        let sent = self
            .sockets
            .get_mut::<tcp::Socket<'_>>(self.clients[i])
            .send_slice(&[7u8; 64])
            .expect("send");
        assert_eq!(sent, 64);
        while self.poll() {}
        let mut delivered = 0;
        let s = self.sockets.get_mut::<tcp::Socket<'_>>(self.servers[i]);
        let mut buf = [0u8; 128];
        while let Ok(n) = s.recv_slice(&mut buf) {
            if n == 0 {
                break;
            }
            assert!(buf[..n].iter().all(|&b| b == 7));
            delivered += n;
        }
        while self.poll() {}
        delivered
    }
}

fn smol(bencher: Bencher<'_, '_>, name: &str, n: usize, device: PooledWire) {
    let mut s = Smol::new(n, device);
    assert_eq!(s.segment(), 64);
    Bench::new(bencher)
        .case(format!("{name} N={n}"))
        .items(1)
        .run(|| {
            let got = s.segment();
            assert_eq!(got, 64);
            got
        });
}

#[divan::bench]
fn segment_ours_1(bencher: Bencher<'_, '_>) {
    ours::<1, 2, Decoded>(bencher);
}

#[divan::bench]
fn segment_ours_64(bencher: Bencher<'_, '_>) {
    ours::<64, 128, Decoded>(bencher);
}

#[divan::bench]
fn segment_ours_512(bencher: Bencher<'_, '_>) {
    ours::<512, 1024, Decoded>(bencher);
}

#[divan::bench(args = [1, 64, 512])]
fn segment_smoltcp(bencher: Bencher<'_, '_>, n: usize) {
    smol(bencher, "smoltcp", n, PooledWire::loopback());
}

#[divan::bench]
fn wire_ours_1(bencher: Bencher<'_, '_>) {
    ours::<1, 2, Encoded>(bencher);
}

#[divan::bench]
fn wire_ours_64(bencher: Bencher<'_, '_>) {
    ours::<64, 128, Encoded>(bencher);
}

#[divan::bench]
fn wire_ours_512(bencher: Bencher<'_, '_>) {
    ours::<512, 1024, Encoded>(bencher);
}

#[divan::bench]
fn wire_in_place_1(bencher: Bencher<'_, '_>) {
    ours::<1, 2, EncodedInPlace>(bencher);
}

#[divan::bench]
fn wire_in_place_64(bencher: Bencher<'_, '_>) {
    ours::<64, 128, EncodedInPlace>(bencher);
}

#[divan::bench]
fn wire_in_place_512(bencher: Bencher<'_, '_>) {
    ours::<512, 1024, EncodedInPlace>(bencher);
}

#[divan::bench(args = [1, 64, 512])]
fn wire_smoltcp(bencher: Bencher<'_, '_>, n: usize) {
    smol(bencher, "smoltcp wire", n, PooledWire::wire());
}
