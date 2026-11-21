//! Many connections on two hosts that talk through these tests, and a peer
//! the tests play by hand: records in LISTEN, ephemeral ports, TIME-WAIT,
//! closed ports, a full pool, paths, and the parts the host is built from
//! (the index, the timer table) against plain models. Only what RFC 9293
//! requires is checked, never exact bytes the RFCs leave open.

use crate::send::Owed;
use std::boxed::Box;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;
use std::vec::Vec;

use crate::{
    CallError, Changes, Dscp, IcmpMessage, Mptcp, OpenOptions, Options, Options4, Payload, Report,
    Segment, State, TcpConnection, flags,
};
use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::pool::{FreeList, Id, Slot};
use fictionet_core::{Piece, SM, Source, Stream, Time};

use super::*;

/// Octets the engine and the test share.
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
        Some(Buf(Rc::from(std::vec![0u8; len])))
    }
}

struct Net {
    local: Vec<Address>,
}

impl Ip for Net {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        self.local.iter().any(|a| a.same(address))
    }
    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        self.local
            .iter()
            .copied()
            .find(|a| a.is_v4() == remote.is_v4())
    }
    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (1480, 1480)
    }
}

/// The receive and send buffers an open hands over.
type Bytes = Vec<u8>;

/// A receive and a send buffer for one open.
fn buffers() -> (Bytes, Bytes) {
    (std::vec![0; 8192], std::vec![0; 8192])
}

/// The tests' memory: vectors and a boxed pool of records.
struct Mem;

impl crate::Memory for Mem {
    type Packet = Buf;
    type Packets = Heap;
    type Buffer = Bytes;
    type Bitmap = Vec<u64>;
    type Sent = Vec<crate::send::Sent>;
    type Ip = Vec<Option<Owed<Self::Packet>>>;
    type User = Vec<Option<crate::Event<Self>>>;
    type Deferred = Vec<Option<crate::rules::Raw<Buf>>>;
}

type Conn = TcpConnection<Mem>;

impl super::Memory for Mem {
    type Handle = Id;
    type Rows = FreeList<Row<Conn, Id>, Box<[Slot<Row<Conn, Id>>]>>;
    type Buckets = Box<[Bucket<Id>]>;
    type Spare = Vec<Option<Parts<Mem>>>;
}

type Host = Tcp<Net, Mem>;

/// One connection's memory: 32 retransmission entries, 48 requests for
/// IP, 32 notices and 48 deferred segments.
fn parts() -> Parts<Mem> {
    Parts {
        packets: Heap,
        held: std::vec![0; 128],
        board: std::vec![0; 129],
        sent: std::vec![crate::send::Sent::EMPTY; 32],
        ip: (0..48).map(|_| None).collect(),
        user: (0..32).map(|_| None).collect(),
        deferred: (0..48).map(|_| None).collect(),
    }
}

const A: Address = Address::V4(0x0a00_0001);
const B: Address = Address::V4(0x0a00_0002);
const C: Address = Address::V4(0x0a00_0003);

fn config() -> HostConfig {
    HostConfig {
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        reset_closed: true,
        recovery: false,
        ttl: 64,
    }
}

fn settings() -> crate::Config {
    crate::Config::default()
}

fn memory(records: usize) -> Arenas<Mem> {
    let slots: Vec<Slot<Row<Conn, Id>>> = (0..records).map(|_| Slot::empty()).collect();
    let buckets = (2 * records).next_power_of_two();
    Arenas {
        rows: FreeList::new(slots.into_boxed_slice()),
        buckets: std::vec![Bucket::empty(); buckets].into_boxed_slice(),
        spare: (0..records).map(|_| Some(parts())).collect(),
    }
}

/// What a host told of one slot, as the tests read it.
#[derive(Debug)]
enum Seen {
    Opened(SocketPair),
    Readable(u64),
    Writable(usize),
    Report(Report),
    Mptcp(Vec<u8>),
    Refused(CallError),
    Closed { receive: Bytes, send: Bytes },
}

/// Every reason an OPEN is refused for.
const OPEN_ERRORS: [OpenError; 10] = [
    OpenError::AddressNotLocal,
    OpenError::NoPort,
    OpenError::InUse,
    OpenError::NoEphemeral,
    OpenError::NoRoom,
    OpenError::BadRemote,
    OpenError::NoSource,
    OpenError::Refused,
    OpenError::Resources,
    OpenError::NoRemote,
];

/// A SEND of `bytes` with PUSH.
fn send(bytes: &[u8]) -> Call<Mem> {
    streams::Call::Send {
        data: octets(bytes),
        params: SendParams::flags(false, true),
    }
}

/// An endpoint with OPEN's other parameters left to the host.
const fn endpoint(address: Option<Address>, port: u16, remote: Option<Socket>) -> Endpoint {
    Endpoint {
        remote_broadcast: false,
        address,
        port,
        remote,
        route: None,
        options: OpenOptions::kept(),
    }
}

/// A host and the events it gave, kept by record.
struct Side {
    host: Box<Host>,
    seen: Vec<(Id, Seen)>,
}

impl Side {
    fn new(addresses: &[Address], seed: u8, records: usize) -> Self {
        Self::with(addresses, seed, records, config())
    }

    fn with(addresses: &[Address], seed: u8, records: usize, config: HostConfig) -> Self {
        let mut entropy = Stream::new([seed; 32]);
        let net = Net {
            local: addresses.to_vec(),
        };
        let host = Host::new(config, net, settings(), memory(records), &mut entropy)
            .expect("valid settings");
        Self {
            host: Box::new(host),
            seen: Vec::new(),
        }
    }

    /// Pulls every event the host holds.
    fn pull(&mut self) {
        while let Some(event) = Source::<Event<Mem>>::next(&mut *self.host) {
            let (slot, seen) = match event {
                streams::Event::Opened { slot, peer } => (slot, Seen::Opened(peer)),
                streams::Event::Writable { slot, room } => (slot, Seen::Writable(room)),
                streams::Event::Closed {
                    slot,
                    receive,
                    send,
                } => (slot, Seen::Closed { receive, send }),
                streams::Event::Stream { slot, notice } => match notice {
                    streams::Notice::Readable { ready } => (slot, Seen::Readable(ready)),
                    streams::Notice::Report(Fact::Report(r)) => (slot, Seen::Report(r)),
                    streams::Notice::Report(Fact::Mptcp(m)) => {
                        (slot, Seen::Mptcp(m.octets().to_vec()))
                    }
                    streams::Notice::Refused(e) => (slot, Seen::Refused(e)),
                },
                _ => panic!("an answer no command waited for"),
            };
            self.seen.push((slot, seen));
        }
    }

    /// Every event record `slot` gave, in order, taken from the log.
    fn notices(&mut self, slot: Id) -> Vec<Seen> {
        self.pull();
        let mut mine = Vec::new();
        let mut rest = Vec::new();
        for (s, n) in self.seen.drain(..) {
            if s == slot {
                mine.push(n);
            } else {
                rest.push((s, n));
            }
        }
        self.seen = rest;
        mine
    }

    /// The text record `slot` has ready, read where it lies and taken
    /// with a RECEIVE.
    fn data(&mut self, slot: Id) -> Vec<u8> {
        let (first, second) = self.host.readable(&slot);
        let mut out = first.to_vec();
        out.extend_from_slice(second);
        if !out.is_empty() {
            let count = out.len() as u64;
            let taken = self.call(0, slot, streams::Call::Receive { count });
            assert_eq!(taken, Ok(()));
        }
        out
    }

    /// Gives the host `c`, which it takes.
    fn command(&mut self, now: u64, c: Command<Mem>) {
        self.pull();
        let mut feed = Feed(VecDeque::from([c]));
        let _ = SM::<Command<Mem>>::step(&mut *self.host, Time(now), &mut feed);
        assert!(feed.0.is_empty(), "the command was taken");
    }

    /// The answer to an OPEN: the slot it made, or why none, read from the
    /// host's counts of refusals.
    fn named(&mut self, now: u64, c: Command<Mem>) -> Result<Id, OpenError> {
        let before = self.host.refusals;
        self.command(now, c);
        match self.host.answer.take() {
            Some(streams::Event::Named { slot }) => Ok(slot),
            Some(streams::Event::Refused { receive, send }) => {
                assert_eq!(
                    (receive.len(), send.len()),
                    (8192, 8192),
                    "the buffers back"
                );
                let why: Vec<OpenError> = OPEN_ERRORS
                    .into_iter()
                    .filter(|e| self.host.refusals(*e) != before[e.index()])
                    .collect();
                assert_eq!(why.len(), 1, "one refusal counted");
                Err(why[0])
            }
            _ => panic!("not an answer to an OPEN"),
        }
    }

    fn try_listen(&mut self, address: Option<Address>, port: u16) -> Result<Id, OpenError> {
        let (receive, send) = buffers();
        self.named(
            0,
            streams::Command::Listen {
                endpoint: endpoint(address, port, None),
                receive,
                send,
            },
        )
    }

    fn listen(&mut self, address: Option<Address>, port: u16) -> Id {
        self.try_listen(address, port).expect("listening")
    }

    fn open(&mut self, now: u64, port: u16, remote: Socket) -> Result<(Id, SocketPair), OpenError> {
        let (receive, send) = buffers();
        let slot = self.named(
            now,
            streams::Command::Open {
                endpoint: endpoint(None, port, Some(remote)),
                receive,
                send,
            },
        )?;
        Ok((slot, self.host.pair(&slot).expect("a pair")))
    }

    /// A call on `slot`: taken, or refused because no record has the slot.
    fn call(&mut self, now: u64, slot: Id, call: Call<Mem>) -> Result<(), CallError> {
        self.command(now, streams::Command::Stream { slot, call });
        assert!(self.host.parked.is_none(), "the call was carried out");
        match self.host.answer.take() {
            None => Ok(()),
            Some(streams::Event::Stream {
                notice: streams::Notice::Refused(e),
                ..
            }) => Err(e),
            _ => panic!("not an answer to a call"),
        }
    }

    fn deliver(&mut self, now: u64, inputs: Vec<IpUp<Mem>>) {
        let mut feed = Feed(VecDeque::from(inputs));
        let _ = SM::<IpUp<Mem>>::step(&mut *self.host, Time(now), &mut feed);
        assert!(feed.0.is_empty());
    }

    /// Every request the host has for IP, pulled by value.
    fn sent(&mut self) -> Vec<Sent> {
        let mut out = Vec::new();
        while let Some(output) = Source::<IpRequest<Mem>>::next(&mut *self.host) {
            out.push(Sent { output });
        }
        out
    }

    fn state(&self, slot: Id) -> Option<State> {
        self.host.state(&slot)
    }

    fn slot(&self, pair: &SocketPair) -> Id {
        self.host.find(pair).expect("a connection on the pair")
    }
}

/// The octets a segment's options take on the wire (RFC 9293 section
/// 3.1; RFC 7323 sections 2.2 and 3.2; RFC 2018 sections 2 and 3), padded
/// to a multiple of four.
fn option_octets(options: &Options) -> usize {
    let mut n = 0;
    if options.mss.is_some() {
        n += 4;
    }
    if options.window_scale.is_some() {
        n += 3;
    }
    if options.timestamps.is_some() {
        n += 10;
    }
    if options.sack_permitted {
        n += 2;
    }
    if options.sack_len > 0 {
        n += 2 + 8 * usize::from(options.sack_len);
    }
    n.div_ceil(4) * 4
}

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

/// A feed that shows its items in place.
struct Shown<T>(VecDeque<T>);

impl<T> Source<T> for Shown<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
    fn front(&self) -> Option<&T> {
        self.0.front()
    }
    fn discard(&mut self) {
        let _ = self.0.pop_front();
    }
}

/// A request for IP.
struct Sent {
    output: IpRequest<Mem>,
}

impl Sent {
    /// The segment a SEND carries.
    fn segment(&self) -> Option<&Segment<Buf>> {
        match &self.output {
            datagrams::Request::Send(send) => Some(&send.payload.segment),
            _ => None,
        }
    }

    /// The SEND, if the request is one.
    fn send(&self) -> Option<&IpSend<Mem>> {
        match &self.output {
            datagrams::Request::Send(send) => Some(send),
            _ => None,
        }
    }

    /// The socket pair of a SEND's segment, seen from its sender: the
    /// addresses of the SEND and the ports of the segment.
    fn pair(&self) -> Option<SocketPair> {
        match &self.output {
            datagrams::Request::Send(send) => Some(SocketPair {
                local: Socket {
                    address: send.source,
                    port: send.payload.segment.source_port,
                },
                remote: Socket {
                    address: send.destination,
                    port: send.payload.segment.destination_port,
                },
            }),
            _ => None,
        }
    }

    /// The MPTCP options a SEND's segment carries.
    fn mptcp(&self) -> Mptcp {
        match self.segment() {
            Some(segment) => segment.mptcp,
            None => Mptcp::empty(),
        }
    }
}

/// A SEND's segment as it arrives at its destination.
fn arriving(sent: Sent) -> Option<IpUp<Mem>> {
    match sent.output {
        datagrams::Request::Send(send) => Some(datagrams::Up::Upward(Upward::Transport {
            protocol: PROTOCOL,
            d: Incoming::<Mem> {
                options: Options4::NONE,
                source: send.source,
                destination: send.destination,
                arrival: datagrams::Arrival {
                    segment: send.payload.segment,
                    broadcast_destination: false,
                    source_valid: true,
                    more: false,
                    ce: false,
                    return_route: None,
                },
            },
        })),
        _ => None,
    }
}

/// Moves segments both ways until neither host sends.
fn exchange(a: &mut Side, b: &mut Side, now: u64) {
    for _ in 0..1000 {
        let from_a: Vec<_> = a.sent().into_iter().filter_map(arriving).collect();
        let from_b: Vec<_> = b.sent().into_iter().filter_map(arriving).collect();
        if from_a.is_empty() & from_b.is_empty() {
            return;
        }
        b.deliver(now, from_a);
        a.deliver(now, from_b);
    }
    panic!("the hosts never settled");
}

fn octets(bytes: &[u8]) -> Octets<Buf> {
    Octets::new(Buf(Rc::from(bytes)))
}

/// A segment from the peer the tests play; `from` puts its ports.
fn peer(seq: u32, ack: Option<u32>, bits: u8, payload: &[u8]) -> Segment<Buf> {
    Segment {
        source_port: 0,
        destination_port: 0,
        seq,
        ack: ack.unwrap_or(0),
        flags: bits | if ack.is_some() { flags::ACK } else { 0 },
        window: 65535,
        urgent: 0,
        options: Options::absent(),
        mptcp: Mptcp::empty(),
        payload: if payload.is_empty() {
            Payload::empty()
        } else {
            Payload::one(Piece::new(Buf(Rc::from(payload))))
        },
    }
}

/// The segment `s` from `source`'s `port` to `to`'s `to_port`.
fn from(source: Address, port: u16, to: Address, to_port: u16, s: Segment<Buf>) -> IpUp<Mem> {
    let segment = Segment {
        source_port: port,
        destination_port: to_port,
        ..s
    };
    datagrams::Up::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d: Incoming::<Mem> {
            options: Options4::NONE,
            source,
            destination: to,
            arrival: datagrams::Arrival {
                segment,
                broadcast_destination: false,
                source_valid: true,
                more: false,
                ce: false,
                return_route: None,
            },
        },
    })
}

fn mirror(p: &SocketPair) -> SocketPair {
    SocketPair {
        local: p.remote,
        remote: p.local,
    }
}

const SERVER: Socket = Socket {
    address: B,
    port: 80,
};

#[test]
fn many_connections_carry_their_own_bytes() {
    let mut a = Side::new(&[A], 1, 64);
    let mut b = Side::new(&[B], 2, 64);
    // One record in LISTEN per connection to come, as a backlog is.
    for _ in 0..50 {
        b.listen(None, 80);
    }
    let mut opened = Vec::new();
    for _ in 0..50 {
        opened.push(a.open(0, 0, SERVER).expect("a connection"));
    }
    exchange(&mut a, &mut b, 0);
    assert_eq!(a.host.records(), 50);
    assert_eq!(b.host.records(), 50);
    for (slot, p) in &opened {
        assert_eq!(a.state(*slot), Some(State::Established));
        assert_eq!(b.state(b.slot(&mirror(p))), Some(State::Established));
        assert!((49152..=65535).contains(&p.local.port));
    }
    // Ephemeral ports are all different (RFC 6056 section 2.2).
    let mut ports: Vec<u16> = opened.iter().map(|(_, p)| p.local.port).collect();
    ports.sort_unstable();
    ports.dedup();
    assert_eq!(ports.len(), 50);
    for (i, (slot, _)) in opened.iter().enumerate() {
        let text = std::format!("connection {i} says hello");
        assert_eq!(a.call(1, *slot, send(text.as_bytes())), Ok(()));
    }
    exchange(&mut a, &mut b, 1);
    for (i, (_, p)) in opened.iter().enumerate() {
        let text = std::format!("connection {i} says hello");
        let there = b.slot(&mirror(p));
        assert_eq!(b.data(there), text.as_bytes());
    }
}

#[test]
fn a_syn_with_no_record_in_listen_is_reset() {
    let mut a = Side::new(&[A], 3, 8);
    let mut b = Side::new(&[B], 4, 8);
    b.listen(None, 80);
    let (first, _) = a.open(0, 0, SERVER).expect("a connection");
    let (second, _) = a.open(0, 0, SERVER).expect("a connection");
    exchange(&mut a, &mut b, 0);
    // The one record in LISTEN became the first connection; the second SYN
    // found none and was answered with a reset (RFC 9293 section 3.10.7.1).
    assert_eq!(a.state(first), Some(State::Established));
    assert!(
        a.notices(second)
            .iter()
            .any(|n| matches!(n, Seen::Report(Report::Aborted)))
    );
    assert_eq!(b.host.records(), 1);
}

#[test]
fn listening_on_an_address_and_on_any() {
    let mut a = Side::new(&[A], 5, 8);
    let mut b = Side::new(&[B, C], 6, 8);
    let specific = b.listen(Some(C), 80);
    let any = b.listen(None, 80);
    let to_c = Socket {
        address: C,
        port: 80,
    };
    a.open(0, 0, SERVER).expect("to B");
    a.open(0, 0, to_c).expect("to C");
    exchange(&mut a, &mut b, 0);
    // The most specific record takes each SYN.
    assert_eq!(b.host.pair(&specific).map(|p| p.local.address), Some(C));
    assert_eq!(b.host.pair(&any).map(|p| p.local.address), Some(B));
    // A record in LISTEN on an address that is not the host's is refused.
    assert_eq!(b.try_listen(Some(A), 81), Err(OpenError::AddressNotLocal));
}

#[test]
fn closed_port_answers_with_reset() {
    let mut b = Side::new(&[B], 7, 4);
    // No ACK: <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>.
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 99, peer(500, None, flags::SYN, &[]))],
    );
    let out = b.sent();
    assert_eq!(out.len(), 1);
    let Some(o) = out[0].segment() else {
        panic!("a reset")
    };
    assert!(o.flags & flags::RST != 0);
    assert_eq!(o.ack, 501);
    assert_eq!(out[0].pair().map(|p| p.remote.port), Some(3000));
    // With ACK: <SEQ=SEG.ACK><CTL=RST>.
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 99, peer(7, Some(4242), 0, b"x"))],
    );
    let out = b.sent();
    let Some(o) = out[0].segment() else {
        panic!("a reset")
    };
    assert_eq!(o.seq, 4242);
    assert_eq!(o.flags & flags::ACK, 0);
    // A reset is never answered.
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 99, peer(7, None, flags::RST, &[]))],
    );
    assert!(b.sent().is_empty());
    assert_eq!(b.host.records(), 0);
}

#[test]
fn a_record_in_listen_ignores_resets_and_resets_acks() {
    let mut b = Side::new(&[B], 8, 4);
    let listening = b.listen(None, 80);
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 80, peer(7, None, flags::RST, &[]))],
    );
    assert!(b.sent().is_empty());
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 80, peer(7, Some(99), 0, &[]))],
    );
    let out = b.sent();
    assert_eq!(out.len(), 1);
    let Some(o) = out[0].segment() else {
        panic!("a reset")
    };
    assert_eq!(o.seq, 99);
    assert!(o.flags & flags::RST != 0);
    // The record is still in LISTEN and still takes a SYN.
    assert_eq!(b.state(listening), Some(State::Listen));
    b.deliver(
        0,
        std::vec![from(A, 3001, B, 80, peer(1000, None, flags::SYN, &[]))],
    );
    assert_eq!(b.state(listening), Some(State::SynReceived));
}

#[test]
fn a_reset_in_syn_received_returns_the_record_to_listen() {
    let mut b = Side::new(&[B], 9, 4);
    let slot = b.listen(None, 80);
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 80, peer(1000, None, flags::SYN, &[]))],
    );
    assert_eq!(syn_acks(b.sent()), 1);
    assert_eq!(b.state(slot), Some(State::SynReceived));
    // RFC 9293 section 3.10.7.4: a reset in the window, in SYN-RECEIVED
    // after a passive OPEN, returns the connection to LISTEN.
    let rst = peer(1001, None, flags::RST, &[]);
    b.deliver(0, std::vec![from(A, 3000, B, 80, rst)]);
    assert_eq!(b.state(slot), Some(State::Listen));
    assert_eq!(b.host.pair(&slot), None);
    // It takes the next SYN, from another peer.
    b.deliver(
        0,
        std::vec![from(C, 4000, B, 80, peer(5000, None, flags::SYN, &[]))],
    );
    assert_eq!(b.state(slot), Some(State::SynReceived));
    assert_eq!(b.host.pair(&slot).map(|p| p.remote.address), Some(C));
}

/// How many SYN,ACK segments `out` holds.
fn syn_acks(out: Vec<Sent>) -> usize {
    out.iter()
        .filter(|s| match s.segment() {
            Some(o) => o.flags & (flags::SYN | flags::ACK) == flags::SYN | flags::ACK,
            None => false,
        })
        .count()
}

#[test]
fn time_wait_holds_the_pair_then_frees_it() {
    let mut a = Side::new(&[A], 11, 4);
    let mut b = Side::new(&[B], 12, 4);
    b.listen(None, 80);
    let (slot, pair) = a.open(0, 50000, SERVER).expect("connection");
    exchange(&mut a, &mut b, 0);
    assert_eq!(a.call(1, slot, streams::Call::Close), Ok(()));
    exchange(&mut a, &mut b, 1);
    let there = b.slot(&mirror(&pair));
    assert_eq!(b.call(2, there, streams::Call::Close), Ok(()));
    exchange(&mut a, &mut b, 2);
    assert_eq!(a.state(slot), Some(State::TimeWait));
    assert!(
        b.notices(there)
            .iter()
            .any(|n| matches!(n, Seen::Report(Report::ClosedNormally)))
    );
    assert_eq!(b.host.records(), 0);
    assert_eq!(
        b.call(2, there, streams::Call::Close),
        Err(CallError::ConnectionDoesNotExist)
    );
    // The pair is taken while it waits.
    assert_eq!(a.open(3, 50000, SERVER), Err(OpenError::InUse));
    // After 2 MSL the connection closes and the port can be used again.
    let wake = a.host.wake().expect("TIME-WAIT has a deadline");
    assert!(wake.0 <= 2 + 240_000);
    a.deliver(300_000, Vec::new());
    assert!(
        a.notices(slot)
            .iter()
            .any(|n| matches!(n, Seen::Report(Report::ClosedNormally)))
    );
    assert_eq!(a.state(slot), None);
    b.listen(None, 80);
    let (again, _) = a.open(300_001, 50000, SERVER).expect("the port again");
    exchange(&mut a, &mut b, 300_001);
    assert_eq!(a.state(again), Some(State::Established));
}

#[test]
fn a_syn_without_a_free_slot_finds_no_record_in_listen() {
    let mut b = Side::new(&[B], 13, 1);
    b.listen(None, 80);
    // The pool is full: no second record.
    assert_eq!(b.try_listen(None, 81), Err(OpenError::NoRoom));
    assert_eq!(
        b.open(
            0,
            0,
            Socket {
                address: A,
                port: 9
            }
        ),
        Err(OpenError::NoRoom)
    );
}

#[test]
fn the_slot_names_one_record_for_its_whole_life() {
    let mut a = Side::new(&[A], 14, 1);
    let (slot, _) = a
        .open(
            0,
            0,
            Socket {
                address: B,
                port: 80,
            },
        )
        .expect("an open");
    assert_eq!(a.call(0, slot, streams::Call::Abort), Ok(()));
    // Collected once what it holds for IP and for the application is taken.
    assert_eq!(a.state(slot), Some(State::Closed));
    let _ = a.sent();
    // The buffers its open handed over come back.
    assert!(
        a.notices(slot)
            .iter()
            .any(|n| matches!(n, Seen::Closed { receive, send } if receive.len() == 8192 && send.len() == 8192))
    );
    assert_eq!(a.state(slot), None);
    // The slot's memory serves a new record; the old handle names nothing.
    let (next, _) = a
        .open(
            0,
            0,
            Socket {
                address: B,
                port: 81,
            },
        )
        .expect("an open");
    assert_ne!(next, slot);
    assert_eq!(
        a.call(0, slot, streams::Call::Abort),
        Err(CallError::ConnectionDoesNotExist)
    );
}

/// An ICMP error from IP quoting a segment from `local` to `remote`, as
/// the shared `TransportError` record: an IPv4 header and the ports that
/// begin the quoted TCP header.
fn icmp_about(local: Socket, remote: Socket, kind: u8, code: u8) -> IpUp<Mem> {
    let v4 = |a: Address| match a {
        Address::V4(x) => x.to_be_bytes(),
        Address::V6(_) => panic!("an IPv4 address"),
    };
    let mut header = std::vec![0u8; 20];
    header[0] = 0x45;
    header[9] = 6;
    header[12..16].copy_from_slice(&v4(local.address));
    header[16..20].copy_from_slice(&v4(remote.address));
    let mut quoted = std::vec![0u8; 8];
    quoted[0..2].copy_from_slice(&local.port.to_be_bytes());
    quoted[2..4].copy_from_slice(&remote.port.to_be_bytes());
    let empty = Buf(Rc::from(std::vec![]));
    datagrams::Up::Upward(Upward::Error {
        protocol: PROTOCOL,
        e: datagrams::TransportError {
            control: datagrams::Control {
                source: remote.address,
                destination: local.address,
                hop_limit: 64,
                fragment_header: false,
                header: empty.clone(),
                spec_dest: Some(local.address),
                bytes: empty,
            },
            protocol: 6,
            original_header: Buf(Rc::from(header)),
            quoted: Buf(Rc::from(quoted)),
            message: IcmpMessage {
                kind,
                code,
                rest: [0; 4],
            },
        },
    })
}

/// RFC 9293 section 3.9.2.2: an ICMP error reaches the connection on the
/// pair its quote names, which reports it (MUST-47, an ICMP error message
/// arrived); one whose quote names no connection reaches none.
#[test]
fn an_icmp_error_reaches_the_connection_its_quote_names() {
    let mut a = Side::new(&[A], 30, 8);
    let mut b = Side::new(&[B], 31, 8);
    b.listen(None, 80);
    let (slot, pair) = a.open(0, 0, SERVER).expect("an open");
    exchange(&mut a, &mut b, 0);
    let _ = a.notices(slot);
    a.deliver(1, std::vec![icmp_about(pair.local, pair.remote, 3, 1)]);
    assert!(a.notices(slot).iter().any(|n| matches!(
        n,
        Seen::Report(Report::Icmp(e)) if !e.ipv6 && e.kind == 3 && e.code == 1
    )));
    assert_eq!(a.host.drops(DropReason::NoConnection), 0);
    let other = Socket {
        address: pair.local.address,
        port: pair.local.port.wrapping_add(1),
    };
    a.deliver(2, std::vec![icmp_about(other, pair.remote, 3, 1)]);
    assert_eq!(a.host.drops(DropReason::NoConnection), 1);
    assert!(a.notices(slot).is_empty());
}

#[test]
fn a_path_mtu_reaches_every_connection_on_the_path_and_no_other() {
    let mut a = Side::new(&[A], 15, 16);
    let mut b = Side::new(&[B], 16, 16);
    let mut c = Side::new(&[C], 17, 16);
    for _ in 0..3 {
        b.listen(None, 80);
        c.listen(None, 80);
    }
    let to_c = Socket {
        address: C,
        port: 80,
    };
    let mut on_b = Vec::new();
    for _ in 0..3 {
        on_b.push(a.open(0, 0, SERVER).expect("to B").0);
        a.open(0, 0, to_c).expect("to C");
    }
    // Two hosts: move segments by destination.
    for _ in 0..20 {
        let out: Vec<_> = a
            .sent()
            .into_iter()
            .filter_map(|s| {
                let to = s.pair()?.remote.address;
                arriving(s).map(|i| (to, i))
            })
            .collect();
        let (to_b, to_c): (Vec<_>, Vec<_>) = out.into_iter().partition(|(to, _)| to.same(&B));
        b.deliver(0, to_b.into_iter().map(|(_, i)| i).collect());
        c.deliver(0, to_c.into_iter().map(|(_, i)| i).collect());
        let back: Vec<_> = b
            .sent()
            .into_iter()
            .chain(c.sent())
            .filter_map(arriving)
            .collect();
        if back.is_empty() {
            break;
        }
        a.deliver(0, back);
    }
    let _ = a.sent();
    a.deliver(
        1,
        std::vec![datagrams::Up::PathMtu {
            protocol: PROTOCOL,
            notice: PathNotice {
                source: A,
                destination: B,
                tos: 0,
                mtu: 600,
            },
        }],
    );
    // Each connection to B sends its next segment within the new MTU; the
    // connections to C do not hear of it.
    for slot in &on_b {
        assert_eq!(a.call(2, *slot, send(&[7u8; 2000])), Ok(()));
    }
    // Every connection to B sent text, and each segment, with the IPv4 and
    // TCP headers and its options, fits in 600 octets.
    let mut heard = BTreeMap::new();
    for s in a.sent() {
        if let (Some(o), Some(pair)) = (s.segment(), s.pair()) {
            assert!(
                40 + option_octets(&o.options) + o.payload.len() <= 600,
                "every connection on the path heard"
            );
            if !o.payload.is_empty() & pair.remote.address.same(&B) {
                heard.insert(pair.local.port, ());
            }
        }
    }
    assert_eq!(heard.len(), on_b.len());
    assert_eq!(a.host.drops(DropReason::NoConnection), 0);
    a.deliver(
        3,
        std::vec![datagrams::Up::PathMtu {
            protocol: PROTOCOL,
            notice: PathNotice {
                source: A,
                destination: Address::V4(0x0a00_0009),
                tos: 0,
                mtu: 600,
            },
        }],
    );
    assert_eq!(a.host.drops(DropReason::NoConnection), 1);
}

#[test]
fn a_call_its_record_cannot_take_stays_with_a_source_that_shows_it() {
    let mut a = Side::new(&[A], 18, 4);
    let mut b = Side::new(&[B], 19, 4);
    b.listen(None, 80);
    let (slot, _) = a.open(0, 0, SERVER).expect("an open");
    exchange(&mut a, &mut b, 0);
    // Fill the send buffer without letting acknowledgments back.
    let write = |n: usize| send(&std::vec![1u8; n]);
    assert_eq!(a.call(1, slot, write(8192)), Ok(()));
    let mut feed = Shown(VecDeque::from([streams::Command::Stream {
        slot,
        call: write(100),
    }]));
    let _ = SM::<Command<Mem>>::step(&mut *a.host, Time(1), &mut feed);
    assert_eq!(feed.0.len(), 1, "the write waits with its source");
    assert!(a.host.parked.is_none() & a.host.answer.is_none());
    // Once the peer acknowledges, it is taken.
    exchange(&mut a, &mut b, 2);
    let held = |a: &Side| a.host.rows.get(&slot).map(|r| r.engine.unacknowledged());
    let before = held(&a).expect("the connection");
    let _ = SM::<Command<Mem>>::step(&mut *a.host, Time(2), &mut feed);
    assert!(feed.0.is_empty());
    assert!(a.host.parked.is_none() & a.host.answer.is_none());
    assert_eq!(
        held(&a),
        Some(before + 100),
        "the write is in the send buffer"
    );
}

#[test]
fn recover_forgets_everything_and_keeps_quiet() {
    let mut a = Side::new(&[A], 20, 8);
    let mut b = Side::new(&[B], 21, 8);
    b.listen(None, 80);
    b.listen(None, 81);
    a.open(0, 0, SERVER).expect("an open");
    exchange(&mut a, &mut b, 0);
    b.host.recover(Time(5));
    assert_eq!(b.host.records(), 0);
    assert_eq!(b.host.wake(), None);
    // Quiet for one MSL: segments are not taken, opens are refused.
    b.deliver(
        6,
        std::vec![from(A, 3000, B, 99, peer(500, None, flags::SYN, &[]))],
    );
    assert!(b.sent().is_empty());
    assert_eq!(
        b.open(
            6,
            0,
            Socket {
                address: A,
                port: 9
            }
        ),
        Err(OpenError::Resources)
    );
    // The memory serves new records.
    b.deliver(200_000, Vec::new());
    b.listen(None, 80);
    assert_eq!(b.host.records(), 1);
}

#[test]
fn a_hundred_thousand_records_in_listen_cost_a_segment_what_one_does() {
    let mut b = Side::new(&[B], 22, 100_000);
    for port in 1..=50_000u16 {
        b.listen(None, port);
        b.listen(Some(B), port);
    }
    assert_eq!(b.host.records(), 100_000);
    // A SYN to the last port finds its record by the index.
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 50_000, peer(9, None, flags::SYN, &[]))],
    );
    assert_eq!(syn_acks(b.sent()), 1);
    // A SYN to a port with no record is reset.
    b.deliver(
        0,
        std::vec![from(A, 3000, B, 60_000, peer(9, None, flags::SYN, &[]))],
    );
    assert_eq!(b.sent().len(), 1);
}

// ---- The parts against plain models.

/// A record with no connection in it, for the parts' tests.
type Bare = Row<(), Id>;

fn bare_pool(n: usize) -> FreeList<Bare, Box<[Slot<Bare>]>> {
    let slots: Vec<Slot<Bare>> = (0..n).map(|_| Slot::empty()).collect();
    FreeList::new(slots.into_boxed_slice())
}

/// A small deterministic generator for the model tests.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
}

fn churn_pair(i: u64) -> SocketPair {
    SocketPair {
        local: Socket {
            address: B,
            port: 80,
        },
        remote: Socket {
            address: Address::V4(0x0b00_0000 | (i as u32 % 7)),
            port: (i % 9000) as u16 + 1,
        },
    }
}

#[test]
fn the_index_is_a_map_from_pairs_to_records() {
    let mut rows = bare_pool(512);
    let mut index =
        Index::new(std::vec![Bucket::empty(); 64].into_boxed_slice(), 1, 2).expect("power of two");
    let mut model: BTreeMap<u64, Id> = BTreeMap::new();
    let mut rng = Lcg(5);
    for _ in 0..20_000 {
        let i = rng.next() % 600;
        let pair = churn_pair(i);
        match model.get(&i).copied() {
            Some(id) if rng.next().is_multiple_of(2) => {
                index.unlink(&mut rows, id);
                let _ = rows.give(id);
                model.remove(&i);
            }
            Some(_) => {}
            None => {
                if let Ok(id) = rows.take(Row::new((), Key::Pair(pair), None)) {
                    index.link(&mut rows, id);
                    model.insert(i, id);
                }
            }
        }
        let probe = rng.next() % 600;
        assert_eq!(
            index.find_pair(&rows, &churn_pair(probe)),
            model.get(&probe).copied()
        );
        // Every record on the path is found by walking it.
        let path_of = churn_pair(probe);
        let head = index.path_head(&path_of.local.address, &path_of.remote.address);
        let mut on = 0;
        let mut at = Index::<Id, Box<[Bucket<Id>]>>::on_path_from(
            &rows,
            &path_of.local.address,
            &path_of.remote.address,
            head,
        );
        while let Some(id) = at {
            on += 1;
            let next = Index::<Id, Box<[Bucket<Id>]>>::path_after(&rows, &id);
            at = Index::<Id, Box<[Bucket<Id>]>>::on_path_from(
                &rows,
                &path_of.local.address,
                &path_of.remote.address,
                next,
            );
        }
        let expected = model
            .keys()
            .filter(|k| churn_pair(**k).remote.address.same(&path_of.remote.address))
            .count();
        assert_eq!(on, expected);
    }
}

#[test]
fn the_index_refuses_buckets_not_a_power_of_two() {
    assert!(Index::<Id, _>::new(std::vec![Bucket::empty(); 48].into_boxed_slice(), 0, 0).is_none());
}

#[test]
fn the_timer_table_gives_each_deadline_once_it_has_come() {
    let mut rows = bare_pool(256);
    let mut wheel: Wheel<Id> = Wheel::new();
    let mut ids = Vec::new();
    for _ in 0..256 {
        let pair = churn_pair(ids.len() as u64);
        ids.push(
            rows.take(Row::new((), Key::Pair(pair), None))
                .expect("room"),
        );
    }
    let mut model: Vec<Option<u64>> = std::vec![None; 256];
    let mut rng = Lcg(9);
    let mut now = 0u64;
    for round in 0..4000 {
        // Arm, re-arm or disarm a few.
        for _ in 0..3 {
            let k = (rng.next() % 256) as usize;
            let at = match rng.next() % 5 {
                0 => None,
                1 => Some(now + rng.next() % 3),
                2 => Some(now + rng.next() % 100),
                3 => Some(now + rng.next() % 10_000_000),
                _ => Some(now.saturating_sub(rng.next() % 50)),
            };
            wheel.arm(&mut rows, ids[k], at);
            model[k] = at.map(|t| t.max(now));
        }
        // The table's earliest is at or before every deadline.
        let min = model.iter().flatten().min().copied();
        match (wheel.earliest(), min) {
            (Some(e), Some(m)) => assert!(e <= m, "round {round}"),
            (None, None) => {}
            (e, m) => panic!("round {round}: {e:?} against {m:?}"),
        }
        // Move the clock and take what is due.
        now += match rng.next() % 4 {
            0 => 0,
            1 => 1,
            2 => rng.next() % 1000,
            _ => rng.next() % 5_000_000,
        };
        let mut fired = Vec::new();
        while let Some(id) = wheel.due(&mut rows, now) {
            let k = ids.iter().position(|x| *x == id).expect("a known record");
            fired.push(k);
        }
        for (k, at) in model.iter_mut().enumerate() {
            let due = matches!(at, Some(t) if *t <= now);
            assert_eq!(fired.contains(&k), due, "record {k} at {at:?}, now {now}");
            if due {
                *at = None;
            }
        }
        assert_eq!(fired.len(), {
            let mut f = fired.clone();
            f.sort_unstable();
            f.dedup();
            f.len()
        });
    }
}

/// The many-streams events of a connection: `Opened` once synchronized,
/// `Readable` when octets ready rise, `Writable` when room grows, and
/// `Closed` with the buffers last of all.
#[test]
fn a_slot_tells_opened_readable_writable_and_closed_in_order() {
    let mut a = Side::new(&[A], 40, 8);
    let mut b = Side::new(&[B], 41, 8);
    let listening = b.listen(None, 80);
    let (slot, pair) = a.open(0, 0, SERVER).expect("an open");
    // Nothing is told before the handshake finishes.
    assert!(a.notices(slot).is_empty());
    exchange(&mut a, &mut b, 0);
    assert!(matches!(a.notices(slot).as_slice(), [Seen::Opened(p)] if *p == pair));
    assert!(matches!(b.notices(listening).as_slice(), [Seen::Opened(p)] if *p == mirror(&pair)));
    // Octets ready rise: told with the count; RECEIVE lowers it.
    assert_eq!(a.call(1, slot, send(b"hello")), Ok(()));
    exchange(&mut a, &mut b, 1);
    assert!(matches!(
        b.notices(listening).as_slice(),
        [Seen::Readable(5)]
    ));
    assert_eq!(b.data(listening), b"hello");
    assert_eq!(a.call(2, slot, send(b"again")), Ok(()));
    exchange(&mut a, &mut b, 2);
    assert!(matches!(
        b.notices(listening).as_slice(),
        [Seen::Readable(5)]
    ));
    // The writer's room was told back as each write was acknowledged.
    let told: Vec<usize> = a
        .notices(slot)
        .iter()
        .map(|n| match n {
            Seen::Writable(room) => *room,
            other => panic!("only room to write: {other:?}"),
        })
        .collect();
    assert_eq!(told.last(), Some(&8192));
    // ABORT: the report, then the buffers, and nothing after.
    assert_eq!(a.call(3, slot, streams::Call::Abort), Ok(()));
    let seen = a.notices(slot);
    assert!(matches!(seen.last(), Some(Seen::Closed { .. })));
    assert_eq!(
        seen.iter()
            .filter(|n| matches!(n, Seen::Closed { .. }))
            .count(),
        1
    );
}

/// RFC 9293 section 3.9.1.5: STATUS is answered from the connection's
/// state and windows; a slot with no record is answered "error: connection
/// does not exist".
#[test]
fn status_is_answered_from_the_connection() {
    let mut a = Side::new(&[A], 42, 8);
    let mut b = Side::new(&[B], 43, 8);
    let listening = b.listen(None, 80);
    let (slot, pair) = a.open(0, 0, SERVER).expect("an open");
    exchange(&mut a, &mut b, 0);
    assert_eq!(a.call(1, slot, send(b"four")), Ok(()));
    exchange(&mut a, &mut b, 1);
    b.command(2, streams::Command::Status { slot: listening });
    let Some(streams::Event::Status { slot: named, info }) = b.host.answer.take() else {
        panic!("a STATUS answer");
    };
    assert_eq!(named, listening);
    assert_eq!(b.host.pair(&listening), Some(mirror(&pair)));
    assert_eq!(info.state, State::Established);
    assert_eq!(info.ready, 4);
    assert_eq!(info.unacknowledged, 0);
    assert!(info.send_window > 0);
    assert_eq!(info.receive_window, 8192 - 4);
    assert_eq!(info.urgent, 0);
    assert_eq!(info.timeout_at, None);
    // A slot with no record.
    assert_eq!(a.call(3, slot, streams::Call::Abort), Ok(()));
    let _ = a.sent();
    let _ = a.notices(slot);
    a.command(4, streams::Command::Status { slot });
    assert!(matches!(
        a.host.answer.take(),
        Some(streams::Event::Stream {
            notice: streams::Notice::Refused(CallError::ConnectionDoesNotExist),
            ..
        })
    ));
}

/// RFC 9293 sections 3.9.1.1 and 3.9.1.9: OPEN's Diffserv field and TTL
/// hold for the SYN, and a settings call that changes the Diffserv field
/// holds for the octets sent after it; an active OPEN with no remote
/// socket is refused.
#[test]
fn open_and_send_carry_the_connection_settings() {
    let mut a = Side::new(&[A], 44, 8);
    let mut b = Side::new(&[B], 45, 8);
    b.listen(None, 80);
    let (receive, send_buffer) = buffers();
    let mut options = OpenOptions::kept();
    options.changes.ttl = Some(9);
    options.changes.diffserv = Dscp::new(10);
    options.changes.nagle = Some(false);
    let slot = a
        .named(
            0,
            streams::Command::Open {
                endpoint: Endpoint {
                    remote_broadcast: false,
                    address: None,
                    port: 0,
                    remote: Some(SERVER),
                    route: None,
                    options,
                },
                receive,
                send: send_buffer,
            },
        )
        .expect("an open");
    let syn = a.sent();
    let [
        Sent {
            output: datagrams::Request::Send(more),
        },
    ] = syn.as_slice()
    else {
        panic!(
            "one SYN, not {}: {:?} {:?}",
            syn.len(),
            a.state(slot),
            a.notices(slot)
        );
    };
    assert_eq!((more.hop_limit, more.tos >> 2), (Some(9), 10));
    for s in syn.into_iter().filter_map(arriving) {
        b.deliver(0, std::vec![s]);
    }
    exchange(&mut a, &mut b, 0);
    let mark = Changes {
        diffserv: Dscp::new(20),
        ..Changes::kept()
    };
    a.command(
        1,
        streams::Command::Set {
            slot,
            settings: mark,
        },
    );
    let write = streams::Call::Send {
        data: octets(b"marked"),
        params: SendParams::flags(false, true),
    };
    assert_eq!(a.call(1, slot, write), Ok(()));
    let out = a.sent();
    assert!(!out.is_empty());
    for s in &out {
        let Some(more) = s.send() else {
            panic!("a segment");
        };
        assert!(more.payload.segment.payload.len() == 6);
        assert_eq!((more.hop_limit, more.tos >> 2), (Some(9), 20));
    }
    // An active OPEN names a remote socket.
    let (receive, send_buffer) = buffers();
    assert_eq!(
        a.named(
            2,
            streams::Command::Open {
                endpoint: endpoint(None, 0, None),
                receive,
                send: send_buffer,
            },
        ),
        Err(OpenError::NoRemote)
    );
}

/// RFC 9293 section 3.10.4: a SEND after CLOSE is refused on its slot,
/// "error: connection closing".
#[test]
fn a_call_the_connection_refuses_comes_up_on_its_slot() {
    let mut a = Side::new(&[A], 46, 8);
    let mut b = Side::new(&[B], 47, 8);
    b.listen(None, 80);
    let (slot, _) = a.open(0, 0, SERVER).expect("an open");
    exchange(&mut a, &mut b, 0);
    let _ = a.notices(slot);
    assert_eq!(a.call(1, slot, streams::Call::Close), Ok(()));
    assert_eq!(a.call(1, slot, send(b"late")), Ok(()));
    assert!(
        a.notices(slot)
            .iter()
            .any(|n| matches!(n, Seen::Refused(CallError::ConnectionClosing)))
    );
}

/// MPTCP option octets: one option of kind 30 (RFC 8684 section 3) with
/// `data` after its kind and length.
fn mptcp(data: &[u8]) -> Mptcp {
    let mut octets = std::vec![30, u8::try_from(data.len() + 2).unwrap()];
    octets.extend_from_slice(data);
    Mptcp::new(&octets).expect("one whole option of kind 30")
}

/// Only whole options of kind 30, forty octets at most, are MPTCP
/// options; the options of kind 30 in an option area are found among the
/// others.
#[test]
fn mptcp_options_are_whole_options_of_kind_30() {
    assert!(Mptcp::new(&[30, 3, 1, 30, 2]).is_some());
    assert!(Mptcp::new(&[]).is_some_and(|m| m.is_empty()));
    assert!(Mptcp::new(&[2, 4, 5, 180]).is_none(), "an MSS option");
    assert!(
        Mptcp::new(&[30, 4, 1]).is_none(),
        "a length past the octets"
    );
    assert!(Mptcp::new(&[30, 1]).is_none(), "a length under two");
    assert!(Mptcp::new(&[30]).is_none(), "no length");
    assert!(Mptcp::new(&[30, 41]).is_none());
    let mut long = std::vec![30, 40];
    long.resize(40, 0);
    assert!(Mptcp::new(&long).is_some());
    long.push(0);
    assert!(Mptcp::new(&long).is_none(), "over forty octets");
    // MSS, NOP, kind 30, Timestamps, kind 30, End of Option List.
    let area = [
        2, 4, 5, 180, 1, 30, 4, 7, 8, 8, 10, 0, 0, 0, 1, 0, 0, 0, 2, 30, 3, 9, 0, 0,
    ];
    assert_eq!(Mptcp::of_area(&area).octets(), &[30, 4, 7, 8, 30, 3, 9]);
    assert!(Mptcp::of_area(&[2, 4, 5, 180]).is_empty());
}

/// RFC 8684 section 3 on ordinary connections: OPEN's options ride on the
/// SYN and the SYN,ACK; a SEND's on the segments that carry its first
/// octet, until it is acknowledged; each segment's come up on its slot
/// before what its octets make ready.
#[test]
fn mptcp_options_go_down_with_open_and_send_and_up_with_their_segment() {
    let mut a = Side::new(&[A], 48, 8);
    let mut b = Side::new(&[B], 49, 8);
    let (receive, send_buffer) = buffers();
    let mut options = OpenOptions::kept();
    options.mptcp = mptcp(&[0x01, 0x81]);
    let listening = b
        .named(
            0,
            streams::Command::Listen {
                endpoint: Endpoint {
                    remote_broadcast: false,
                    address: None,
                    port: 80,
                    remote: None,
                    route: None,
                    options,
                },
                receive,
                send: send_buffer,
            },
        )
        .expect("listening");
    let (receive, send_buffer) = buffers();
    let mut options = OpenOptions::kept();
    options.mptcp = mptcp(&[0x00, 0x81]);
    let slot = a
        .named(
            0,
            streams::Command::Open {
                endpoint: Endpoint {
                    remote_broadcast: false,
                    address: None,
                    port: 0,
                    remote: Some(SERVER),
                    route: None,
                    options,
                },
                receive,
                send: send_buffer,
            },
        )
        .expect("an open");
    // The SYN carries the opener's options; they come up on the listener's
    // slot.
    let syn = a.sent();
    assert_eq!(syn.len(), 1);
    assert_eq!(syn[0].mptcp().octets(), &[30, 4, 0x00, 0x81]);
    b.deliver(0, syn.into_iter().filter_map(arriving).collect());
    assert!(
        matches!(b.notices(listening).as_slice(), [Seen::Mptcp(m)] if m == &[30, 4, 0x00, 0x81])
    );
    // The SYN,ACK carries the listener's.
    let syn_ack = b.sent();
    assert_eq!(syn_ack.len(), 1);
    assert_eq!(syn_ack[0].mptcp().octets(), &[30, 4, 0x01, 0x81]);
    a.deliver(0, syn_ack.into_iter().filter_map(arriving).collect());
    let seen = a.notices(slot);
    assert!(
        matches!(seen.as_slice(), [Seen::Opened(_), Seen::Mptcp(m)] if m == &[30, 4, 0x01, 0x81])
    );
    exchange(&mut a, &mut b, 0);
    let _ = b.notices(listening);
    // A SEND's options ride on the segment with its first octet, and come
    // up before the octets they came with are ready.
    let mut params = SendParams::flags(false, true);
    params.mptcp = mptcp(&[0x20, 0x01, 0x02]);
    let write = streams::Call::Send {
        data: octets(b"mapped"),
        params,
    };
    assert_eq!(a.call(1, slot, write), Ok(()));
    let out = a.sent();
    let with: Vec<&Sent> = out.iter().filter(|s| !s.mptcp().is_empty()).collect();
    assert_eq!(with.len(), 1);
    assert_eq!(with[0].mptcp().octets(), &[30, 5, 0x20, 0x01, 0x02]);
    // Lost: the segment sent again carries them again.
    drop(out);
    a.deliver(2_000, Vec::new());
    let again = a.sent();
    assert!(!again.is_empty(), "a retransmission");
    assert!(
        again
            .iter()
            .all(|s| s.mptcp().octets() == [30, 5, 0x20, 0x01, 0x02])
    );
    b.deliver(2_000, again.into_iter().filter_map(arriving).collect());
    assert!(matches!(
        b.notices(listening).as_slice(),
        [Seen::Mptcp(m), Seen::Readable(6)] if m == &[30, 5, 0x20, 0x01, 0x02]
    ));
    // Acknowledged: no segment carries them any more, and a SEND with
    // options of its own is taken.
    exchange(&mut a, &mut b, 2_000);
    assert_eq!(a.call(2_001, slot, send(b"plain")), Ok(()));
    assert!(a.sent().iter().all(|s| s.mptcp().is_empty()));
    // A SEND of no octets: its options ride on the next segment.
    let mut params = SendParams::flags(false, false);
    params.mptcp = mptcp(&[0x30]);
    let signal = streams::Call::Send {
        data: octets(b""),
        params,
    };
    exchange(&mut a, &mut b, 2_001);
    assert_eq!(a.call(2_002, slot, signal), Ok(()));
    assert_eq!(b.call(2_002, listening, send(b"reply")), Ok(()));
    exchange(&mut a, &mut b, 2_002);
    let seen = b.notices(listening);
    assert_eq!(
        seen.iter()
            .filter(|n| matches!(n, Seen::Mptcp(m) if m == &[30, 3, 0x30]))
            .count(),
        1
    );
}

/// A segment whose MPTCP options find its record still holding others not
/// yet told is dropped, as a segment lost on the way.
#[test]
fn mptcp_options_not_yet_told_hold_back_the_next_segment_with_options() {
    let mut b = Side::new(&[B], 50, 4);
    let listening = b.listen(None, 80);
    let syn = || {
        let mut s = from(A, 3000, B, 80, peer(1000, None, flags::SYN, &[]));
        if let datagrams::Up::Upward(Upward::Transport { d, .. }) = &mut s {
            d.arrival.segment.mptcp = mptcp(&[0x00, 0x81]);
        }
        s
    };
    b.deliver(0, std::vec![syn()]);
    assert_eq!(syn_acks(b.sent()), 1);
    // The SYN again, before its options were told: dropped.
    b.deliver(0, std::vec![syn()]);
    assert_eq!(b.host.drops(DropReason::Full), 1);
    assert!(b.sent().is_empty());
    assert!(matches!(b.notices(listening).as_slice(), [Seen::Mptcp(_)]));
    // Told: the next one is taken, and its options held.
    b.deliver(0, std::vec![syn()]);
    assert_eq!(b.host.drops(DropReason::Full), 1);
    assert!(matches!(b.notices(listening).as_slice(), [Seen::Mptcp(_)]));
}
