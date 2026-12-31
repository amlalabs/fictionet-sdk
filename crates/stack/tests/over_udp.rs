//! Layers carried over UDP between two real stacks: TCP over UDP, UDP over
//! UDP, and Ethernet over UDP. Each case runs traffic both ways between two
//! hosts over an in-memory wire and asserts on what the carried layer
//! delivered, and on the wire, that every frame that crossed it was the
//! outer UDP carrying the inner layer, so a case that type-checks but
//! carries nothing fails.

use fictionet_block::{Block, Boxed};
use std::alloc::Global;
use std::collections::VecDeque;

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Chain, Either, Layer, Pair, Takes};
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest, FromUdp};
use fictionet_interface_frames::Wire;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpState};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, HEADER4,
    Ip, Limits as IpLimits, Memory as IpMemory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_ROUTE4,
    NO_ROUTE6, QUEUE, ROUTES as IP_ROUTES, Route4, Route6, SLOTS, Slot,
};
use fictionet_layer_link::{Config as LinkConfig, Link, Medium, OwnedLink};
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, Memory as TcpMemory, NO_RESET, Owed as TcpOwed,
    RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Arenas as UdpArenas, Config as UdpConfig, ConnectedUdp, Entry, HostConfig as UdpHostConfig,
    Memory as UdpMemory, Meta, Peer, Queue as UdpQueue, Socket as UdpRow, ToUser, Udp,
};
use smoltcp::wire::{Icmpv4Packet, Ipv4Packet};

/// The arenas of a host's link with places for eight IPv4 and eight IPv6
/// neighbours and 32 notices.
fn host_arenas() -> fictionet_layer_link::Arenas<OwnedLink<Global>> {
    fictionet_layer_link::Arenas::on(
        Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::nd::NO_NEIGHBOUR6, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::NOTHING_UP, 32, Global).unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_OWN; fictionet_layer_link::nd::ADDRESSES6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_DEST6; fictionet_layer_link::nd::DESTS6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::NOTHING_OWED; fictionet_layer_link::OWED],
            Global,
        )
        .unwrap(),
    )
}

// ---------------------------------------------------------------- the parts

/// The outer network: a 1500-octet Ethernet.
const MTU: usize = 1500;
const TCP_BUF: usize = 8192;
const UDP_META: usize = 64;
const UDP_BYTES: usize = 1 << 17;
const TCP_PORT: u16 = 80;
/// The UDP port each outer host carries the inner layer on.
const CARRIER_PORT_A: u16 = 10001;
const CARRIER_PORT_B: u16 = 10002;
/// The inner UDP ports of case 2.
const INNER_PORT_A: u16 = 5000;
const INNER_PORT_B: u16 = 5001;
/// RFC 7348 section 5: "Destination Port: IANA has assigned the value
/// 4789 for the VXLAN UDP port".
const VXLAN_PORT: u16 = 4789;
const VXLAN_HEADER: usize = 8;
const VNI: u32 = 42;
/// The inner Ethernet's IP MTU: what fits in one outer datagram behind the
/// outer IPv4 and UDP headers, VXLAN's header, and the inner Ethernet
/// header (1500 - 20 - 8 - 8 - 14).
const INNER_MTU: usize = MTU - HEADER4 - 8 - VXLAN_HEADER - 14;

/// The outer addresses, on the wire between the two hosts.
const fn outer(last: u8) -> [u8; 4] {
    [10, 0, 0, last]
}

/// The inner addresses, which only the carried layer sees.
const fn inner(last: u8) -> [u8; 4] {
    [192, 168, 7, last]
}

struct IpArena;
impl IpMemory for IpArena {
    type Addresses4 = [Cidr4; IP_ADDRESSES];
    type Addresses6 = [Cidr6; IP_ADDRESSES];
    type Routes4 = [Route4; IP_ROUTES];
    type Routes6 = [Route6; IP_ROUTES];
    type Slots = [Slot; SLOTS];
    type Reassembly = Vec<u8>;
    type Messages = [Message; QUEUE + SLOTS];
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

struct Streams;
impl TcpMemory for Streams {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = [TcpOwed; RESETS];
}

struct Datagrams;
impl UdpMemory for Datagrams {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<UdpRow<Vec<Meta>, Vec<u8>>>;
    type Addresses = fictionet_layer_udp::Addresses;
    const BOOTSTRAP: fictionet_layer_udp::Bootstrap = fictionet_layer_udp::Bootstrap::Acquiring;
}

fn ethernet_link(address: [u8; 4], mac_last: u8, mtu: usize) -> Link<OwnedLink<Global>> {
    let mut link = Link::new(
        &LinkConfig::DEFAULT,
        host_arenas(),
        Medium::Ethernet,
        [2, 0, 0, 0, 0, mac_last],
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new([mac_last; 32]),
            dad: fictionet_core::DadSource::new([mac_last ^ 0x80; 32]),
        },
        u32::try_from(mtu).unwrap(),
    )
    .expect("link arenas");
    link.address4(fictionet_interface_packets::Address4Request::Install(
        u32::from_be_bytes(address),
    ));
    link
}

fn ip(address: [u8; 4], mtu: usize) -> Ip<IpArena> {
    let limits = IpLimits::new(3072);
    let need = fictionet_layer_ip::layout(&limits);
    let mut ip = Ip::new(
        IpConfig::new(mtu),
        &limits,
        IpArenas {
            addresses4: [NO_CIDR4; IP_ADDRESSES],
            addresses6: [NO_CIDR6; IP_ADDRESSES],
            routes4: [NO_ROUTE4; IP_ROUTES],
            routes6: [NO_ROUTE6; IP_ROUTES],
            slots: [FREE; SLOTS],
            reassembly: vec![0; need.reassembly_bytes],
            messages: [NO_MESSAGE; QUEUE + SLOTS],
            message_bytes: vec![0; need.messages_bytes],
            path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
            path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
        },
    )
    .expect("ip arenas");
    assert!(ip.host.add4(Cidr4 {
        address: u32::from_be_bytes(address),
        prefix: 24,
    }));
    ip.configured();
    ip
}

fn tcp(key_byte: u8) -> Tcp<Streams> {
    let conn = Conn::closed(
        vec![0; TCP_BUF],
        vec![0; TCP_BUF],
        vec![Run::EMPTY; fictionet_layer_tcp::EARLY_RUNS],
        vec![Run::EMPTY; runs_for(TCP_BUF)],
    );
    let config = TcpConfig {
        connections: 1,
        resets: RESETS,
    };
    let mut key = [0u8; 32];
    key[0] = key_byte;
    Tcp::new(
        &config,
        TcpArenas {
            rows: vec![conn],
            owed: [NO_RESET; RESETS],
        },
        key,
    )
    .expect("tcp arenas")
}

/// A UDP layer for a host at `address` with one socket bound to `port`,
/// sending datagrams of up to `size_max` octets.
fn udp(address: [u8; 4], port: u16, size_max: usize) -> Udp<Datagrams> {
    let row = UdpRow {
        port: 0,
        waiting: 0,
        address: None,
        checked4: fictionet_layer_udp::SourceCheck::Unchecked,
        checked6: fictionet_layer_udp::SourceCheck::Unchecked,
        remote: None,
        bootstrap: fictionet_layer_udp::Bootstrap::Off,
        rx: UdpQueue::new(vec![Meta::EMPTY; UDP_META], vec![0; UDP_BYTES]),
        tx: UdpQueue::new(vec![Meta::EMPTY; UDP_META], vec![0; UDP_BYTES]),
    };
    let config = UdpConfig { sockets: 1 };
    let host = UdpHostConfig {
        source4: u32::from_be_bytes(address),
        size4_max: size_max,
        ..UdpHostConfig::ZERO
    };
    let mut udp: Udp<Datagrams> = Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: fictionet_layer_udp::Addresses::NONE,
        },
    )
    .expect("udp arenas");
    assert!(matches!(
        udp.rows[0].bind(&BindRequest {
            address: None,
            port,
            remote: None,
        }),
        BindOutcome::Bound(_)
    ));
    udp
}

/// The real lower stack of a host on the outer Ethernet.
fn lower(last: u8) -> Chain<Link<OwnedLink<Global>>, Ip<IpArena>> {
    Chain::new(ethernet_link(outer(last), last, MTU), ip(outer(last), MTU))
}

/// The connected UDP binding host `last` carries the inner `protocol` on,
/// to and from the other host.
fn carrier(last: u8, protocol: u8) -> ConnectedUdp {
    let other = if last == 1 { 2 } else { 1 };
    let port = |host| {
        if host == 1 {
            CARRIER_PORT_A
        } else {
            CARRIER_PORT_B
        }
    };
    ConnectedUdp::new(
        Peer {
            address: Address::V4(outer(last)),
            port: port(last),
        },
        Peer {
            address: Address::V4(outer(other)),
            port: port(other),
        },
        Address::V4(inner(last)),
        Address::V4(inner(other)),
        protocol,
        u32::try_from(MTU - HEADER4).unwrap(),
    )
    .expect("a connected binding")
}

// ------------------------------------------------------------ the wire

/// Frames in flight one way, and a log of every frame that went.
#[derive(Default)]
struct Queue {
    frames: VecDeque<Vec<u8>>,
    sent: Vec<Vec<u8>>,
}

/// Hands every frame in `inbox` to `stack`, then sends every frame it
/// has into `outbox`.
fn poll<S>(stack: &mut S, now: u64, inbox: &mut Queue, outbox: &mut Queue)
where
    S: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
{
    while let Some(frame) = inbox.frames.pop_front() {
        let _ = stack.arrive(now, Wire { bytes: &frame });
    }
    while let Some(head) = stack.prepare(now) {
        let mut frame = vec![0; head.len];
        stack.emit(now, &mut frame);
        outbox.sent.push(frame.clone());
        outbox.frames.push_back(frame);
    }
}

/// Two hosts on one wire.
struct World<A, B> {
    a: A,
    b: B,
    a_to_b: Queue,
    b_to_a: Queue,
    now: u64,
}

impl<A, B> World<A, B>
where
    A: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
    B: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
{
    fn new(a: A, b: B) -> Self {
        Self {
            a,
            b,
            a_to_b: Queue::default(),
            b_to_a: Queue::default(),
            now: 0,
        }
    }
}

/// The `EtherType` of an Ethernet frame (IEEE 802.3 3.2.6).
const fn ether_type(frame: &[u8]) -> u16 {
    u16::from_be_bytes([frame[12], frame[13]])
}

/// The IPv4 packet an Ethernet frame carries, cut to its total length.
fn ipv4_of(frame: &[u8]) -> &[u8] {
    let packet = &frame[14..];
    assert_eq!(packet[0] >> 4, 4);
    let total = usize::from(u16::from_be_bytes([packet[2], packet[3]]));
    &packet[..total]
}

/// The protocol, source port, destination port, and UDP payload of an
/// IPv4 packet that carries UDP.
fn udp_of(packet: &[u8]) -> (u8, u16, u16, &[u8]) {
    let ihl = usize::from(packet[0] & 0x0f) * 4;
    let udp = &packet[ihl..];
    (
        packet[9],
        u16::from_be_bytes([udp[0], udp[1]]),
        u16::from_be_bytes([udp[2], udp[3]]),
        &udp[8..],
    )
}

/// Every IPv4 frame that crossed the wire between the two hosts is a UDP
/// datagram from one carrier port to the other: the inner layer never
/// went on the outer wire bare. Returns the UDP payloads.
fn carried(queue: &Queue, from: u16, to: u16) -> Vec<&[u8]> {
    let mut payloads = Vec::new();
    for frame in &queue.sent {
        match ether_type(frame) {
            0x0806 => {}
            0x0800 => {
                let (protocol, source, destination, payload) = udp_of(ipv4_of(frame));
                assert_eq!(protocol, 17, "a bare inner packet on the outer wire");
                assert_eq!((source, destination), (from, to));
                payloads.push(payload);
            }
            other => panic!("unexpected EtherType {other:#06x}"),
        }
    }
    payloads
}

// ------------------------------------------------------------ TCP helpers

/// The connection an OPEN named.
fn opened(answer: TcpHostAnswer) -> TcpName {
    let TcpHostAnswer::Named(name) = answer else {
        panic!("OPEN refused: {answer:?}");
    };
    name
}

/// The state STATUS gives for `name`; none in CLOSED.
fn state(tcp: &Tcp<Streams>, name: TcpName) -> Option<TcpState> {
    tcp.status(name).map(|status| status.state)
}

/// SEND of `data`, written in place into the send room: how many octets
/// the host took.
fn send(tcp: &mut Tcp<Streams>, now: u64, name: TcpName, data: &[u8]) -> usize {
    let (first, second) = tcp.send_room(name).expect("send room");
    let a = data.len().min(first.len());
    first[..a].copy_from_slice(&data[..a]);
    let b = (data.len() - a).min(second.len());
    second[..b].copy_from_slice(&data[a..a + b]);
    let call = TcpHostCall::SendWritten {
        name,
        count: a + b,
        urgent: false,
    };
    assert_eq!(tcp.host_call(now, call), TcpHostAnswer::Taken);
    a + b
}

/// RECEIVE of every ready octet, read where it lies.
fn read_all(tcp: &mut Tcp<Streams>, now: u64, name: TcpName) -> Vec<u8> {
    let (first, second) = tcp.readable(name);
    let mut out = first.to_vec();
    out.extend_from_slice(second);
    if !out.is_empty() {
        let call = TcpHostCall::ReceiveRead {
            name,
            count: out.len(),
        };
        assert_eq!(tcp.host_call(now, call), TcpHostAnswer::Received(out.len()));
    }
    out
}

/// What a TCP exchange moved, for the caller to look for on the wire.
const ASK: &[u8] = b"GET / carried inside UDP";
const ANSWER: &[u8] = b"200 from the far end of the tunnel";

/// Two hosts that run until nothing is in flight between them, and their
/// clock.
trait Settles {
    fn settle(&mut self);
    fn now(&self) -> u64;
}

impl<A, B> Settles for World<A, B>
where
    A: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
    B: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
{
    /// Runs both hosts until no frame is in flight.
    fn settle(&mut self) {
        for _ in 0..1000 {
            self.now += 1;
            poll(&mut self.a, self.now, &mut self.b_to_a, &mut self.a_to_b);
            poll(&mut self.b, self.now, &mut self.a_to_b, &mut self.b_to_a);
            if self.a_to_b.frames.is_empty() && self.b_to_a.frames.is_empty() {
                return;
            }
        }
        panic!("the wire never went quiet");
    }

    fn now(&self) -> u64 {
        self.now
    }
}

/// A TCP connection from A (`inner(1)`) to B (`inner(2)`), data each way,
/// then both close.
fn tcp_exchange<W: Settles>(
    world: &mut W,
    host_a: fn(&mut W) -> &mut Tcp<Streams>,
    host_b: fn(&mut W) -> &mut Tcp<Streams>,
) {
    let now = world.now();
    let listen = TcpHostCall::OpenPassive {
        row: 0,
        local_port: TCP_PORT,
        bound: TcpBound::Any,
    };
    let name_b = opened(host_b(world).host_call(now, listen));
    let connect = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::V4(inner(1)),
        local_port: 40000,
        remote_address: Address::V4(inner(2)),
        remote_port: TCP_PORT,
    };
    let name_a = opened(host_a(world).host_call(now, connect));
    world.settle();
    assert_eq!(state(host_a(world), name_a), Some(TcpState::Established));
    assert_eq!(state(host_b(world), name_b), Some(TcpState::Established));

    let now = world.now();
    assert_eq!(send(host_a(world), now, name_a, ASK), ASK.len());
    world.settle();
    let now = world.now();
    assert_eq!(read_all(host_b(world), now, name_b), ASK);

    assert_eq!(send(host_b(world), now, name_b, ANSWER), ANSWER.len());
    world.settle();
    let now = world.now();
    assert_eq!(read_all(host_a(world), now, name_a), ANSWER);

    let _ = host_a(world).host_call(now, TcpHostCall::Close { name: name_a });
    world.settle();
    let now = world.now();
    let _ = host_b(world).host_call(now, TcpHostCall::Close { name: name_b });
    world.settle();
    assert_eq!(state(host_b(world), name_b), None);
    assert_eq!(state(host_a(world), name_a), Some(TcpState::TimeWait));
}

/// Whether `needle` occurs in `hay`.
fn contains(hay: &[u8], needle: &[u8]) -> bool {
    hay.windows(needle.len()).any(|w| w == needle)
}

// ------------------------------------------------ 1. TCP over a UDP carrier

/// Link, IP, then the connected UDP binding, then TCP: TCP's segments are
/// the binding's UDP payloads.
type TcpOverUdp =
    Chain<Chain<Chain<Link<OwnedLink<Global>>, Ip<IpArena>>, ConnectedUdp>, Tcp<Streams>>;

fn tcp_over_udp(last: u8) -> TcpOverUdp {
    Chain::new(
        Chain::new(lower(last), carrier(last, fictionet_layer_tcp::PROTOCOL)),
        tcp(last),
    )
}

#[test]
fn tcp_runs_over_a_udp_carrier() {
    let mut world = World::new(tcp_over_udp(1), tcp_over_udp(2));
    tcp_exchange(&mut world, |w| &mut w.a.upper, |w| &mut w.b.upper);

    // Every IPv4 frame on the outer wire is UDP between the carrier ports,
    // and its payload is a TCP segment between the inner ports: the
    // handshake, both requests and both FINs went inside UDP.
    let a_to_b = carried(&world.a_to_b, CARRIER_PORT_A, CARRIER_PORT_B);
    let b_to_a = carried(&world.b_to_a, CARRIER_PORT_B, CARRIER_PORT_A);
    assert!(a_to_b.len() >= 4 && b_to_a.len() >= 3);
    for segment in a_to_b.iter().chain(&b_to_a) {
        let ports = (
            u16::from_be_bytes([segment[0], segment[1]]),
            u16::from_be_bytes([segment[2], segment[3]]),
        );
        assert!(matches!(ports, (40000, TCP_PORT) | (TCP_PORT, 40000)));
    }
    let flags = |s: &[u8]| s[13];
    assert!(
        a_to_b.iter().any(|s| flags(s) & 0x02 != 0),
        "no SYN carried"
    );
    assert!(
        a_to_b.iter().any(|s| flags(s) & 0x01 != 0),
        "no FIN carried"
    );
    assert!(
        b_to_a.iter().any(|s| flags(s) & 0x01 != 0),
        "no FIN carried"
    );
    assert!(a_to_b.iter().any(|s| contains(s, ASK)));
    assert!(b_to_a.iter().any(|s| contains(s, ANSWER)));
}

// ------------------------------------------------ 2. UDP over a UDP carrier

/// Link, IP, then the connected UDP binding, then a second UDP layer: the
/// inner UDP datagrams are the binding's UDP payloads.
type UdpOverUdp =
    Chain<Chain<Chain<Link<OwnedLink<Global>>, Ip<IpArena>>, ConnectedUdp>, Udp<Datagrams>>;

fn udp_over_udp(last: u8, port: u16) -> UdpOverUdp {
    Chain::new(
        Chain::new(lower(last), carrier(last, fictionet_layer_udp::PROTOCOL)),
        udp(inner(last), port, MTU - HEADER4 - 8 - HEADER4),
    )
}

const fn outbound(source_port: u16) -> Entry {
    Entry::Outbound {
        source_port,
        tos: 0,
        hop_limit: None,
        df_mode: fictionet_interface_datagrams::DfMode::Want,
        source: fictionet_layer_udp::SourceCheck::Unchecked,
    }
}

/// Queues one UDP datagram on `row` from `from` to `to`.
fn udp_send(
    row: &mut UdpRow<Vec<Meta>, Vec<u8>>,
    from: ([u8; 4], u16),
    to: ([u8; 4], u16),
    data: &[u8],
) {
    assert!(row.tx.push(
        Address::V4(from.0),
        Address::V4(to.0),
        to.1,
        outbound(from.1),
        data,
    ));
}

/// The next datagram `row` received: who sent it, from which port, and
/// its data.
fn udp_receive(row: &mut UdpRow<Vec<Meta>, Vec<u8>>) -> Option<(Address, u16, Vec<u8>)> {
    let meta = *row.rx.front()?;
    let data = row.rx.front_data().to_vec();
    row.rx.pop();
    Some((meta.remote, meta.port, data))
}

#[test]
fn udp_runs_over_a_udp_carrier() {
    let mut world = World::new(udp_over_udp(1, INNER_PORT_A), udp_over_udp(2, INNER_PORT_B));
    let there = b"inner datagram, A to B";
    let back = b"inner datagram, B to A";

    udp_send(
        &mut world.a.upper.rows[0],
        (inner(1), INNER_PORT_A),
        (inner(2), INNER_PORT_B),
        there,
    );
    world.settle();
    assert_eq!(
        udp_receive(&mut world.b.upper.rows[0]),
        Some((Address::V4(inner(1)), INNER_PORT_A, there.to_vec()))
    );

    udp_send(
        &mut world.b.upper.rows[0],
        (inner(2), INNER_PORT_B),
        (inner(1), INNER_PORT_A),
        back,
    );
    world.settle();
    assert_eq!(
        udp_receive(&mut world.a.upper.rows[0]),
        Some((Address::V4(inner(2)), INNER_PORT_B, back.to_vec()))
    );
    assert_eq!(udp_receive(&mut world.a.upper.rows[0]), None);
    assert_eq!(udp_receive(&mut world.b.upper.rows[0]), None);

    // On the outer wire: one outer UDP datagram each way, between the
    // carrier ports, holding the inner UDP header (the inner ports and
    // length) and the inner data.
    let a_to_b = carried(&world.a_to_b, CARRIER_PORT_A, CARRIER_PORT_B);
    let b_to_a = carried(&world.b_to_a, CARRIER_PORT_B, CARRIER_PORT_A);
    assert_eq!(a_to_b.len(), 1);
    assert_eq!(b_to_a.len(), 1);
    let inner_header = |d: &[u8]| {
        (
            u16::from_be_bytes([d[0], d[1]]),
            u16::from_be_bytes([d[2], d[3]]),
            usize::from(u16::from_be_bytes([d[4], d[5]])),
        )
    };
    assert_eq!(
        inner_header(a_to_b[0]),
        (INNER_PORT_A, INNER_PORT_B, 8 + there.len())
    );
    assert_eq!(&a_to_b[0][8..], there);
    assert_eq!(
        inner_header(b_to_a[0]),
        (INNER_PORT_B, INNER_PORT_A, 8 + back.len())
    );
    assert_eq!(&b_to_a[0][8..], back);
}

// ------------------------------- ICMP errors about what the carrier sent

/// An ICMP error a UDP socket is told of: its type, its code and the
/// socket's port.
type Notice = (u8, u8, u16);

/// What a host hands up that may be an ICMP error for a UDP socket.
trait Notices {
    fn notice(self) -> Option<Notice>;
}

impl Notices for ToUser<'_> {
    fn notice(self) -> Option<Notice> {
        match self {
            FromUdp::Icmp { port, e, .. } => Some((e.message.kind, e.message.code, port.port)),
            _ => None,
        }
    }
}

impl<X, Y: Notices> Notices for Either<X, Y> {
    fn notice(self) -> Option<Notice> {
        match self {
            Self::First(_) => None,
            Self::Second(up) => up.notice(),
        }
    }
}

impl Notices for fictionet_layer_tcp::ToUser {
    fn notice(self) -> Option<Notice> {
        None
    }
}

/// The ICMP error in `frame`, quoting all of the packet in `refused`: the
/// eight octets the peer quotes end before the carried datagram, and Linux
/// and routers quote more (RFC 1812 4.3.2.3).
fn quoting_all(frame: &[u8], refused: &[u8]) -> Vec<u8> {
    let quote = ipv4_of(refused);
    let mut out = [&frame[..14 + HEADER4 + 8], quote].concat();
    let total = u16::try_from(HEADER4 + 8 + quote.len()).unwrap();
    let mut packet = Ipv4Packet::new_unchecked(&mut out[14..]);
    packet.set_total_len(total);
    packet.fill_checksum();
    Icmpv4Packet::new_unchecked(packet.payload_mut()).fill_checksum();
    out
}

/// The ICMP errors `a`'s sockets are told of after what it has queued went to
/// a host with no socket for it.
fn told<S>(a: &mut S) -> Vec<Notice>
where
    S: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
    for<'a> <S as Takes<'a>>::Above: Notices,
{
    let (mut b, mut there, mut back) = (outer_stack(2), Queue::default(), Queue::default());
    let mut told = Vec::new();
    for now in 1..10 {
        for mut frame in back.frames.drain(..) {
            if ether_type(&frame) == 0x0800 {
                frame = quoting_all(&frame, there.sent.last().unwrap());
            }
            if let Arrival::Up(up) = a.arrive(now, Wire { bytes: &frame }) {
                told.extend(up.notice());
            }
        }
        poll(a, now, &mut Queue::default(), &mut there);
        poll(&mut b, now, &mut there, &mut back);
    }
    told
}

#[test]
fn a_carried_udp_socket_is_told_the_errors_a_plain_one_is_told() {
    let mut plain = outer_stack(1);
    udp_send(
        &mut plain.upper.second.rows[0],
        (outer(1), VXLAN_PORT),
        (outer(2), CARRIER_PORT_B),
        b"refused",
    );
    let mut carried = udp_over_udp(1, INNER_PORT_A);
    udp_send(
        &mut carried.upper.rows[0],
        (inner(1), INNER_PORT_A),
        (inner(2), INNER_PORT_B),
        b"refused",
    );
    assert_eq!(told(&mut plain), [(3, 3, VXLAN_PORT)]);
    assert_eq!(told(&mut carried), [(3, 3, INNER_PORT_A)]);
}

#[test]
fn a_carried_connection_to_a_port_unreachable_is_refused() {
    let mut a = tcp_over_udp(1);
    let connect = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::V4(inner(1)),
        local_port: 40000,
        remote_address: Address::V4(inner(2)),
        remote_port: TCP_PORT,
    };
    let name = opened(a.upper.host_call(0, connect));
    told(&mut a);
    assert_eq!(state(&a.upper, name), None);
}

// ------------------------------------------- 3. Ethernet over a UDP carrier

/// The whole inner stack: Ethernet, IP, TCP and UDP, at an inner address.
type Inner = Chain<Chain<Link<OwnedLink<Global>>, Ip<IpArena>>, Pair<Tcp<Streams>, Udp<Datagrams>>>;

/// The outer stack: Ethernet, IP, TCP and UDP, the UDP socket on the
/// VXLAN port. IP hands up to a pair of transports (its refusal is the
/// pair's), so the outer UDP sits beside a TCP that this test leaves idle.
type Outer = Chain<Chain<Link<OwnedLink<Global>>, Ip<IpArena>>, Pair<Tcp<Streams>, Udp<Datagrams>>>;

fn inner_stack(last: u8) -> Inner {
    Chain::new(
        Chain::new(
            ethernet_link(inner(last), 0x10 + last, INNER_MTU),
            ip(inner(last), INNER_MTU),
        ),
        Pair::new(
            tcp(last),
            fictionet_layer_tcp::PROTOCOL,
            udp(
                inner(last),
                if last == 1 {
                    INNER_PORT_A
                } else {
                    INNER_PORT_B
                },
                INNER_MTU - HEADER4,
            ),
            fictionet_layer_udp::PROTOCOL,
        ),
    )
}

fn outer_stack(last: u8) -> Outer {
    Chain::new(
        lower(last),
        Pair::new(
            tcp(last ^ 0x40),
            fictionet_layer_tcp::PROTOCOL,
            udp(outer(last), VXLAN_PORT, MTU - HEADER4),
            fictionet_layer_udp::PROTOCOL,
        ),
    )
}

/// RFC 7348 section 5: flags with the I flag set, 24 reserved bits, the
/// 24-bit VNI, 8 reserved bits.
fn vxlan(frame: &[u8]) -> Vec<u8> {
    let mut out = vec![0x08, 0, 0, 0];
    out.extend_from_slice(&(VNI << 8).to_be_bytes());
    out.extend_from_slice(frame);
    out
}

/// The Ethernet frame a VXLAN datagram carries, when its I flag is set and
/// its VNI is ours.
fn unvxlan(datagram: &[u8]) -> Option<&[u8]> {
    if datagram.len() < VXLAN_HEADER || datagram[0] & 0x08 == 0 {
        return None;
    }
    let vni = u32::from_be_bytes(datagram[4..8].try_into().unwrap()) >> 8;
    (vni == VNI).then_some(&datagram[VXLAN_HEADER..])
}

/// One host's tunnel endpoint: its outer stack, the inner stack whose
/// Ethernet it carries, and a log of every inner frame each way.
struct Vtep {
    outer: Outer,
    inner: Inner,
    peer: [u8; 4],
    address: [u8; 4],
    out_frames: Vec<Vec<u8>>,
    in_frames: Vec<Vec<u8>>,
}

impl Vtep {
    fn new(last: u8) -> Self {
        Self {
            outer: outer_stack(last),
            inner: inner_stack(last),
            peer: outer(if last == 1 { 2 } else { 1 }),
            address: outer(last),
            out_frames: Vec::new(),
            in_frames: Vec::new(),
        }
    }

    /// Hands the inner stack every frame the outer socket received, then
    /// sends every frame the inner stack has through the outer socket.
    /// Whether it moved any frame.
    fn tunnel(&mut self, now: u64) -> bool {
        let mut moved = false;
        let socket = &mut self.outer.upper.second.rows[0];
        while let Some(meta) = socket.rx.front().copied() {
            let datagram = socket.rx.front_data().to_vec();
            socket.rx.pop();
            moved = true;
            assert_eq!(meta.remote, Address::V4(self.peer));
            assert_eq!(meta.port, VXLAN_PORT);
            let frame = unvxlan(&datagram).expect("a VXLAN datagram for our VNI");
            self.in_frames.push(frame.to_vec());
            let _ = self.inner.arrive(now, Wire { bytes: frame });
        }
        while let Some(head) = self.inner.prepare(now) {
            let mut frame = vec![0; head.len];
            self.inner.emit(now, &mut frame);
            moved = true;
            let socket = &mut self.outer.upper.second.rows[0];
            assert!(
                socket.tx.push(
                    Address::V4(self.address),
                    Address::V4(self.peer),
                    VXLAN_PORT,
                    outbound(VXLAN_PORT),
                    &vxlan(&frame),
                ),
                "the outer socket's send queue is full"
            );
            self.out_frames.push(frame);
        }
        moved
    }
}

/// Two tunnel endpoints on one outer wire.
struct Tunnel {
    a: Vtep,
    b: Vtep,
    a_to_b: Queue,
    b_to_a: Queue,
    now: u64,
}

impl Settles for Tunnel {
    fn settle(&mut self) {
        for _ in 0..1000 {
            self.now += 1;
            let mut moved = self.a.tunnel(self.now);
            poll(
                &mut self.a.outer,
                self.now,
                &mut self.b_to_a,
                &mut self.a_to_b,
            );
            moved |= self.b.tunnel(self.now);
            poll(
                &mut self.b.outer,
                self.now,
                &mut self.a_to_b,
                &mut self.b_to_a,
            );
            moved |= self.a.tunnel(self.now) | self.b.tunnel(self.now);
            if !moved && self.a_to_b.frames.is_empty() && self.b_to_a.frames.is_empty() {
                return;
            }
        }
        panic!("the tunnel never went quiet");
    }

    fn now(&self) -> u64 {
        self.now
    }
}

#[test]
fn ethernet_runs_through_a_udp_tunnel() {
    let mut tunnel = Tunnel {
        a: Vtep::new(1),
        b: Vtep::new(2),
        a_to_b: Queue::default(),
        b_to_a: Queue::default(),
        now: 0,
    };
    tcp_exchange(
        &mut tunnel,
        |t| &mut t.a.inner.upper.first,
        |t| &mut t.b.inner.upper.first,
    );

    let there = b"inner UDP over inner Ethernet, A to B";
    let back = b"inner UDP over inner Ethernet, B to A";
    udp_send(
        &mut tunnel.a.inner.upper.second.rows[0],
        (inner(1), INNER_PORT_A),
        (inner(2), INNER_PORT_B),
        there,
    );
    tunnel.settle();
    assert_eq!(
        udp_receive(&mut tunnel.b.inner.upper.second.rows[0]),
        Some((Address::V4(inner(1)), INNER_PORT_A, there.to_vec()))
    );
    udp_send(
        &mut tunnel.b.inner.upper.second.rows[0],
        (inner(2), INNER_PORT_B),
        (inner(1), INNER_PORT_A),
        back,
    );
    tunnel.settle();
    assert_eq!(
        udp_receive(&mut tunnel.a.inner.upper.second.rows[0]),
        Some((Address::V4(inner(2)), INNER_PORT_B, back.to_vec()))
    );

    // The inner links spoke Ethernet to each other through the tunnel:
    // each resolved the other by ARP (0x0806) inside UDP, and every frame
    // one inner link sent is the frame the other took.
    assert_eq!(tunnel.a.out_frames, tunnel.b.in_frames);
    assert_eq!(tunnel.b.out_frames, tunnel.a.in_frames);
    for frames in [&tunnel.a.out_frames, &tunnel.b.out_frames] {
        assert!(frames.iter().any(|f| ether_type(f) == 0x0806));
        assert!(frames.iter().any(|f| ether_type(f) == 0x0800));
    }

    // On the outer wire, every IPv4 frame is a UDP datagram between the
    // VXLAN ports whose payload is VXLAN's header and an inner frame.
    let a_to_b = carried(&tunnel.a_to_b, VXLAN_PORT, VXLAN_PORT);
    let b_to_a = carried(&tunnel.b_to_a, VXLAN_PORT, VXLAN_PORT);
    let unwrapped = |d: &[u8]| unvxlan(d).expect("VXLAN").to_vec();
    assert_eq!(
        a_to_b.iter().map(|d| unwrapped(d)).collect::<Vec<_>>(),
        tunnel.a.out_frames
    );
    assert_eq!(
        b_to_a.iter().map(|d| unwrapped(d)).collect::<Vec<_>>(),
        tunnel.b.out_frames
    );
    // The inner addresses never appear in an outer IP header.
    for frame in tunnel.a_to_b.sent.iter().chain(&tunnel.b_to_a.sent) {
        if ether_type(frame) == 0x0800 {
            let packet = ipv4_of(frame);
            assert!(matches!(&packet[12..16], s if s == outer(1) || s == outer(2)));
        }
    }
}
