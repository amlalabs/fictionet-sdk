//! Stacks built from core's `Chain` and `Pair` with a layer swapped, each
//! run with traffic between two hosts over an in-memory wire. Every case
//! asserts on what the swapped layer did, so a swap that type-checks but
//! never carries a frame fails.

use fictionet_block::{Block, Boxed};
use std::alloc::Global;
use std::collections::VecDeque;

use fictionet_core::Address;
use fictionet_core::layer::{
    Arrival, Chain, Header, Holds, Layer, Learns, NoLesson, NoUnit, Pair, Pulled, Sending, Takes,
    Told,
};
use fictionet_core_examples::discard::{Call, Discard, Rfc6335};
use fictionet_interface_datagrams::{
    Datagram, DatagramEndpoints, Errored, IpSend, Leading, PortUnreachable, SendRefusal, Specific,
    TooBig, Up, Upward,
};
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest};
use fictionet_interface_frames::{Device, Wire};
use fictionet_interface_packets::{Frame, IpInput, LinkCast, Taken, ToIp};
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpState};
use fictionet_layer_ip::{
    ADDRESSES as IP_ADDRESSES, Arenas as IpArenas, Cidr4, Cidr6, Config as IpConfig, FREE, Ip,
    Limits as IpLimits, Memory as IpMemory, Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_ROUTE4,
    NO_ROUTE6, QUEUE, ROUTES as IP_ROUTES, Route4, Route6, SLOTS, Slot,
};
use fictionet_layer_link::{Config as LinkConfig, Link, Medium, OwnedLink};
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, Memory as TcpMemory, NO_RESET, Owed as TcpOwed,
    RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Arenas as UdpArenas, Config as UdpConfig, Entry, HostConfig as UdpHostConfig,
    Memory as UdpMemory, Meta, Queue as UdpQueue, Socket as UdpRow, Udp,
};
use smoltcp::wire::{IpProtocol, Ipv4Address, Ipv4Packet, UdpPacket};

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

const MTU: usize = 1500;
const TCP_BUF: usize = 8192;
const UDP_META: usize = 8;
const UDP_BYTES: usize = 4096;
const TCP_PORT: u16 = 80;
const UDP_PORT_A: u16 = 5000;
const UDP_PORT_B: u16 = 5001;
/// RFC 863: "A server listens for UDP datagrams on UDP port 9."
const DISCARD_PORT: u16 = 9;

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

const fn v4(last: u8) -> [u8; 4] {
    [10, 0, 0, last]
}

const fn v4_bits(last: u8) -> u32 {
    u32::from_be_bytes(v4(last))
}

fn ethernet_link(last: u8) -> Link<OwnedLink<Global>> {
    let mut link = Link::new(
        &LinkConfig::DEFAULT,
        host_arenas(),
        Medium::Ethernet,
        [2, 0, 0, 0, 0, last],
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new([last; 32]),
            dad: fictionet_core::DadSource::new([last ^ 0x80; 32]),
        },
        fictionet_layer_link::MTU,
    )
    .expect("link arenas");
    link.address4(fictionet_interface_packets::Address4Request::Install(
        v4_bits(last),
    ));
    link
}

fn ip(last: u8) -> Ip<IpArena> {
    let limits = IpLimits::new(3072);
    let need = fictionet_layer_ip::layout(&limits);
    let mut ip = Ip::new(
        IpConfig::new(MTU),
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
        address: v4_bits(last),
        prefix: 24,
    }));
    ip.configured();
    ip
}

fn tcp(last: u8) -> Tcp<Streams> {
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
    key[0] = last;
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

fn udp(last: u8, port: u16) -> Udp<Datagrams> {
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
        source4: v4_bits(last),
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

fn transports(last: u8) -> Pair<Tcp<Streams>, Udp<Datagrams>> {
    Pair::new(
        tcp(last),
        fictionet_layer_tcp::PROTOCOL,
        udp(last, if last == 1 { UDP_PORT_A } else { UDP_PORT_B }),
        fictionet_layer_udp::PROTOCOL,
    )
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
}

// ------------------------------------------------------------ the exchanges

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

/// A TCP connection from A to B, data each way, then both close.
fn tcp_exchange<A, B>(
    world: &mut World<A, B>,
    host_a: fn(&mut A) -> &mut Tcp<Streams>,
    host_b: fn(&mut B) -> &mut Tcp<Streams>,
) where
    A: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
    B: for<'a> Takes<'a, Below = Wire<&'a [u8]>>,
{
    let now = world.now;
    let listen = TcpHostCall::OpenPassive {
        row: 0,
        local_port: TCP_PORT,
        bound: TcpBound::Any,
    };
    let b = host_b(&mut world.b);
    let answer = b.host_call(now, listen);
    let name_b = opened(answer);
    let connect = TcpHostCall::OpenActive {
        row: 0,
        local_address: Address::V4(v4(1)),
        local_port: 40000,
        remote_address: Address::V4(v4(2)),
        remote_port: TCP_PORT,
    };
    let a = host_a(&mut world.a);
    let answer = a.host_call(now, connect);
    let name_a = opened(answer);
    world.settle();
    assert_eq!(
        state(host_a(&mut world.a), name_a),
        Some(TcpState::Established)
    );
    assert_eq!(
        state(host_b(&mut world.b), name_b),
        Some(TcpState::Established)
    );

    let ask = b"GET / over a swapped stack";
    let now = world.now;
    assert_eq!(send(host_a(&mut world.a), now, name_a, ask), ask.len());
    world.settle();
    let now = world.now;
    assert_eq!(read_all(host_b(&mut world.b), now, name_b), ask);

    let answer = b"200 from the other host";
    assert_eq!(
        send(host_b(&mut world.b), now, name_b, answer),
        answer.len()
    );
    world.settle();
    let now = world.now;
    assert_eq!(read_all(host_a(&mut world.a), now, name_a), answer);

    let close_a = TcpHostCall::Close { name: name_a };
    let _ = host_a(&mut world.a).host_call(now, close_a);
    world.settle();
    let close_b = TcpHostCall::Close { name: name_b };
    let _ = host_b(&mut world.b).host_call(world.now, close_b);
    world.settle();
    assert_eq!(state(host_b(&mut world.b), name_b), None);
    assert_eq!(
        state(host_a(&mut world.a), name_a),
        Some(TcpState::TimeWait)
    );
}

const fn outbound(source_port: u16) -> Entry {
    Entry::Outbound {
        source_port,
        tos: 0,
        hop_limit: None,
        df_mode: fictionet_interface_datagrams::DfMode::Want,
        source: fictionet_layer_udp::SourceCheck::Unchecked,
        options: Leading::NONE,
    }
}

/// Queues one UDP datagram on `row` from host 1 to host 2's `port`.
fn udp_send(row: &mut UdpRow<Vec<Meta>, Vec<u8>>, port: u16, data: &[u8]) {
    assert!(row.tx.push(
        Address::V4(v4(1)),
        Address::V4(v4(2)),
        port,
        outbound(UDP_PORT_A),
        &[],
        data,
    ));
}

/// The next datagram `row` received.
fn udp_receive(row: &mut UdpRow<Vec<Meta>, Vec<u8>>) -> Vec<u8> {
    let data = row.rx.front_data().to_vec();
    row.rx.pop();
    data
}

/// The `EtherType` of an Ethernet frame (IEEE 802.3 3.2.6).
const fn ether_type(frame: &[u8]) -> u16 {
    u16::from_be_bytes([frame[12], frame[13]])
}

// --------------------------------------------- 1. the real stack, generically

type Real = Chain<Chain<Link<OwnedLink<Global>>, Ip<IpArena>>, Pair<Tcp<Streams>, Udp<Datagrams>>>;

fn real(last: u8) -> Real {
    Chain::new(Chain::new(ethernet_link(last), ip(last)), transports(last))
}

#[test]
fn out_of_order_ipv4_fragments_deliver_udp_larger_than_the_link_mtu() {
    let link = Link::new(
        &LinkConfig::DEFAULT,
        host_arenas(),
        Medium::Ip,
        [0; 6],
        fictionet_layer_link::Sources {
            nd: fictionet_core::NdSource::new([2; 32]),
            dad: fictionet_core::DadSource::new([0x82; 32]),
        },
        fictionet_layer_link::MTU,
    )
    .expect("link arenas");
    let mut stack = Chain::new(Chain::new(link, ip(2)), transports(2));

    let payload: Vec<u8> = (0..2400).map(|byte| (byte % 251) as u8).collect();
    let source = Ipv4Address::from(v4(1));
    let destination = Ipv4Address::from(v4(2));
    let mut datagram = vec![0; 8 + payload.len()];
    let len = u16::try_from(datagram.len()).unwrap();
    let mut udp = UdpPacket::new_unchecked(&mut datagram);
    udp.set_src_port(UDP_PORT_A);
    udp.set_dst_port(UDP_PORT_B);
    udp.set_len(len);
    udp.payload_mut().copy_from_slice(&payload);
    udp.fill_checksum(&source.into(), &destination.into());

    let split = MTU - fictionet_layer_ip::HEADER4;
    let fragment = |offset, more, body: &[u8]| {
        let mut bytes = vec![0; fictionet_layer_ip::HEADER4 + body.len()];
        let len = u16::try_from(bytes.len()).unwrap();
        assert!(usize::from(len) <= MTU);
        let mut packet = Ipv4Packet::new_unchecked(&mut bytes);
        packet.set_version(4);
        packet.set_header_len(20);
        packet.set_total_len(len);
        packet.set_ident(1);
        packet.set_more_frags(more);
        packet.set_frag_offset(u16::try_from(offset).unwrap());
        packet.set_hop_limit(64);
        packet.set_next_header(IpProtocol::Udp);
        packet.set_src_addr(source);
        packet.set_dst_addr(destination);
        packet.payload_mut().copy_from_slice(body);
        packet.fill_checksum();
        bytes
    };
    let final_fragment = fragment(split, false, &datagram[split..]);
    let first_fragment = fragment(0, true, &datagram[..split]);
    let _ = stack.arrive(
        1,
        Wire {
            bytes: &final_fragment,
        },
    );
    assert_eq!(real_udp(&mut stack).rx.front_data(), &[]);
    let _ = stack.arrive(
        1,
        Wire {
            bytes: &first_fragment,
        },
    );
    let received = udp_receive(real_udp(&mut stack));
    assert_eq!(received.len(), payload.len());
    assert_eq!(received, payload);
}

const fn real_tcp(s: &mut Real) -> &mut Tcp<Streams> {
    &mut s.upper.first
}

fn real_udp(s: &mut Real) -> &mut UdpRow<Vec<Meta>, Vec<u8>> {
    &mut s.upper.second.rows[0]
}

#[test]
fn real_stack_carries_tcp_and_udp() {
    let mut world = World::new(real(1), real(2));
    tcp_exchange(&mut world, real_tcp, real_tcp);

    udp_send(real_udp(&mut world.a), UDP_PORT_B, b"one datagram");
    world.settle();
    assert_eq!(udp_receive(real_udp(&mut world.b)), b"one datagram");

    // The link was Ethernet all through: ARP (0x0806) resolved the peer,
    // and every other frame carried IPv4 (0x0800).
    let types: Vec<u16> = world.a_to_b.sent.iter().map(|f| ether_type(f)).collect();
    assert!(types.contains(&0x0806));
    assert!(types.iter().all(|t| matches!(t, 0x0800 | 0x0806)));
}

// ------------------------------------------ 2. UDP swapped for RFC 863 Discard

/// core-examples' Discard service as the second transport of the pair.
///
/// Discard's own types are fixed for the top of a stack that never sends:
/// it takes `&[u8]`, refuses with and sends `NoUnit`, and fails a send with
/// `NoUnit`. A pair's transports must share what they take from IP and
/// IP's send refusal (`SendRefusal`), and `Chain` keeps one send refusal
/// all through, so neither `Pair<Tcp, Discard>` nor `Chain<_, Discard>`
/// under the pair type-checks. This wrapper is the port: it takes IP's
/// datagram, hands the real service the datagram's octets in place, and
/// asks the service everything else.
struct DiscardOverIp {
    service: Discard,
}

/// The Discard service sends nothing, so it learns no path to tell IP of.
impl Learns for DiscardOverIp {
    type Lesson = TooBig;

    fn learned(&mut self) -> Option<TooBig> {
        None
    }
}

impl Layer for DiscardOverIp {
    type Request = NoUnit;
    type Requested = IpSend<u32, Leading>;
    type Unsendable = SendRefusal;

    fn header(&mut self, request: &NoUnit) -> Sending<IpSend<u32, Leading>, SendRefusal> {
        match self.service.header(request) {
            Sending::Now(head) => match head.requested {},
            Sending::Later => Sending::Later,
            Sending::Never(never) => match never {},
        }
    }

    fn want(&mut self, now: u64, request: &NoUnit) {
        self.service.want(now, request);
    }

    fn prepare(&mut self, now: u64) -> Option<Header<IpSend<u32, Leading>>> {
        match self.service.prepare(now) {
            Some(head) => match head.requested {},
            None => None,
        }
    }

    fn emit(&mut self, now: u64, out: &mut [u8]) {
        self.service.emit(now, out);
    }

    fn unsent(&mut self, _now: u64, _why: SendRefusal) {
        // `prepare` never answers an output, so none can be unsent.
    }

    fn wrap(&mut self, now: u64, request: &NoUnit, out: &mut [u8]) {
        self.service.wrap(now, request, out);
    }

    fn wake(&self) -> u64 {
        self.service.wake()
    }
}

impl Holds for DiscardOverIp {
    type Answer = ();

    fn release(&mut self, now: u64, refused: Option<()>) {
        self.service.release(now, refused);
    }
}

impl<'a> Takes<'a> for DiscardOverIp {
    type Below = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;
    type Above = NoUnit;
    type Refusal = PortUnreachable<Datagram<&'a [u8]>>;
    type UpperRefusal = NoUnit;

    fn arrive(&mut self, now: u64, below: Self::Below) -> Arrival<NoUnit, Self::Refusal> {
        let Up::Upward(Upward::Transport { d, .. }) = below else {
            return Arrival::Done;
        };
        match self.service.arrive(now, d.datagram()) {
            Arrival::Done => Arrival::Done,
            Arrival::Held => Arrival::Held,
            Arrival::Up(never) | Arrival::Refused(never) => match never {},
        }
    }

    fn refused(&mut self, _now: u64, why: NoUnit) {
        match why {}
    }

    fn held(&'a self) -> Option<NoUnit> {
        self.service.held()
    }

    fn held_refused(&self, why: NoUnit) {
        match why {}
    }

    fn pull(&mut self, now: u64) -> Pulled<NoUnit> {
        self.service.pull(now)
    }
}

type WithDiscard =
    Chain<Chain<Link<OwnedLink<Global>>, Ip<IpArena>>, Pair<Tcp<Streams>, DiscardOverIp>>;

fn with_discard(last: u8) -> WithDiscard {
    Chain::new(
        Chain::new(ethernet_link(last), ip(last)),
        Pair::new(
            tcp(last),
            fictionet_layer_tcp::PROTOCOL,
            DiscardOverIp {
                service: Discard::new::<Rfc6335>(DISCARD_PORT).expect("port 9"),
            },
            fictionet_layer_udp::PROTOCOL,
        ),
    )
}

const fn discard_tcp(s: &mut WithDiscard) -> &mut Tcp<Streams> {
    &mut s.upper.first
}

#[test]
fn discard_in_place_of_udp_consumes_and_tcp_still_works() {
    let mut world = World::new(real(1), with_discard(2));
    tcp_exchange(&mut world, real_tcp, discard_tcp);
    assert_eq!(
        world
            .b
            .upper
            .second
            .service
            .call(world.now, Call::Discarded),
        0
    );

    let answered_before = world.b_to_a.sent.len();
    udp_send(real_udp(&mut world.a), DISCARD_PORT, b"thrown away");
    udp_send(real_udp(&mut world.a), DISCARD_PORT, b"and this too");
    world.settle();

    // Both datagrams reached the service and were thrown away: "No
    // response is sent", so host 2 sent nothing back, not even the ICMP
    // Protocol Unreachable IP sends for a protocol no layer takes.
    assert_eq!(
        world
            .b
            .upper
            .second
            .service
            .call(world.now, Call::Discarded),
        2
    );
    assert_eq!(world.b_to_a.sent.len(), answered_before);
}

// -------------------------------- 3. the link swapped for a raw IP link

/// A link with no header: an IP packet is the frame (a point-to-point
/// medium such as a tunnel). It hands up every frame by its version and
/// counts what passed it each way.
#[derive(Default)]
struct RawIp {
    up: usize,
    down: usize,
}

/// IP learns nothing the link must be told.
impl Told<NoLesson> for RawIp {
    fn told(&mut self, _now: u64, lesson: NoLesson) {
        match lesson {}
    }
}

impl Layer for RawIp {
    type Request = Frame<u32>;
    type Requested = Device;
    type Unsendable = SendRefusal;

    fn header(&mut self, request: &Frame<u32>) -> Sending<Device, SendRefusal> {
        if request.bytes as usize > MTU {
            return Sending::Never(SendRefusal::TooLarge(MTU as u32));
        }
        Sending::Now(Header {
            len: 0,
            requested: Device,
            least: 0,
        })
    }

    fn want(&mut self, _now: u64, _request: &Frame<u32>) {}

    fn prepare(&mut self, _now: u64) -> Option<Header<Device>> {
        None
    }

    fn emit(&mut self, _now: u64, _out: &mut [u8]) {}

    fn unsent(&mut self, _now: u64, _why: SendRefusal) {}

    fn wrap(&mut self, _now: u64, _request: &Frame<u32>, _out: &mut [u8]) {
        self.down += 1;
    }

    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for RawIp {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

impl<'a> Takes<'a> for RawIp {
    type Below = Wire<&'a [u8]>;
    type Above = ToIp<&'a [u8]>;
    type Refusal = Device;
    type UpperRefusal = Taken;

    fn arrive(&mut self, _now: u64, below: Wire<&'a [u8]>) -> Arrival<ToIp<&'a [u8]>, Device> {
        let Some(first) = below.bytes.first() else {
            return Arrival::Done;
        };
        self.up += 1;
        match first >> 4 {
            4 => Arrival::Up(ToIp::Packet(IpInput::Ipv4 {
                bytes: below.bytes,
                link: LinkCast::Unicast,
            })),
            6 => Arrival::Up(ToIp::Packet(IpInput::Ipv6 {
                bytes: below.bytes,
                multicast: false,
            })),
            _ => Arrival::Done,
        }
    }

    fn refused(&mut self, _now: u64, _why: Taken) {}

    fn held(&'a self) -> Option<ToIp<&'a [u8]>> {
        None
    }

    fn held_refused(&self, _why: Taken) {}

    fn pull(&mut self, _now: u64) -> Pulled<ToIp<&'a [u8]>> {
        Pulled::Nothing
    }
}

type OverRaw = Chain<Chain<RawIp, Ip<IpArena>>, Pair<Tcp<Streams>, Udp<Datagrams>>>;

fn over_raw(last: u8) -> OverRaw {
    Chain::new(Chain::new(RawIp::default(), ip(last)), transports(last))
}

const fn raw_tcp(s: &mut OverRaw) -> &mut Tcp<Streams> {
    &mut s.upper.first
}

#[test]
fn raw_ip_link_in_place_of_ethernet_carries_tcp() {
    let mut world = World::new(over_raw(1), over_raw(2));
    tcp_exchange(&mut world, raw_tcp, raw_tcp);

    // Every frame on the wire is a bare IPv4 packet (version 4, a 20-octet
    // header), with no Ethernet header and no ARP, and each one went
    // through the swapped link both ways.
    let sent = world.a_to_b.sent.len() + world.b_to_a.sent.len();
    assert!(sent > 0);
    for frame in world.a_to_b.sent.iter().chain(&world.b_to_a.sent) {
        assert_eq!(frame[0], 0x45);
        assert_eq!(
            usize::from(u16::from_be_bytes([frame[2], frame[3]])),
            frame.len()
        );
    }
    assert_eq!(world.a.lower.lower.down, world.a_to_b.sent.len());
    assert_eq!(world.b.lower.lower.down, world.b_to_a.sent.len());
    assert_eq!(world.a.lower.lower.up + world.b.lower.lower.up, sent);
}

// ---------------------------------------- 4. UDP alone over a stub network

/// A network layer that is not `crates/layers/ip`: it writes a 20-octet header of
/// its own and hands UDP the shared `Datagram` record. It checks nothing,
/// routes nothing and fragments nothing.
///
/// The stub reads its traffic field at octet 1, its length at octets 2 and
/// 3, its protocol at octet 9, and its addresses at octets 12 and 16.
#[derive(Default)]
struct StubNet {
    up: usize,
    down: usize,
    unreachable: usize,
}

/// This network layer keeps no path MTU: what UDP learned of a path
/// changes nothing here.
impl Told<TooBig> for StubNet {
    fn told(&mut self, _now: u64, _lesson: TooBig) {}
}

const STUB_HEADER: usize = 20;

fn put_address(out: &mut [u8], at: usize, address: Address) {
    if let Address::V4(octets) = address {
        out[at..at + 4].copy_from_slice(&octets);
    }
}

impl Layer for StubNet {
    type Request = IpSend<u32, Leading>;
    type Requested = ();
    type Unsendable = SendRefusal;

    fn header(&mut self, request: &IpSend<u32, Leading>) -> Sending<(), SendRefusal> {
        let both_v4 = matches!(request.source, Address::V4(_))
            && matches!(request.destination, Address::V4(_));
        if !both_v4 {
            return Sending::Never(SendRefusal::Arguments);
        }
        Sending::Now(Header {
            len: STUB_HEADER,
            requested: (),
            least: 0,
        })
    }

    fn want(&mut self, _now: u64, _request: &IpSend<u32, Leading>) {}

    fn prepare(&mut self, _now: u64) -> Option<Header<()>> {
        None
    }

    fn emit(&mut self, _now: u64, _out: &mut [u8]) {}

    fn unsent(&mut self, _now: u64, _why: SendRefusal) {}

    fn wrap(&mut self, _now: u64, request: &IpSend<u32, Leading>, out: &mut [u8]) {
        let total = u16::try_from(out.len()).expect("a stub packet fits 16 bits");
        out[..STUB_HEADER].fill(0);
        out[0] = 0x40;
        out[1] = request.tos;
        out[2..4].copy_from_slice(&total.to_be_bytes());
        out[9] = request.protocol;
        put_address(out, 12, request.source);
        put_address(out, 16, request.destination);
        self.down += 1;
    }

    fn wake(&self) -> u64 {
        u64::MAX
    }
}

impl Holds for StubNet {
    type Answer = ();

    fn release(&mut self, _now: u64, _refused: Option<()>) {}
}

impl<'a> Takes<'a> for StubNet {
    type Below = Wire<&'a [u8]>;
    type Above = Up<Datagram<&'a [u8]>, Errored<&'a [u8]>>;
    type Refusal = ();
    type UpperRefusal = PortUnreachable<Datagram<&'a [u8]>>;

    fn arrive(&mut self, _now: u64, below: Wire<&'a [u8]>) -> Arrival<Self::Above, ()> {
        let packet = below.bytes;
        if packet.len() < STUB_HEADER {
            return Arrival::Done;
        }
        let end = u16::from_be_bytes([packet[2], packet[3]]);
        if usize::from(end) > packet.len() {
            return Arrival::Done;
        }
        self.up += 1;
        let endpoints = DatagramEndpoints::V4 {
            source: u32::from_be_bytes(packet[12..16].try_into().unwrap()),
            destination: u32::from_be_bytes(packet[16..20].try_into().unwrap()),
        };
        Arrival::Up(Up::Upward(Upward::Transport {
            protocol: packet[9],
            d: Datagram {
                packet,
                endpoints,
                traffic_class: packet[1],
                delivery: endpoints.delivery(LinkCast::Unicast, false),
                source_class: endpoints.source_class(false, false),
                start: STUB_HEADER as u32,
                end: u32::from(end),
                specific: Specific::Destination,
                link: LinkCast::Unicast,
                reply_allowed: true,
                directed_broadcast: false,
                source_directed_broadcast: false,
                from_outside: true,
                source_anycast: false,
                options_start: 20,
                options_apart: 0,
            },
        }))
    }

    /// UDP refused the datagram for want of a socket; a network layer would
    /// answer with ICMP Port Unreachable. The stub counts it.
    fn refused(&mut self, _now: u64, _why: PortUnreachable<Datagram<&'a [u8]>>) {
        self.unreachable += 1;
    }

    fn held(&'a self) -> Option<Self::Above> {
        None
    }

    fn held_refused(&self, _why: PortUnreachable<Datagram<&'a [u8]>>) {}

    fn pull(&mut self, _now: u64) -> Pulled<Self::Above> {
        Pulled::Nothing
    }
}

type UdpOverStub = Chain<StubNet, Udp<Datagrams>>;

fn udp_over_stub(last: u8, port: u16) -> UdpOverStub {
    Chain::new(StubNet::default(), udp(last, port))
}

#[test]
fn udp_runs_over_a_stub_network_layer() {
    let mut world = World::new(udp_over_stub(1, UDP_PORT_A), udp_over_stub(2, UDP_PORT_B));

    udp_send(&mut world.a.upper.rows[0], UDP_PORT_B, b"over the stub");
    world.settle();
    assert_eq!(udp_receive(&mut world.b.upper.rows[0]), b"over the stub");

    // The packet on the wire is the stub's: its header, protocol 17, then
    // UDP's eight octets and the data.
    let packet = &world.a_to_b.sent[0];
    assert_eq!(packet.len(), STUB_HEADER + 8 + b"over the stub".len());
    assert_eq!(packet[9], fictionet_layer_udp::PROTOCOL);
    assert_eq!(world.a.lower.down, 1);
    assert_eq!(world.b.lower.up, 1);

    // A datagram to a port no socket is bound to: UDP refuses it, and the
    // refusal reaches the stub through the chain.
    udp_send(&mut world.a.upper.rows[0], 7, b"no socket on 7");
    world.settle();
    assert_eq!(world.b.lower.up, 2);
    assert_eq!(world.b.lower.unreachable, 1);
    assert_eq!(world.b.upper.rows[0].rx.front_data(), b"");
}
