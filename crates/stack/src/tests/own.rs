//! The stack's own facts hold after every call `net` makes.
//!
//! The proofs of the driven stack carry `StackDriven.Own`
//! (`crates/stack/verification/proofs/StackProofs/Top/Driven/Own.lean`): facts about
//! the stack and its upper that no layer's relation states. These tests
//! drive two stacks through the fused entrances, as `fictionet-net` does,
//! and check every clause after every call:
//!
//! * `link_due`: the stack's link deadline is `min(link.due, link.arp_due)`;
//! * `link_clock`: the link's clock is never past the stack's (it moves
//!   when the link is called, as in core's join);
//! * `ip_fits_link`: on a bare IP link, the link's MTU for either family
//!   is IP's (IP's MTU check is the link's);
//! * `ip_clock`: IP's clock is never past the stack's (`advance_clock`
//!   clamps the stack's clock and every IP call is given it).

extern crate std;

use fictionet_core::Address;
use fictionet_core::layer::call_time;
use fictionet_interface_datagrams_with_ports::{SendRequest, ToUdp};
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_ip::{Cidr4, Cidr6, NO_CIDR4, NO_CIDR6};
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, EARLY_RUNS, Memory as TcpMemory, NO_RESET,
    Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp, layout,
};
use std::{vec, vec::Vec};

use crate::sockets::{SocketSet, TcpEntry, UdpEntry};
use crate::tests::egress;
use crate::{
    HostStack, IFACE_MAX_ADDR_COUNT, Routing, TcpEthStep, TcpIpStep, UdpEthStep, UdpIpStep,
    time::Duration,
};

struct Streams;
impl crate::sockets::TcpMemory for Streams {
    type Entries = Vec<TcpEntry>;
}
impl crate::sockets::UdpMemory for Datagrams {
    type Entries = Vec<UdpEntry>;
    fn set_addresses(held: &mut Addresses, addresses: Addresses) {
        *held = addresses;
    }
}
impl TcpMemory for Streams {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = [TcpOwed; RESETS];
}

type UdpRow = Socket<Vec<Meta>, Vec<u8>>;
struct Datagrams;
impl UdpMemory for Datagrams {
    type Meta = Vec<Meta>;
    type Payload = Vec<u8>;
    type Rows = Vec<UdpRow>;
    type Addresses = Addresses;
    const BOOTSTRAP: Bootstrap = Bootstrap::Off;
}

const BUF: usize = 16384;

const fn v4(last: u8) -> u32 {
    u32::from_be_bytes([10, 0, 0, last])
}

const fn v6(last: u8) -> u128 {
    0xfd00_0000_0000_0000_0000_0000_0000_0000 | last as u128
}

/// Every clause of `StackDriven.Own` on `stack` and `up`.
fn own(stack: &HostStack, up: &SocketSet<Streams, Datagrams>) {
    assert_eq!(
        stack.link_due,
        stack.link.due.min(stack.link.arp_due),
        "link_due"
    );
    assert!(stack.link.now <= call_time(stack.last_now), "link_clock");
    let _ = up;
    if matches!(stack.link.medium, LinkMedium::Ip) {
        let mtu = stack.ip.mtu();
        assert_eq!(
            stack.link.mtu_for(&Address::v4(v4(9))) as usize,
            mtu,
            "ip_fits_link (IPv4)"
        );
        assert_eq!(
            stack.link.mtu_for(&Address::v6(v6(9))) as usize,
            mtu,
            "ip_fits_link (IPv6)"
        );
    }
    assert!(stack.ip.host.now <= stack.last_now, "ip_clock");
}

/// What one transport's egress step did.
enum Went {
    Sent,
    Retry,
    Nothing,
}

fn tcp(last: u8) -> Tcp<Streams> {
    let conn = Conn::closed(
        vec![0; BUF],
        vec![0; BUF],
        vec![Run::EMPTY; EARLY_RUNS],
        vec![Run::EMPTY; runs_for(BUF)],
    );
    let config = TcpConfig {
        connections: 1,
        receive_bytes: BUF,
        send_bytes: BUF,
        runs: runs_for(BUF),
        early_runs: EARLY_RUNS,
        resets: RESETS,
    };
    Tcp::new(
        &config,
        TcpArenas {
            rows: vec![conn],
            owed: [NO_RESET; RESETS],
        },
        [last; 32],
    )
    .unwrap()
}

fn udp(last: u8, mtu: usize) -> Udp<Datagrams> {
    let config = UdpConfig {
        sockets: 1,
        entries: 4,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let need = layout(&config);
    let row = Socket {
        port: 0,
        waiting: 0,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
        tx: Queue::new(vec![Meta::EMPTY; need.entries], vec![0; need.payload_bytes]),
    };
    let host = HostConfig {
        source4: v4(last),
        source6: v6(last),
        size4_max: mtu - fictionet_layer_ip::HEADER4,
        size6_max: mtu.saturating_sub(fictionet_layer_ip::HEADER6),
        ephemeral_key: [last; 32],
    };
    Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap()
}

/// A stack and its transports, at `10.0.0.<last>/24` and `fd00::<last>/64`.
struct Node {
    stack: HostStack,
    up: SocketSet<Streams, Datagrams>,
}

impl Node {
    fn new(medium: LinkMedium, last: u8, mtu: usize) -> Self {
        let mut stack = HostStack::new(
            crate::host_arenas(),
            crate::ip_arenas(1500, 16),
            medium,
            [2, 0, 0, 0, 0, last],
            mtu,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([last; 32]),
                dad: fictionet_core::DadSource::new([last ^ 0x80; 32]),
            },
            fictionet_core::Ipv4IdKey::new([3; 32]),
            0,
        )
        .unwrap();
        let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        addrs4[0] = Cidr4 {
            address: v4(last),
            prefix: 24,
        };
        let mut addrs6 = [NO_CIDR6; IFACE_MAX_ADDR_COUNT];
        addrs6[0] = Cidr6 {
            address: v6(last),
            prefix: 64,
        };
        assert!(stack.configure(&addrs4, 1, &addrs6, 1, &Routing::NONE));
        let node = Self {
            stack,
            up: egress::upper(tcp(last), udp(last, mtu), mtu as u32, 5000),
        };
        node.own();
        node
    }

    fn own(&self) {
        own(&self.stack, &self.up);
    }

    /// `advance_time`: the stack's clock. The layers' clocks move when
    /// they are next called.
    fn clock(&mut self, raw: u64) {
        self.stack.advance_clock(raw);
        self.own();
    }

    /// Every frame the node sends at `raw`, as `fictionet-net`'s poll
    /// drives the fused entrances (the pull, then the egress steps in
    /// core's join's order), the facts checked after each call.
    fn poll(&mut self, raw: u64) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        self.clock(raw);
        let _ = self.stack.poll_maintenance_now(&mut self.up);
        self.own();
        let ethernet = !self.stack.is_ip_medium();
        for _ in 0..512 {
            if self.lower(&mut out) {
                continue;
            }
            let went = if self.stack.tcp_first() {
                match self.tcp_step(ethernet, &mut out) {
                    Went::Nothing => self.udp_step(ethernet, &mut out),
                    went => went,
                }
            } else {
                match self.udp_step(ethernet, &mut out) {
                    Went::Nothing => self.tcp_step(ethernet, &mut out),
                    went => went,
                }
            };
            self.own();
            match went {
                Went::Sent => {}
                Went::Retry => {
                    if !self.lower(&mut out) {
                        return out;
                    }
                }
                Went::Nothing => return out,
            }
        }
        panic!("the egress never ended");
    }

    /// The link's or IP's own frame, if either has one.
    fn lower(&mut self, out: &mut Vec<Vec<u8>>) -> bool {
        let step = self.stack.prepare_lower();
        self.own();
        let Some(step) = step else {
            return false;
        };
        let mut frame = vec![0; step.frame_len()];
        self.stack.emit_lower(&step, &mut frame);
        self.own();
        out.push(frame);
        true
    }

    fn tcp_step(&mut self, ethernet: bool, out: &mut Vec<Vec<u8>>) -> Went {
        if ethernet {
            match self.stack.prepare_tcp_eth(&mut self.up.tcp.host) {
                TcpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
                TcpEthStep::Emit(plan) => {
                    self.own();
                    let mut frame = vec![0; plan.frame_len];
                    self.stack
                        .emit_tcp_eth(&mut self.up.tcp.host, &plan, &mut frame);
                    out.push(frame);
                    Went::Sent
                }
                TcpEthStep::Retry => Went::Retry,
                TcpEthStep::None => Went::Nothing,
            }
        } else {
            match self.stack.prepare_tcp_ip(&mut self.up.tcp.host) {
                TcpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
                TcpIpStep::Emit(plan) => {
                    self.own();
                    let mut frame = vec![0; plan.total];
                    self.stack
                        .emit_tcp_ip(&mut self.up.tcp.host, &plan, &mut frame);
                    out.push(frame);
                    Went::Sent
                }
                TcpIpStep::Retry => Went::Retry,
                TcpIpStep::None => Went::Nothing,
            }
        }
    }

    fn udp_step(&mut self, ethernet: bool, out: &mut Vec<Vec<u8>>) -> Went {
        if ethernet {
            match self.stack.prepare_udp_eth(&mut self.up.udp.udp) {
                UdpEthStep::Local(_) => panic!("nothing here goes to the host itself"),
                UdpEthStep::Emit(plan) => {
                    self.own();
                    let mut frame = vec![0; plan.frame_len];
                    self.stack
                        .emit_udp_eth(&mut self.up.udp.udp, &plan, &mut frame);
                    out.push(frame);
                    Went::Sent
                }
                UdpEthStep::Retry => Went::Retry,
                UdpEthStep::None => Went::Nothing,
            }
        } else {
            match self.stack.prepare_udp_ip(&mut self.up.udp.udp) {
                UdpIpStep::Local(_) => panic!("nothing here goes to the host itself"),
                UdpIpStep::Emit(plan) => {
                    self.own();
                    let mut frame = vec![0; plan.total];
                    self.stack
                        .emit_udp_ip(&mut self.up.udp.udp, &plan, &mut frame);
                    out.push(frame);
                    Went::Sent
                }
                UdpIpStep::Retry => Went::Retry,
                UdpIpStep::None => Went::Nothing,
            }
        }
    }

    /// Takes `frames` through each fused ingress entrance in turn.
    fn deliver(&mut self, frames: &[Vec<u8>]) {
        for (i, frame) in frames.iter().enumerate() {
            match (i % 2, self.stack.is_ip_medium()) {
                (0, _) => self.stack.deliver_frame(&mut self.up, frame),
                (_, true) => self.stack.deliver_frame_ip(&mut self.up, frame),
                (_, false) => self.stack.deliver_frame_eth(&mut self.up, frame),
            }
            self.own();
        }
    }
}

/// Two nodes on one wire, `a` at `.1` and `b` at `.2`.
struct World {
    a: Node,
    b: Node,
    now: u64,
}

impl World {
    fn new(medium: LinkMedium, mtu: usize) -> Self {
        Self {
            a: Node::new(medium, 1, mtu),
            b: Node::new(medium, 2, mtu),
            now: 0,
        }
    }

    /// Polls both nodes and carries their frames until the wire is quiet;
    /// `b` is polled with a clock running behind `a`'s, so its raw times
    /// go backwards against the stack's.
    fn settle(&mut self) {
        for round in 0..400u64 {
            let from_a = self.a.poll(self.now);
            let from_b = self.b.poll(self.now.saturating_sub(round % 3));
            if from_a.is_empty() && from_b.is_empty() {
                return;
            }
            self.b.deliver(&from_a);
            self.a.deliver(&from_b);
        }
        panic!("the wire never went quiet");
    }
}

fn host(tcp: &mut Tcp<Streams>, now: u64, call: TcpHostCall) -> TcpHostAnswer {
    tcp.host_call(now, call)
}

fn named(answer: TcpHostAnswer) -> TcpName {
    match answer {
        TcpHostAnswer::Named(name) => name,
        other => panic!("OPEN answered {other:?}"),
    }
}

fn send(tcp: &mut Tcp<Streams>, now: u64, name: TcpName, data: &[u8]) {
    let (first, _) = tcp.send_room(name).unwrap();
    let n = data.len().min(first.len());
    first[..n].copy_from_slice(&data[..n]);
    let _ = host(
        tcp,
        now,
        TcpHostCall::SendWritten {
            name,
            count: n,
            urgent: false,
        },
    );
}

fn read(tcp: &mut Tcp<Streams>, now: u64, name: TcpName) {
    let (first, second) = tcp.readable(name);
    let n = first.len() + second.len();
    if n > 0 {
        let _ = host(tcp, now, TcpHostCall::ReceiveRead { name, count: n });
    }
}

fn udp_send(node: &mut Node, now: u64, destination: Address, len: usize) {
    let data = vec![7; len];
    let mut scratch = [0u8; 16];
    let _ = node.up.udp.udp.call(
        now,
        ToUdp::Send(SendRequest {
            src_port: 5000,
            source: None,
            destination,
            dst_port: 5000,
            data: &data,
            options: &[],
            ttl: None,
            tos: None,
            dont_fragment: false,
            checksum_off: false,
        }),
        &mut scratch,
    );
    node.own();
}

/// The ones' complement sum of `bytes` from `sum`, folded (RFC 1071).
fn fold(mut sum: u32, bytes: &[u8]) -> u16 {
    for pair in bytes.chunks(2) {
        sum += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// A Router Advertisement from `fe80::1` to all nodes, router lifetime
/// 1800 s, with an MTU option of `mtu` (RFC 4861 4.2, 4.6.4), as an IPv6
/// packet, prefixed by an Ethernet header when `eth`.
fn router_advertisement(mtu: u32, eth: bool) -> Vec<u8> {
    let source: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
    let destination: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
    let mut icmp = vec![134, 0, 0, 0, 64, 0, 0x07, 0x08, 0, 0, 0, 0, 0, 0, 0, 0];
    icmp.extend_from_slice(&[5, 1, 0, 0]);
    icmp.extend_from_slice(&mtu.to_be_bytes());
    let mut pseudo = Vec::new();
    pseudo.extend_from_slice(&source.to_be_bytes());
    pseudo.extend_from_slice(&destination.to_be_bytes());
    pseudo.extend_from_slice(&(icmp.len() as u32).to_be_bytes());
    pseudo.extend_from_slice(&[0, 0, 0, 58]);
    pseudo.extend_from_slice(&icmp);
    let sum = fold(0, &pseudo);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut packet = Vec::new();
    if eth {
        packet.extend_from_slice(&[0x33, 0x33, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0x77, 0x86, 0xdd]);
    }
    packet.extend_from_slice(&[0x60, 0, 0, 0]);
    packet.extend_from_slice(&(icmp.len() as u16).to_be_bytes());
    packet.extend_from_slice(&[58, 255]);
    packet.extend_from_slice(&source.to_be_bytes());
    packet.extend_from_slice(&destination.to_be_bytes());
    packet.extend_from_slice(&icmp);
    packet
}

/// A connection, TCP data both ways, UDP on both families, a Router
/// Advertisement lowering the MTU and the clock running past every
/// timer: the facts hold after every call.
fn exercise(medium: LinkMedium, mtu: usize) {
    let mut w = World::new(medium, mtu);
    w.now = 3000;
    w.settle();
    let server = named(host(
        &mut w.b.up.tcp.host,
        w.now,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: fictionet_interface_streams::tcp::TcpBound::Any,
        },
    ));
    let client = named(host(
        &mut w.a.up.tcp.host,
        w.now,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(v4(1)),
            local_port: 40000,
            remote_address: Address::v4(v4(2)),
            remote_port: 80,
        },
    ));
    w.a.own();
    w.b.own();
    w.settle();
    for round in 0..20u64 {
        w.now += 7;
        send(&mut w.a.up.tcp.host, w.now, client, &[round as u8; 900]);
        send(&mut w.b.up.tcp.host, w.now, server, &[round as u8; 300]);
        w.a.own();
        w.b.own();
        w.settle();
        read(&mut w.b.up.tcp.host, w.now, server);
        read(&mut w.a.up.tcp.host, w.now, client);
        udp_send(&mut w.a, w.now, Address::v4(v4(2)), 64);
        udp_send(&mut w.a, w.now, Address::v6(v6(2)), 64);
        w.settle();
    }
    w.a.stack
        .learn_neighbour4(&mut w.a.up, v4(2), [2, 0, 0, 0, 0, 2]);
    w.a.own();
    let ethernet = matches!(medium, LinkMedium::Ethernet);
    w.b.deliver(&[
        router_advertisement(1280, ethernet),
        router_advertisement(1280, ethernet),
    ]);
    w.now += 1;
    w.settle();
    udp_send(&mut w.b, w.now, Address::v6(v6(1)), 1200);
    w.settle();
    let _ = host(
        &mut w.a.up.tcp.host,
        w.now,
        TcpHostCall::Close { name: client },
    );
    w.settle();
    for step in 0..40u64 {
        w.now += 500 + step * 97;
        w.settle();
    }
}

#[test]
fn own_holds_over_ip() {
    exercise(LinkMedium::Ip, 1500);
}

#[test]
fn own_holds_over_ip_below_the_ipv6_minimum() {
    exercise(LinkMedium::Ip, 1000);
}

#[test]
fn own_holds_over_ethernet() {
    exercise(LinkMedium::Ethernet, 1500);
}

fn udp_before_pull_after_mtu_notice() -> Node {
    let mut world = World::new(LinkMedium::Ethernet, 1500);
    for now in [0, 1000, 2000, 3000, 4000, 5000] {
        world.now = now;
        world.settle();
    }
    let mut node = world.a;
    assert!(node.stack.ip.host.holds6(v6(1)));
    node.clock(5001);
    udp_send(&mut node, 5001, Address::v6(v6(2)), 1320);
    node.deliver(&[router_advertisement(1280, true)]);
    assert_eq!(node.stack.link.mtu_for(&Address::v6(v6(2))), 1280);
    assert_eq!(node.stack.ip.host.mtu6(), 1500);
    node
}

fn joined_udp_size_refusal(node: Node) -> Option<fictionet_interface_datagrams::SendRefusal> {
    use fictionet_core::layer::{Chain, Layer, Pair, Turn};

    let now = node.stack.last_now;
    let pair = Pair::new(
        node.up.tcp.host,
        fictionet_layer_tcp::PROTOCOL,
        node.up.udp.udp,
        fictionet_layer_udp::PROTOCOL,
    );
    let mut joined = Chain::new(Chain::new(node.stack.link, node.stack.ip), pair);
    joined.upper.turn = Turn::Second;
    assert!(joined.prepare(now).is_none());
    joined.upper.second.send_error
}

#[test]
fn ethernet_udp_size_refusal_matches_after_router_mtu_notice() {
    let mut fast = udp_before_pull_after_mtu_notice();
    assert!(fast.stack.prepare_lower().is_none());
    assert!(matches!(
        fast.stack.prepare_udp_eth(&mut fast.up.udp.udp),
        UdpEthStep::Retry
    ));
    assert_eq!(
        fast.up.udp.udp.send_error,
        joined_udp_size_refusal(udp_before_pull_after_mtu_notice()),
    );
}

#[test]
fn joined_ethernet_udp_refusal_reports_transport_capacity() {
    use fictionet_interface_datagrams::SendRefusal;

    assert_eq!(
        joined_udp_size_refusal(udp_before_pull_after_mtu_notice()),
        Some(SendRefusal::TooLarge(1240)),
    );
}

/// The stack stores the whole milliseconds of the timeout it is given and
/// keeps the one it has when that is zero, the one timeout IP refuses that a
/// duration can give.
#[test]
fn reassembly_timeouts_ip_refuses_are_refused() {
    let mut w = World::new(LinkMedium::Ip, 1500);
    let rows = [
        (Duration::ZERO, None),
        (Duration::from_micros(1), None),
        (Duration::from_micros(999), None),
        (Duration::from_micros(1000), Some(1)),
        (Duration::from_micros(1500), Some(1)),
        (Duration::from_secs(60), Some(60_000)),
        (Duration::from_micros(u64::MAX), Some(u64::MAX / 1000)),
        (Duration::MAX, Some(u64::MAX / 1000)),
    ];
    for (timeout, stored) in rows {
        assert!(w.a.stack.set_reassembly_timeout(Duration::from_secs(7)));
        let answer = w.a.stack.set_reassembly_timeout(timeout);
        assert_eq!(answer, stored.is_some(), "{timeout:?}");
        assert_eq!(
            w.a.stack.reassembly_timeout(),
            Duration::from_millis(stored.unwrap_or(7000)),
            "{timeout:?}"
        );
    }
}
