//! `Transports`, the stack's translated upper: two stacks, each with a TCP
//! host and a UDP layer above it, exchange the traffic of
//! `fictionet-net`'s `tests/suite/pair.rs` over an in-memory wire through
//! the fused entrances `fictionet-net` calls.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

#[path = "../benches/direct/flow.rs"]
#[allow(dead_code)]
mod flow;

use fictionet_core::Address;
use fictionet_interface_datagrams_with_ports::{BindOutcome, BindRequest, SendRequest, ToUdp};
use fictionet_interface_streams::tcp::{TcpName, TcpState};
use fictionet_layer_ip::{Cidr4, NO_CIDR4, NO_CIDR6};
use fictionet_layer_link::Medium as LinkMedium;
use fictionet_layer_tcp::{
    Arenas as TcpArenas, Config as TcpConfig, Conn, EARLY_RUNS, Memory as TcpMemory, NO_RESET,
    Owed as TcpOwed, RESETS, Run, Tcp, runs_for,
};
use fictionet_layer_udp::{
    Addresses, Arenas as UdpArenas, Bootstrap, Config as UdpConfig, HostConfig, MIN_RECEIVE_BUFFER,
    Memory as UdpMemory, Meta, Queue, Socket, SourceCheck, Udp, layout,
};
use fictionet_stack::{
    IFACE_MAX_ADDR_COUNT, IpStep, Routing, Stack, TcpEthStep, TcpIpStep, Transports, UdpEthStep,
    UdpIpStep,
};
use flow::{Flow, open_active, open_passive, state};

struct Streams;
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
const MTU: u32 = 1500;

const fn v4(last: u8) -> u32 {
    u32::from_be_bytes([10, 0, 0, last])
}

/// A stack with its transports, at `10.0.0.<last>/24`.
struct Node {
    stack: Stack,
    up: Transports<Streams, Datagrams>,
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

/// A UDP layer with one socket bound to `port`.
fn udp(last: u8, port: u16) -> Udp<Datagrams> {
    let config = UdpConfig {
        sockets: 1,
        entries: 4,
        payload_bytes: MIN_RECEIVE_BUFFER,
    };
    let need = layout(&config);
    let row = Socket {
        port: 0,
        deferred: false,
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
        source6: 0,
        size4_max: MTU as usize - fictionet_layer_ip::HEADER4,
        size6_max: MTU as usize - fictionet_layer_ip::HEADER6,
        ephemeral_key: [last; 32],
    };
    let mut udp: Udp<Datagrams> = Udp::new(
        &config,
        &host,
        UdpArenas {
            rows: vec![row],
            addresses: Addresses::NONE,
        },
    )
    .unwrap();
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

impl Node {
    fn new(medium: LinkMedium, last: u8, udp_port: u16) -> Self {
        let mut stack = <Stack>::new(
            medium,
            [2, 0, 0, 0, 0, last],
            MTU as usize,
            fictionet_layer_link::Sources {
                nd: fictionet_core::NdSource::new([last; 32]),
                dad: fictionet_core::DadSource::new([last ^ 0x80; 32]),
            },
            0,
        )
        .unwrap();
        let mut addrs4 = [NO_CIDR4; IFACE_MAX_ADDR_COUNT];
        addrs4[0] = Cidr4 {
            address: v4(last),
            prefix: 24,
        };
        assert!(stack.configure(
            &addrs4,
            1,
            &[NO_CIDR6; IFACE_MAX_ADDR_COUNT],
            0,
            &Routing::NONE,
        ));
        Self {
            stack,
            up: Transports::new(tcp(last), udp(last, udp_port), MTU),
        }
    }

    /// Every frame the node sends at `now`, as `fictionet-net`'s poll
    /// drives the fused egress entrances.
    fn poll(&mut self, now: u64) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        self.stack.advance_clock(now);
        self.stack.advance_link_now();
        let ethernet = !self.stack.is_ip_medium();
        for _ in 0..64 {
            let mut busy = false;
            while let Some(plan) = self.stack.prepare_link() {
                let mut frame = vec![0; plan.frame_len];
                self.stack.emit_link(&plan, &mut frame);
                out.push(frame);
                busy = true;
            }
            match self.stack.prepare_ip() {
                Some(IpStep::Emit(plan)) => {
                    let mut frame = vec![0; plan.frame_len];
                    self.stack.emit_ip(&plan, &mut frame);
                    out.push(frame);
                    busy = true;
                }
                Some(IpStep::DrainLink) => busy = true,
                None => {}
            }
            if ethernet {
                match self.stack.prepare_tcp_eth(&mut self.up.tcp) {
                    TcpEthStep::Emit(plan) => {
                        let mut frame = vec![0; plan.frame_len];
                        self.stack.emit_tcp_eth(&mut self.up.tcp, &plan, &mut frame);
                        out.push(frame);
                        busy = true;
                    }
                    TcpEthStep::Retry | TcpEthStep::DrainLink => busy = true,
                    TcpEthStep::None => {}
                }
                match self.stack.prepare_udp_eth(&mut self.up.udp) {
                    UdpEthStep::Emit(plan) => {
                        let mut frame = vec![0; plan.frame_len];
                        self.stack.emit_udp_eth(&mut self.up.udp, &plan, &mut frame);
                        out.push(frame);
                        busy = true;
                    }
                    UdpEthStep::Retry | UdpEthStep::DrainLink => busy = true,
                    UdpEthStep::None => {}
                }
            } else {
                match self.stack.prepare_tcp_ip(&mut self.up.tcp) {
                    TcpIpStep::Emit(plan) => {
                        let mut frame = vec![0; plan.total];
                        self.stack.emit_tcp_ip(&mut self.up.tcp, &plan, &mut frame);
                        out.push(frame);
                        busy = true;
                    }
                    TcpIpStep::Retry => busy = true,
                    TcpIpStep::None => {}
                }
                match self.stack.prepare_udp_ip(&mut self.up.udp) {
                    UdpIpStep::Emit(plan) => {
                        let mut frame = vec![0; plan.total];
                        self.stack.emit_udp_ip(&mut self.up.udp, &plan, &mut frame);
                        out.push(frame);
                        busy = true;
                    }
                    UdpIpStep::Retry => busy = true,
                    UdpIpStep::None => {}
                }
            }
            if !busy {
                break;
            }
        }
        out
    }

    /// Takes `frames` through the fused ingress entrance for the medium.
    fn deliver(&mut self, frames: &[Vec<u8>]) {
        for frame in frames {
            if self.stack.is_ip_medium() {
                self.stack.deliver_frame_ip(&mut self.up, frame);
            } else {
                self.stack.deliver_frame_eth(&mut self.up, frame);
            }
        }
    }
}

/// Two nodes on one wire: `a` at 10.0.0.1, `b` at 10.0.0.2.
struct World {
    a: Node,
    b: Node,
    now: u64,
}

impl World {
    fn new(medium: LinkMedium) -> Self {
        Self {
            a: Node::new(medium, 1, 5000),
            b: Node::new(medium, 2, 5001),
            now: 0,
        }
    }

    /// Polls both nodes and carries their frames until the wire is quiet.
    fn settle(&mut self) {
        for _ in 0..200 {
            let from_a = self.a.poll(self.now);
            let from_b = self.b.poll(self.now);
            if from_a.is_empty() && from_b.is_empty() {
                return;
            }
            self.b.deliver(&from_a);
            self.a.deliver(&from_b);
        }
        panic!("the wire never went quiet");
    }

    /// A connection from `a`, port 40000, to `b`, port 80.
    fn connect(&mut self) -> (TcpName, TcpName) {
        let server = open_passive(&mut self.b.up.tcp, self.now, 0, 80);
        let client = open_active(
            &mut self.a.up.tcp,
            self.now,
            0,
            (Address::v4(v4(1)), 40000),
            (Address::v4(v4(2)), 80),
        );
        self.settle();
        (client, server)
    }
}

fn exchange(medium: LinkMedium) {
    let mut w = World::new(medium);
    let (client, server) = w.connect();
    assert_eq!(state(&w.a.up.tcp, client), Some(TcpState::Established));
    assert_eq!(state(&w.b.up.tcp, server), Some(TcpState::Established));
    let mut sink = vec![0; 65535];
    for round in 0..50u32 {
        w.now += 1;
        let data: Vec<u8> = (0..1000u32).map(|i| (i + round) as u8).collect();
        assert_eq!(
            Flow::new(&mut w.a.up.tcp, client, w.now).send(&data),
            Ok(1000)
        );
        w.settle();
        let n = Flow::new(&mut w.b.up.tcp, server, w.now).read(&mut sink);
        assert_eq!(&sink[..n], &data[..]);
        w.settle();
    }
    w.now += 1;
    let mut scratch = [0u8; 16];
    assert!(
        w.a.up
            .udp
            .call(
                w.now,
                ToUdp::Send(SendRequest {
                    src_port: 5000,
                    source: None,
                    destination: Address::v4(v4(2)),
                    dst_port: 5001,
                    data: &[9; 64],
                    options: &[],
                    ttl: None,
                    tos: None,
                    dont_fragment: false,
                    checksum_off: false,
                }),
                &mut scratch,
            )
            .is_some()
    );
    w.settle();
    assert_eq!(
        w.b.up.udp.rows[0].rx.len, 1,
        "the datagram reached b's socket"
    );
}

#[test]
fn over_ip() {
    exchange(LinkMedium::Ip);
}

#[test]
fn over_ethernet() {
    exchange(LinkMedium::Ethernet);
}

/// The ones' complement sum of `bytes`, folded (RFC 1071).
fn checksum(bytes: &[u8]) -> u16 {
    let mut sum = 0u32;
    for pair in bytes.chunks(2) {
        let word = u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
        sum += word;
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An IPv4 header from `source` to `destination` carrying `protocol`, for
/// a datagram of `total` octets with Don't Fragment set.
fn ipv4(source: u32, destination: u32, protocol: u8, total: u16) -> [u8; 20] {
    let mut h = [0u8; 20];
    h[0] = 0x45;
    h[2..4].copy_from_slice(&total.to_be_bytes());
    h[6] = 0x40;
    h[8] = 64;
    h[9] = protocol;
    h[12..16].copy_from_slice(&source.to_be_bytes());
    h[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = checksum(&h);
    h[10..12].copy_from_slice(&sum.to_be_bytes());
    h
}

/// A datagram of a protocol neither transport takes (132, SCTP): IP
/// answers it with Protocol Unreachable (RFC 1122 3.2.2.1), from the
/// upper's `Neither`.
#[test]
fn a_protocol_neither_transport_takes_is_unreachable() {
    let mut b = Node::new(LinkMedium::Ip, 2, 5001);
    let mut packet = ipv4(v4(1), v4(2), 132, 28).to_vec();
    packet.extend_from_slice(&[0; 8]);
    b.deliver(&[packet.clone()]);
    let out = b.poll(1);
    assert_eq!(out.len(), 1, "one ICMP message");
    let icmp = &out[0];
    assert_eq!(icmp[9], 1, "ICMP");
    assert_eq!(
        (icmp[20], icmp[21]),
        (3, 2),
        "Destination Unreachable, protocol"
    );
    assert_eq!(&icmp[28..48], &packet[..20], "it quotes the datagram");
}

/// A Fragmentation Needed about a datagram a's UDP socket sent: UDP takes
/// it, the upper keeps the path it reports, and IP learns it (RFC 1191).
#[test]
fn a_fragmentation_needed_about_a_udp_datagram_lowers_the_path() {
    let mut a = Node::new(LinkMedium::Ip, 1, 5000);
    let peer = Address::v4(v4(2));
    assert_eq!(a.stack.path_mtu(&peer), MTU);
    let mut quote = ipv4(v4(1), v4(2), 17, 1400).to_vec();
    quote.extend_from_slice(&5000u16.to_be_bytes());
    quote.extend_from_slice(&5001u16.to_be_bytes());
    quote.extend_from_slice(&1380u16.to_be_bytes());
    quote.extend_from_slice(&[0, 0]);
    let mut icmp = vec![3, 4, 0, 0, 0, 0];
    icmp.extend_from_slice(&1280u16.to_be_bytes());
    icmp.extend_from_slice(&quote);
    let sum = checksum(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut packet = ipv4(v4(2), v4(1), 1, (20 + icmp.len()) as u16).to_vec();
    packet.extend_from_slice(&icmp);
    a.deliver(&[packet]);
    assert_eq!(a.stack.path_mtu(&peer), 1280);
}
