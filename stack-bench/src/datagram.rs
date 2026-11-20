//! UDP datagrams across core's network medium.
//!
//! Each host is `Stack<Ipv4, UdpLayer>`: the UDP engine, wrapped with the
//! layer contract, over a stand-in for the IP engine. The network takes
//! whole IP packets from each host's port and delivers them to the port its
//! routes name. A guest sits behind the gateway port: what the network
//! delivers there goes onto an Ethernet link as a frame, and the guest's
//! frames come off it into the network.

use std::collections::VecDeque;

use fictionet_codec::Emit;
use fictionet_core::net::{self, Network};
use fictionet_core::routes::Prefix;
use fictionet_core::{Convert, Down, Holds, Piece, Room, SM, Source, Stack, Time, Up, Wake};
use fictionet_engine_udp::{
    Address, Answer, Binding, Command, Config, Datagram, Delivery, HostUp, Ip, IpInput, IpOutput,
    Send, Udp,
};
use fictionet_proto_ip::ip::{Ipv4 as Ipv4Header, PutIpv4, ReadIpv4, protocol};
use fictionet_proto_link::ethernet;

use crate::{Counted, Queued};

/// A packet's octets from `start` on: a datagram as IP hands it up keeps
/// the whole packet and skips the IP header, so nothing is copied.
pub struct Packet {
    /// The whole packet.
    pub bytes: Vec<u8>,
    /// Where the octets this packet stands for begin.
    pub start: usize,
}

impl Packet {
    /// All of `bytes`.
    #[must_use]
    pub const fn new(bytes: Vec<u8>) -> Self {
        Self { bytes, start: 0 }
    }
}

impl AsRef<[u8]> for Packet {
    fn as_ref(&self) -> &[u8] {
        &self.bytes[self.start..]
    }
}

/// What IP fixes for UDP: one IPv4 address, and room for any datagram an
/// IPv4 packet holds.
pub struct HostIp(pub u32);

impl Ip for HostIp {
    fn directed_broadcast(&self, _: &Address) -> bool {
        false
    }
    fn is_local(&self, address: &Address) -> bool {
        address.same(&Address::V4(self.0))
    }

    fn source(&self, remote: &Address, _: u8) -> Option<Address> {
        if remote.is_v4() {
            Some(Address::V4(self.0))
        } else {
            None
        }
    }

    fn max_sizes(&self, _: &Address, _: &Address, _: u8) -> (usize, usize) {
        (65_515, 65_515)
    }
}

/// Delivery rows a binding has. The engine counts every datagram as at
/// least 8 octets of the receive buffer, so a buffer that holds one
/// 16384-octet datagram needs this many rows.
const ROWS: usize = 2100;

type Engine = Udp<HostIp, Packet, 2, ROWS>;

/// What UDP gives its applications: the answer to a command, or a
/// datagram for the one bound port.
pub enum ToApplication {
    /// The engine's answer to a command.
    Answer(Answer),
    /// A datagram, or an ICMP error report, for the bound port.
    Delivery(Delivery<Packet>),
}

/// The UDP engine with the layer contract.
///
/// What it gives each way waits in a queue until the stack pulls it. The
/// engine gives one output at a time and hands deliveries out by binding,
/// so the wrapper moves them out after each step. It reads deliveries for
/// the one port its application binds.
pub struct UdpLayer {
    udp: Box<Engine>,
    bound: Option<Binding>,
    up: VecDeque<Up<ToApplication>>,
    down: VecDeque<Down<IpOutput<Packet>>>,
}

/// A UDP engine for the host at `address`, on the heap.
///
/// # Panics
///
/// If the fixed settings here are not valid for the engine.
#[allow(
    clippy::large_stack_frames,
    reason = "the engine's constructor returns it by value, so it passes through this \
              frame once on its way into the box; the engine has no in-place constructor"
)]
fn engine(address: u32) -> Box<Engine> {
    let config = Config {
        receive_buffer: (ROWS - 1) * 8,
        report_capacity: 1,
        ephemeral_low: 49152,
        ephemeral_high: 65535,
        report_unreachable: false,
        require_checksum: true,
    };
    let mut entropy = fictionet_core::Stream::new([address.to_le_bytes()[0]; 32]);
    Box::new(Udp::new(config, HostIp(address), &mut entropy).expect("valid settings"))
}

impl UdpLayer {
    /// The layer for the host at IPv4 `address`, with nothing bound.
    ///
    /// # Panics
    ///
    /// If the fixed settings here are not valid for the engine.
    #[must_use]
    pub fn new(address: u32) -> Self {
        Self {
            udp: engine(address),
            bound: None,
            up: VecDeque::new(),
            down: VecDeque::new(),
        }
    }

    fn collect(&mut self) {
        while let Some(Up(item)) = Source::<Up<HostUp<Packet>>>::next(&mut *self.udp) {
            match item {
                HostUp::Answer(answer) => {
                    if let Answer::Bound {
                        result: Ok(binding),
                        ..
                    } = answer
                    {
                        self.bound = Some(binding);
                    }
                    self.up.push_back(Up(ToApplication::Answer(answer)));
                }
                HostUp::Delivery { delivery, .. } => {
                    self.up.push_back(Up(ToApplication::Delivery(delivery)));
                }
            }
        }
        while let Some(output) = Source::<Down<IpOutput<Packet>>>::next(&mut *self.udp) {
            self.down.push_back(output);
        }
    }
}

impl SM<Down<Command<Packet>>> for UdpLayer {
    fn step<I: Source<Down<Command<Packet>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        // The engine takes one command at a time, once its answer is out.
        while SM::<Down<Command<Packet>>>::step(&mut *self.udp, now, inputs).is_some() {
            did = true;
            self.collect();
        }
        if did { Some(now) } else { None }
    }
}

impl Room<Down<Command<Packet>>> for UdpLayer {
    fn room(&self) -> bool {
        true
    }
}

impl SM<Up<IpInput<Packet>>> for UdpLayer {
    fn step<I: Source<Up<IpInput<Packet>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        // The engine takes one datagram at a time, once its verdict is out.
        while SM::<Up<IpInput<Packet>>>::step(&mut *self.udp, now, inputs).is_some() {
            did = true;
            self.collect();
        }
        if did { Some(now) } else { None }
    }
}

impl Room<Up<IpInput<Packet>>> for UdpLayer {
    fn room(&self) -> bool {
        true
    }
}

impl Source<Up<ToApplication>> for UdpLayer {
    fn next(&mut self) -> Option<Up<ToApplication>> {
        self.up.pop_front()
    }
}

impl Holds<Up<ToApplication>> for UdpLayer {
    fn holds(&self) -> bool {
        !self.up.is_empty()
    }
}

impl Source<Down<IpOutput<Packet>>> for UdpLayer {
    fn next(&mut self) -> Option<Down<IpOutput<Packet>>> {
        self.down.pop_front()
    }
}

impl Holds<Down<IpOutput<Packet>>> for UdpLayer {
    fn holds(&self) -> bool {
        !self.down.is_empty()
    }
}

impl Wake for UdpLayer {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// The stand-in for the IP engine.
///
/// It writes an IPv4 header in front of each datagram UDP sends, and reads
/// the header off each packet the network delivers, with the IP codec. It
/// does no routing, fragmenting, reassembly, options or ICMP.
#[derive(Default)]
pub struct Ipv4 {
    up: VecDeque<Up<IpInput<Packet>>>,
    down: VecDeque<Down<Vec<u8>>>,
    /// Packets whose header did not read.
    pub refused: u64,
}

fn v4(address: &Address) -> [u8; 4] {
    match address {
        Address::V4(a) => a.to_be_bytes(),
        Address::V6(_) => panic!("IPv4 only"),
    }
}

/// An IPv4 packet carrying `header` and `payload`, the UDP datagram.
///
/// # Panics
///
/// If the datagram is longer than an IPv4 packet holds.
#[must_use]
pub fn ipv4_packet(
    source: [u8; 4],
    destination: [u8; 4],
    header: &[u8],
    payload: &[u8],
) -> Vec<u8> {
    let length = header.len() + payload.len();
    let ip = Ipv4Header {
        traffic_class: 0,
        payload_length: u16::try_from(length).expect("a datagram one IPv4 packet holds"),
        identification: 0,
        dont_fragment: true,
        more_fragments: false,
        fragment_offset: 0,
        ttl: 64,
        protocol: protocol::UDP,
        source,
        destination,
        // No options: an empty span of the empty backing below.
        options: fictionet_codec::parse::Span { start: 0, end: 0 },
    };
    let mut put = PutIpv4::new(ip, &[]).expect("a header that fits");
    let mut packet = vec![0; 20 + length];
    let (written, done) = put.emit(&mut packet[..20]);
    assert!(written == 20 && done);
    packet[20..20 + header.len()].copy_from_slice(header);
    packet[20 + header.len()..].copy_from_slice(payload);
    packet
}

impl SM<Down<IpOutput<Packet>>> for Ipv4 {
    fn step<I: Source<Down<IpOutput<Packet>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        while let Some(Down(output)) = inputs.next() {
            did = true;
            if let IpOutput::Send(out) = output {
                let packet = ipv4_packet(
                    v4(&out.source),
                    v4(&out.destination),
                    &out.header,
                    out.payload.as_ref(),
                );
                self.down.push_back(Down(packet));
            }
        }
        if did { Some(now) } else { None }
    }
}

impl Room<Down<IpOutput<Packet>>> for Ipv4 {
    fn room(&self) -> bool {
        true
    }
}

impl SM<Up<net::Delivery<Vec<u8>>>> for Ipv4 {
    fn step<I: Source<Up<net::Delivery<Vec<u8>>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        while let Some(Up(delivery)) = inputs.next() {
            did = true;
            let bytes = delivery.packet;
            let mut parser = ReadIpv4::new();
            let mut piece = Piece::new(bytes.as_slice());
            parser.step(now, &mut piece);
            let start = bytes.len() - piece.len();
            match parser.next() {
                Some(Ok(fed)) => {
                    let header = fed.found();
                    let datagram = Datagram {
                        source: Address::V4(u32::from_be_bytes(header.source)),
                        destination: Address::V4(u32::from_be_bytes(header.destination)),
                        specific_destination: Address::V4(u32::from_be_bytes(header.destination)),
                        bytes: Packet { bytes, start },
                        options: Packet::new(Vec::new()),
                        tos: header.traffic_class,
                        reply_allowed: true,
                        directed_broadcast: false,
                    };
                    self.up.push_back(Up(IpInput::Datagram(datagram)));
                }
                _ => self.refused += 1,
            }
        }
        if did { Some(now) } else { None }
    }
}

impl Room<Up<net::Delivery<Vec<u8>>>> for Ipv4 {
    fn room(&self) -> bool {
        true
    }
}

impl Source<Up<IpInput<Packet>>> for Ipv4 {
    fn next(&mut self) -> Option<Up<IpInput<Packet>>> {
        self.up.pop_front()
    }
}

impl Holds<Up<IpInput<Packet>>> for Ipv4 {
    fn holds(&self) -> bool {
        !self.up.is_empty()
    }
}

impl Source<Down<Vec<u8>>> for Ipv4 {
    fn next(&mut self) -> Option<Down<Vec<u8>>> {
        self.down.pop_front()
    }
}

impl Holds<Down<Vec<u8>>> for Ipv4 {
    fn holds(&self) -> bool {
        !self.down.is_empty()
    }
}

impl Wake for Ipv4 {
    fn wake(&self) -> Option<Time> {
        None
    }
}

/// One host: UDP over IPv4, each layer counted or not.
pub type Host = Stack<
    Counted<Ipv4>,
    Counted<UdpLayer>,
    Convert<IpInput<Packet>, IpInput<Packet>, IpOutput<Packet>, IpOutput<Packet>>,
>;

/// Host A's IPv4 address.
pub const A: u32 = 0x0a00_0001;
/// Host B's IPv4 address.
pub const B: u32 = 0x0a00_0002;
/// The IPv4 address of the guest behind the gateway.
pub const GUEST: u32 = 0x0a00_0003;
const PORT: u16 = 5000;
const GUEST_MAC: [u8; 6] = [2, 0, 0, 0, 0, 3];
const GATEWAY_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
/// The largest IP packet one Ethernet frame carries.
pub const MTU: usize = 1500;

/// Where each kind of work went, in instructions, when counting.
#[derive(Default, Debug, Clone, Copy)]
pub struct Shares {
    /// The two hosts' UDP layers.
    pub udp: f64,
    /// The two hosts' IPv4 stand-ins.
    pub ip: f64,
    /// The network's steps.
    pub network: f64,
    /// The Ethernet link to the guest, both ways.
    pub link: f64,
}

/// Two hosts and a guest on one network.
pub struct World {
    /// Host A, which sends.
    pub a: Host,
    /// Host B, which host A sends to.
    pub b: Host,
    network: Network<Vec<u8>>,
    ports: [usize; 3],
    to_a: VecDeque<Down<Command<Packet>>>,
    a_binding: Binding,
    b_binding: Binding,
    /// Frames that left the gateway for the guest.
    pub frames: VecDeque<Vec<u8>>,
    /// The work of the network and the link, counted when the world is.
    network_work: Counted<()>,
    link_work: Counted<()>,
    /// Datagrams the applications read.
    pub received: u64,
    /// The data octets of those datagrams.
    pub octets: u64,
    /// Whether every datagram read held the data sent.
    pub intact: bool,
    /// Packets the network dropped.
    pub dropped: u64,
    payload: Vec<u8>,
}

fn bind(host: &mut Host, port: u16) -> Binding {
    let mut commands = VecDeque::from([Down(Command::Bind {
        address: None,
        port,
    })]);
    SM::<Down<Command<Packet>>>::step(host, Time(0), &mut Queued(&mut commands));
    match Source::<Up<ToApplication>>::next(host) {
        Some(Up(ToApplication::Answer(Answer::Bound {
            result: Ok(binding),
            ..
        }))) => binding,
        _ => panic!("a bind is answered"),
    }
}

impl World {
    /// Hosts and a guest that exchange `size`-octet datagrams. With
    /// `counting`, each layer, the network and the link count their
    /// instructions.
    ///
    /// # Panics
    ///
    /// If the fixed settings here do not make engines, bindings and
    /// routes.
    #[must_use]
    pub fn new(size: usize, counting: bool) -> Self {
        let wrap_ip = |ip: Ipv4| {
            if counting {
                Counted::counting(ip)
            } else {
                Counted::plain(ip)
            }
        };
        let wrap_udp = |udp: UdpLayer| {
            if counting {
                Counted::counting(udp)
            } else {
                Counted::plain(udp)
            }
        };
        let mut a: Host = Stack::new(wrap_ip(Ipv4::default()), wrap_udp(UdpLayer::new(A)));
        let mut b: Host = Stack::new(wrap_ip(Ipv4::default()), wrap_udp(UdpLayer::new(B)));
        let a_binding = bind(&mut a, PORT);
        let b_binding = bind(&mut b, PORT);
        let mut config = net::Config::new();
        let link = net::Link {
            delay: 0,
            holds: 1024,
        };
        let ports = [
            config.attach(link),
            config.attach(link),
            config.attach(link),
        ];
        for (address, port) in [(A, ports[0]), (B, ports[1]), (GUEST, ports[2])] {
            let prefix = Prefix::new(Address::V4(address), 32).expect("a prefix");
            assert!(config.route(prefix, port));
        }
        assert!(config.mark_gateway(ports[2]));
        let counter = || {
            if counting {
                Counted::counting(())
            } else {
                Counted::plain(())
            }
        };
        Self {
            a,
            b,
            network: Network::new(config),
            ports,
            to_a: VecDeque::new(),
            a_binding,
            b_binding,
            frames: VecDeque::new(),
            network_work: counter(),
            link_work: counter(),
            received: 0,
            octets: 0,
            intact: true,
            dropped: 0,
            payload: (0..=250).cycle().take(size).collect(),
        }
    }

    fn send(&mut self, to: u32) {
        self.to_a.push_back(Down(Command::Send(Send {
            binding: self.a_binding,
            source: None,
            destination: Address::V4(to),
            destination_port: PORT,
            payload: Packet::new(self.payload.clone()),
            options: Packet::new(Vec::new()),
            ttl: None,
            tos: None,
            dont_fragment: true,
            checksum: true,
        })));
    }

    /// Host A's application sends one datagram to host B's, and the world
    /// steps until B's application has read it.
    ///
    /// # Panics
    ///
    /// If UDP refuses the send, or the world stops moving before the
    /// datagram arrives.
    pub fn a_to_b(&mut self) {
        self.send(B);
        let target = self.received + 1;
        while self.received < target {
            assert!(self.settle(), "the datagram is on its way");
        }
    }

    /// Host A's application sends one datagram to the guest, and the world
    /// steps until its frame leaves the gateway.
    ///
    /// # Panics
    ///
    /// If UDP refuses the send, or the world stops moving before the frame
    /// leaves.
    pub fn a_to_guest(&mut self) {
        self.send(GUEST);
        let target = self.frames.len() + 1;
        while self.frames.len() < target {
            assert!(self.settle(), "the datagram is on its way");
        }
    }

    /// The guest sends one frame, carrying a datagram to host A's port, and
    /// the world steps until A's application has read it.
    ///
    /// # Panics
    ///
    /// If the network refuses the packet, or the world stops moving before
    /// the datagram arrives.
    pub fn guest_to_a(&mut self, frame: &[u8]) {
        let packet = self.link_in(frame);
        let mut dropped = 0u64;
        let mut one = std::iter::once(packet);
        let mut source = fictionet_core::FromIter(&mut one);
        let gateway = self.ports[2];
        self.network_work.measure(|| {
            self.network
                .at(gateway)
                .step(Time(0), &mut source, &mut |_| dropped += 1)
        });
        assert_eq!(dropped, 0, "the network took the guest's packet");
        let target = self.received + 1;
        while self.received < target {
            assert!(self.settle(), "the datagram is on its way");
        }
    }

    /// The link to the guest: the frame a packet for the guest leaves the
    /// gateway in, written with the Ethernet codec.
    fn link_out(&mut self, packet: &[u8]) {
        let frame = self.link_work.measure(|| {
            let request = ethernet::Request {
                destination: GUEST_MAC,
                source: GATEWAY_MAC,
                tag: None,
                body: ethernet::Client::Typed(0x0800),
                data: packet,
            };
            let mut emitter = ethernet::encode(&request).expect("a frame");
            let mut frame = vec![0; (14 + packet.len()).max(60)];
            let (written, done) = emitter.emit(&mut frame);
            assert!(done && written == frame.len());
            frame
        });
        self.frames.push_back(frame);
    }

    /// The link from the guest: the IP packet in a frame, read with the
    /// Ethernet codec.
    fn link_in(&self, frame: &[u8]) -> Vec<u8> {
        self.link_work.measure(|| {
            let found = ethernet::decode(frame).expect("a frame");
            assert_eq!(found.destination, GATEWAY_MAC);
            match found.payload {
                ethernet::Payload::Typed(0x0800, span) => {
                    let data = &frame[span.start..span.end];
                    // The frame's padding is not the packet's: IPv4 says
                    // how long the packet is.
                    let length = u16::from_be_bytes([data[2], data[3]]) as usize;
                    data[..length].to_vec()
                }
                _ => panic!("an IPv4 frame"),
            }
        })
    }

    /// One round: the application's commands into A, each host's packets
    /// into the network, the network's deliveries into each host and out
    /// to the guest, and what came up to the applications. Gives whether
    /// anything moved.
    fn settle(&mut self) -> bool {
        let now = Time(0);
        let mut moved =
            SM::<Down<Command<Packet>>>::step(&mut self.a, now, &mut Queued(&mut self.to_a))
                == Some(now);
        for (index, port) in [self.ports[0], self.ports[1]].into_iter().enumerate() {
            let host = if index == 0 { &mut self.a } else { &mut self.b };
            if Holds::<Down<Vec<u8>>>::holds(host) {
                moved = true;
                let mut packets = DownSource(host);
                let mut dropped = 0;
                self.network_work.measure(|| {
                    self.network
                        .at(port)
                        .step(now, &mut packets, &mut |_| dropped += 1)
                });
                self.dropped += dropped;
            }
        }
        for (index, port) in self.ports.into_iter().enumerate() {
            loop {
                let delivery = self
                    .network_work
                    .measure(|| Source::<net::Delivery<Vec<u8>>>::next(self.network.at(port)));
                let Some(delivery) = delivery else {
                    break;
                };
                moved = true;
                match index {
                    0 => Self::up(&mut self.a, delivery),
                    1 => Self::up(&mut self.b, delivery),
                    _ => self.link_out(&delivery.packet),
                }
            }
        }
        for host in 0..2 {
            loop {
                let item = if host == 0 {
                    Source::<Up<ToApplication>>::next(&mut self.a)
                } else {
                    Source::<Up<ToApplication>>::next(&mut self.b)
                };
                let Some(Up(item)) = item else {
                    break;
                };
                moved = true;
                self.application(host, item);
            }
        }
        moved
    }

    fn up(host: &mut Host, delivery: net::Delivery<Vec<u8>>) {
        let mut one = std::iter::once(Up(delivery));
        SM::<Up<net::Delivery<Vec<u8>>>>::step(
            host,
            Time(0),
            &mut fictionet_core::FromIter(&mut one),
        );
    }

    fn application(&mut self, host: usize, item: ToApplication) {
        let datagram = match item {
            ToApplication::Answer(Answer::Sent(sent)) => {
                assert!(sent.is_ok(), "UDP sent the datagram");
                return;
            }
            ToApplication::Delivery(Delivery::Datagram(datagram)) => datagram,
            _ => panic!("only sends are answered, and only datagrams come up"),
        };
        let binding = if host == 0 {
            self.a_binding
        } else {
            self.b_binding
        };
        assert_eq!(datagram.destination_port, binding.port);
        let data = &datagram.bytes.as_ref()[datagram.data.start..datagram.data.end];
        self.intact &= datagram.checksummed && data == self.payload.as_slice();
        self.received += 1;
        self.octets += data.len() as u64;
    }

    /// Instructions each kind of work ran, when the world counts, each
    /// counter start and stop taken off at `toggle` instructions.
    pub fn shares(&self, toggle: f64) -> Option<Shares> {
        Some(Shares {
            udp: self.a.upper().instructions(toggle)? + self.b.upper().instructions(toggle)?,
            ip: self.a.lower().instructions(toggle)? + self.b.lower().instructions(toggle)?,
            network: self.network_work.instructions(toggle)?,
            link: self.link_work.instructions(toggle)?,
        })
    }

    /// Allocations each kind of work made, when the world counts: UDP,
    /// the IPv4 stand-in, the network and the link, in that order.
    pub fn allocation_shares(&self) -> Option<[u64; 4]> {
        Some([
            self.a.upper().allocations()? + self.b.upper().allocations()?,
            self.a.lower().allocations()? + self.b.lower().allocations()?,
            self.network_work.allocations()?,
            self.link_work.allocations()?,
        ])
    }

    /// A frame the guest sends: a datagram from the guest's port to host
    /// A's, written by a UDP engine of the guest's own and the IPv4 header.
    ///
    /// # Panics
    ///
    /// If the guest's engine does not bind its port or send the datagram.
    #[must_use]
    pub fn guest_frame(&self) -> Vec<u8> {
        let mut guest = UdpLayer::new(GUEST);
        let mut commands = VecDeque::from([Down(Command::Bind {
            address: None,
            port: PORT,
        })]);
        SM::<Down<Command<Packet>>>::step(&mut guest, Time(0), &mut Queued(&mut commands));
        let binding = guest.bound.expect("the guest's port");
        let mut commands = VecDeque::from([Down(Command::Send(Send {
            binding,
            source: None,
            destination: Address::V4(A),
            destination_port: PORT,
            payload: Packet::new(self.payload.clone()),
            options: Packet::new(Vec::new()),
            ttl: None,
            tos: None,
            dont_fragment: true,
            checksum: true,
        }))]);
        SM::<Down<Command<Packet>>>::step(&mut guest, Time(0), &mut Queued(&mut commands));
        let Some(Down(IpOutput::Send(out))) = Source::<Down<IpOutput<Packet>>>::next(&mut guest)
        else {
            panic!("the guest's datagram goes to IP");
        };
        let packet = ipv4_packet(
            v4(&out.source),
            v4(&out.destination),
            &out.header,
            out.payload.as_ref(),
        );
        let request = ethernet::Request {
            destination: GATEWAY_MAC,
            source: GUEST_MAC,
            tag: None,
            body: ethernet::Client::Typed(0x0800),
            data: &packet,
        };
        let mut emitter = ethernet::encode(&request).expect("a frame");
        let mut frame = vec![0; (14 + packet.len()).max(60)];
        let (written, done) = emitter.emit(&mut frame);
        assert!(done && written == frame.len());
        frame
    }

    /// Checks a frame that left for the guest: Ethernet to the guest, IPv4
    /// from A to the guest, UDP to the guest's port, and the data sent.
    ///
    /// # Panics
    ///
    /// If any of them is not as sent.
    pub fn check_frame(&self, frame: &[u8]) {
        let found = ethernet::decode(frame).expect("a frame");
        assert_eq!(found.destination, GUEST_MAC);
        let ethernet::Payload::Typed(0x0800, span) = found.payload else {
            panic!("an IPv4 frame");
        };
        let packet = &frame[span.start..span.end];
        let mut parser = ReadIpv4::new();
        let mut piece = Piece::new(packet);
        parser.step(Time(0), &mut piece);
        let header = parser
            .next()
            .expect("a header")
            .expect("a valid header")
            .found();
        assert_eq!(header.destination, GUEST.to_be_bytes());
        assert_eq!(header.source, A.to_be_bytes());
        let udp = &packet[20..20 + header.payload_length as usize];
        assert_eq!(u16::from_be_bytes([udp[2], udp[3]]), PORT);
        assert_eq!(
            &udp[8..],
            self.payload.as_slice(),
            "the guest gets the data sent"
        );
    }
}

/// A host's packets for the network.
struct DownSource<'a>(&'a mut Host);

impl Source<Vec<u8>> for DownSource<'_> {
    fn next(&mut self) -> Option<Vec<u8>> {
        Source::<Down<Vec<u8>>>::next(self.0).map(|Down(packet)| packet)
    }
}
