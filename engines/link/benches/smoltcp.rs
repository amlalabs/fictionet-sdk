//! Fictionet's Ethernet link against smoltcp 0.14.0's, per frame, in one
//! binary.
//!
//! Each Fictionet row runs the whole Ethernet path of one frame: the device
//! hands the link a frame from the packet pool (`fictionet_engine_link::decode`
//! reads its header in place), the link steps, and what it gives back is
//! taken: a frame for the wire is written out with
//! `fictionet_engine_link::encode` into the device's transmit buffer, an
//! item for IP is dropped. The packets come from the network's packet pool
//! (`fictionet_packets::Pool`), so a warm row allocates nothing
//! (`Bench::steady_state` checks it).
//!
//! smoltcp has no Ethernet layer of its own to call: its `Interface` takes a
//! frame through IP to a socket. So each data row runs smoltcp twice on the
//! same work, once with `Medium::Ethernet` and once with `Medium::Ip`; the
//! difference between the two is what smoltcp's Ethernet, ARP and Neighbor
//! Discovery path costs, and that is the number Fictionet's row compares
//! with. The two rows whose work is the link's alone are compared directly:
//! an ARP request answered (`arp_reply`) and a Neighbor Solicitation
//! answered (`ns_reply`).
//!
//! - `arp_reply`: an ARP request for the station in, the reply out.
//! - `ns_reply`: a Neighbor Solicitation for the station's link-local
//!   address in, the advertisement out.
//! - `ipv4_receive`, `ipv6_receive`: one UDP datagram of `size` octets to
//!   the station, up to IP (for smoltcp, into a bound socket, read).
//! - `ipv4_send`, `ipv6_send`: one UDP datagram of `size` octets to a
//!   resolved neighbor, out on the wire (for smoltcp, written to a socket
//!   and polled).
//! - `ipv4_send_among`: as `ipv4_send`, to one of `n` resolved neighbors in
//!   turn: the cost does not grow with the neighbors (smoltcp's cache keeps
//!   eight).
//!
//! The instruction table after divan's is the number to compare.

use std::collections::VecDeque;
use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::{Bench, Pooled};
use fictionet_core::net::Address;
use fictionet_core::pool::{Id, Slot};
use fictionet_core::{Down, SM, Source, Time, Up};
use fictionet_engine_link::{Config, FromIp, Link, Row, Timer, ToIp, decode, encode};
use fictionet_interface_frames::Frame;
use smoltcp::iface::{Config as InterfaceConfig, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{ChecksumCapabilities, Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::udp;
use smoltcp::time::Instant;
use smoltcp::wire::{
    ArpOperation, ArpPacket, ArpRepr, EthernetAddress, EthernetFrame, EthernetProtocol,
    EthernetRepr, HardwareAddress, Icmpv6Packet, Icmpv6Repr, IpAddress, IpCidr, IpProtocol,
    Ipv4Address, Ipv4Packet, Ipv4Repr, Ipv6Address, Ipv6Packet, Ipv6Repr, NdiscNeighborFlags,
    NdiscRepr, RawHardwareAddress, UdpPacket, UdpRepr,
};

fn main() {
    std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(fictionet_bench_support::main)
        .expect("a thread")
        .join()
        .expect("the benchmarks ran");
}

/// For a profiler: with `LINK_BENCH_PROFILE` set to a number of calls and
/// `LINK_BENCH_ROW` to a row's label, that row makes that many calls and
/// nothing else, its inputs made in batches of 256 before each batch's
/// calls; every other row does nothing. Gives whether the row is done.
fn profile<I, O>(row: &str, mut input: impl FnMut() -> I, mut call: impl FnMut(I) -> O) -> bool {
    let Ok(calls) = std::env::var("LINK_BENCH_PROFILE") else {
        return false;
    };
    if std::env::var("LINK_BENCH_ROW").is_ok_and(|only| only != row) {
        return true;
    }
    let calls: usize = calls.parse().expect("a number of calls");
    let mut left = calls;
    while left > 0 {
        let take = left.min(256);
        let batch: Vec<I> = (0..take).map(|_| input()).collect();
        for one in batch {
            black_box(call(one));
        }
        left -= take;
    }
    true
}

const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
const LOCAL4: [u8; 4] = [192, 0, 2, 1];
const PEER4: [u8; 4] = [192, 0, 2, 2];
const LOCAL_PORT: u16 = 6000;
const PEER_PORT: u16 = 5000;

/// The station's link-local address, from its MAC (RFC 4862 5.3).
const fn local6() -> [u8; 16] {
    fictionet_engine_link::link_local_address(fictionet_engine_link::interface_identifier(MAC))
        .to_be_bytes()
}

const fn peer6() -> [u8; 16] {
    0xfe80_0000_0000_0000_0000_0000_0000_0002_u128.to_be_bytes()
}

// ---- frames, made with smoltcp's own wire code

fn ethernet(dst: [u8; 6], ethertype: EthernetProtocol, payload: &[u8]) -> Vec<u8> {
    let repr = EthernetRepr {
        src_addr: EthernetAddress(PEER_MAC),
        dst_addr: EthernetAddress(dst),
        ethertype,
    };
    let mut out = vec![0; (14 + payload.len()).max(60)];
    repr.emit(&mut EthernetFrame::new_unchecked(&mut out[..]));
    out[14..14 + payload.len()].copy_from_slice(payload);
    out
}

fn arp_request() -> Vec<u8> {
    let repr = ArpRepr::EthernetIpv4 {
        operation: ArpOperation::Request,
        source_hardware_addr: EthernetAddress(PEER_MAC),
        source_protocol_addr: Ipv4Address::from_octets(PEER4),
        target_hardware_addr: EthernetAddress([0; 6]),
        target_protocol_addr: Ipv4Address::from_octets(LOCAL4),
    };
    let mut arp = vec![0; repr.buffer_len()];
    repr.emit(&mut ArpPacket::new_unchecked(&mut arp[..]));
    ethernet([0xff; 6], EthernetProtocol::Arp, &arp)
}

fn udp4(src: [u8; 4], dst: [u8; 4], ports: (u16, u16), size: usize) -> Vec<u8> {
    let caps = ChecksumCapabilities::default();
    let ip = Ipv4Repr {
        src_addr: Ipv4Address::from_octets(src),
        dst_addr: Ipv4Address::from_octets(dst),
        next_header: IpProtocol::Udp,
        payload_len: 8 + size,
        hop_limit: 64,
    };
    let udp = UdpRepr {
        src_port: ports.0,
        dst_port: ports.1,
    };
    let mut out = vec![0; 20 + 8 + size];
    ip.emit(&mut Ipv4Packet::new_unchecked(&mut out[..]), &caps);
    udp.emit(
        &mut UdpPacket::new_unchecked(&mut out[20..]),
        &IpAddress::Ipv4(ip.src_addr),
        &IpAddress::Ipv4(ip.dst_addr),
        size,
        |payload| payload.fill(7),
        &caps,
    );
    out
}

fn udp6(src: [u8; 16], dst: [u8; 16], ports: (u16, u16), size: usize) -> Vec<u8> {
    let caps = ChecksumCapabilities::default();
    let ip = Ipv6Repr {
        src_addr: Ipv6Address::from_octets(src),
        dst_addr: Ipv6Address::from_octets(dst),
        next_header: IpProtocol::Udp,
        payload_len: 8 + size,
        hop_limit: 64,
    };
    let udp = UdpRepr {
        src_port: ports.0,
        dst_port: ports.1,
    };
    let mut out = vec![0; 40 + 8 + size];
    ip.emit(&mut Ipv6Packet::new_unchecked(&mut out[..]));
    udp.emit(
        &mut UdpPacket::new_unchecked(&mut out[40..]),
        &IpAddress::Ipv6(ip.src_addr),
        &IpAddress::Ipv6(ip.dst_addr),
        size,
        |payload| payload.fill(7),
        &caps,
    );
    out
}

/// An `ICMPv6` Neighbor Discovery message from the peer, in a frame to `dst`.
fn ndisc(dst_mac: [u8; 6], dst: [u8; 16], repr: NdiscRepr<'_>) -> Vec<u8> {
    let caps = ChecksumCapabilities::default();
    let icmp = Icmpv6Repr::Ndisc(repr);
    let ip = Ipv6Repr {
        src_addr: Ipv6Address::from_octets(peer6()),
        dst_addr: Ipv6Address::from_octets(dst),
        next_header: IpProtocol::Icmpv6,
        payload_len: icmp.buffer_len(),
        hop_limit: 255,
    };
    let mut packet = vec![0; 40 + icmp.buffer_len()];
    ip.emit(&mut Ipv6Packet::new_unchecked(&mut packet[..]));
    icmp.emit(
        &ip.src_addr,
        &ip.dst_addr,
        &mut Icmpv6Packet::new_unchecked(&mut packet[40..]),
        &caps,
    );
    ethernet(dst_mac, EthernetProtocol::Ipv6, &packet)
}

fn solicitation() -> Vec<u8> {
    let target = u128::from_be_bytes(local6());
    let group = fictionet_engine_link::solicited_node(target);
    ndisc(
        fictionet_engine_link::multicast_mac(group),
        group.to_be_bytes(),
        NdiscRepr::NeighborSolicit {
            target_addr: Ipv6Address::from_octets(local6()),
            lladdr: Some(RawHardwareAddress::from_bytes(&PEER_MAC)),
        },
    )
}

fn advertisement(solicited: bool) -> Vec<u8> {
    let mut flags = NdiscNeighborFlags::OVERRIDE;
    if solicited {
        flags |= NdiscNeighborFlags::SOLICITED;
    }
    ndisc(
        MAC,
        local6(),
        NdiscRepr::NeighborAdvert {
            flags,
            target_addr: Ipv6Address::from_octets(peer6()),
            lladdr: Some(RawHardwareAddress::from_bytes(&PEER_MAC)),
        },
    )
}

// ---- Fictionet

type Packets =
    &'static fictionet_packets::Pool<'static, &'static [fictionet_packets::Slot<'static>]>;
type Pkt = fictionet_packets::Handle<'static, 'static>;
type Host = Link<Pkt, Packets, Vec<Slot<Row<Pkt>>>, Vec<Option<Id>>, Vec<Option<Timer>>>;

/// The network's packet pool: enough slots for a batch of inputs.
fn packet_pool() -> Packets {
    let slots = 1024;
    let memory: &'static mut [u8] = Box::leak(vec![0u8; slots * 1600].into_boxed_slice());
    let cells: &'static [fictionet_packets::Slot<'static>] = Box::leak(
        (0..slots)
            .map(|_| fictionet_packets::Slot::empty())
            .collect::<Vec<_>>()
            .into_boxed_slice(),
    );
    Box::leak(Box::new(fictionet_packets::Pool::new(cells, memory, 1600)))
}

struct Ours {
    link: Box<Host>,
    packets: Packets,
    wire: Box<[u8; 2048]>,
}

impl Ours {
    /// A station on its rows, link-local address assigned (no DAD), its
    /// start-up done.
    fn new(rows: usize) -> Self {
        let packets = packet_pool();
        let config = Config {
            mac: MAC,
            interface_id: fictionet_engine_link::interface_identifier(MAC),
            dad_transmits: 0,
            router_solicitations_max: 1,
            ..Config::default()
        };
        let mut link = Box::new(
            Link::new(
                config,
                (0..rows).map(|_| Row::slot()).collect(),
                vec![None; rows.next_power_of_two()],
                vec![None; 2 * rows],
                packets,
            )
            .expect("valid"),
        );
        assert!(link.add_ipv4(u32::from_be_bytes(LOCAL4)));
        let mut ours = Self {
            link,
            packets,
            wire: Box::new([0; 2048]),
        };
        ours.idle(2000);
        ours.drain();
        ours
    }

    fn packet(&self, octets: &[u8]) -> Pkt {
        let mut packet = self.packets.take(octets.len()).expect("a free packet");
        packet.as_mut().copy_from_slice(octets);
        packet
    }

    fn idle(&mut self, now: u64) {
        let mut none = fictionet_core::FromIter(std::iter::empty::<Up<Frame<Pkt>>>());
        let _ = SM::step(&mut *self.link, Time(now), &mut none);
    }

    /// The device hands the link one received frame.
    fn receive(&mut self, frame: Pkt) {
        let frame = decode(frame).expect("an Ethernet frame");
        let mut input = fictionet_core::FromIter(std::iter::once(Up(frame)));
        let _ = SM::<Up<Frame<Pkt>>>::step(&mut *self.link, Time(2000), &mut input);
    }

    /// IP hands the link one datagram for `hop`.
    fn send(&mut self, hop: Address, datagram: Pkt) {
        let request = FromIp::Send(fictionet_interface_packets::Frame {
            next_hop: hop,
            bytes: datagram,
            tos: 0,
        });
        let mut input = fictionet_core::FromIter(std::iter::once(Down(request)));
        let _ = SM::<Down<FromIp<Pkt>>>::step(&mut *self.link, Time(2000), &mut input);
    }

    /// The device writes out what the link sends; IP takes what it gives.
    /// Gives the frames written and the items taken.
    fn drain(&mut self) -> (usize, usize) {
        let mut frames = 0;
        while let Some(Down(frame)) = Source::<Down<Frame<Pkt>>>::next(&mut *self.link) {
            black_box(encode(&frame, &mut self.wire[..]).expect("a frame for the wire"));
            frames += 1;
        }
        let mut items = 0;
        while let Some(Up(item)) = Source::<Up<ToIp<Pkt>>>::next(&mut *self.link) {
            black_box(&item);
            items += 1;
        }
        (frames, items)
    }

    /// The peer, resolved for IPv4 and reachable for IPv6.
    fn with_peer(mut self) -> Self {
        let ask = self.packet(&arp_request());
        self.receive(ask);
        let _ = self.drain();
        let local = u128::from_be_bytes(local6());
        let first = self.packet(&udp6(local6(), peer6(), (LOCAL_PORT, PEER_PORT), 8));
        self.send(Address::V6(u128::from_be_bytes(peer6())), first);
        let _ = self.drain();
        let answer = self.packet(&advertisement(true));
        self.receive(answer);
        assert_eq!(self.drain(), (1, 0), "the waiting datagram went out");
        let _ = local;
        self
    }
}

// ---- smoltcp

struct Port {
    medium: Medium,
    inbox: VecDeque<Pooled>,
    wire: VecDeque<Pooled>,
}

struct Receive(Pooled);

impl RxToken for Receive {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

struct Transmit<'a>(&'a mut VecDeque<Pooled>);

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
        caps.medium = self.medium;
        caps.max_transmission_unit = if self.medium == Medium::Ethernet {
            1514
        } else {
            1500
        };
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

struct Smol {
    iface: Interface,
    port: Port,
    sockets: SocketSet<'static>,
    socket: SocketHandle,
    app: Box<[u8; 2048]>,
}

impl Smol {
    fn new(medium: Medium) -> Self {
        let mut port = Port {
            medium,
            inbox: VecDeque::with_capacity(512),
            wire: VecDeque::with_capacity(512),
        };
        let hardware = if medium == Medium::Ethernet {
            HardwareAddress::Ethernet(EthernetAddress(MAC))
        } else {
            HardwareAddress::Ip
        };
        let mut iface = Interface::new(
            InterfaceConfig::new(hardware),
            &mut port,
            Instant::from_millis(0),
        );
        iface.update_ip_addrs(|addresses| {
            let [a, b, c, d] = LOCAL4;
            addresses
                .push(IpCidr::new(IpAddress::v4(a, b, c, d), 24))
                .expect("room");
            let local = Ipv6Address::from_octets(local6());
            addresses
                .push(IpCidr::new(IpAddress::Ipv6(local), 64))
                .expect("room");
        });
        let buffer =
            || udp::PacketBuffer::new(vec![udp::PacketMetadata::EMPTY; 64], vec![0; 65536]);
        let mut socket = udp::Socket::new(buffer(), buffer());
        socket.bind(LOCAL_PORT).expect("bound");
        let mut sockets = SocketSet::new(Vec::new());
        let socket = sockets.add(socket);
        let mut smol = Self {
            iface,
            port,
            sockets,
            socket,
            app: Box::new([0; 2048]),
        };
        if medium == Medium::Ethernet {
            smol.port.inbox.push_back(Pooled::copy_of(&arp_request()));
            smol.port
                .inbox
                .push_back(Pooled::copy_of(&advertisement(false)));
            smol.poll();
            smol.port.wire.clear();
        }
        smol
    }

    fn poll(&mut self) {
        let _ = self.iface.poll(
            Instant::from_millis(2000),
            &mut self.port,
            &mut self.sockets,
        );
    }

    /// One received frame (or packet) in, through to the socket, read.
    fn receive(&mut self, frame: Pooled) -> usize {
        self.port.inbox.push_back(frame);
        self.poll();
        let socket = self.sockets.get_mut::<udp::Socket<'_>>(self.socket);
        let mut read = 0;
        while let Ok((n, _)) = socket.recv_slice(&mut self.app[..]) {
            read += n;
        }
        let sent = self.port.wire.len();
        self.port.wire.clear();
        read + sent
    }

    /// One datagram written to the socket for `to`, polled out.
    fn send(&mut self, to: IpAddress, size: usize) -> usize {
        let socket = self.sockets.get_mut::<udp::Socket<'_>>(self.socket);
        socket
            .send_slice(&self.app[..size], (to, PEER_PORT))
            .expect("room to send");
        self.poll();
        let sent = self.port.wire.len();
        self.port.wire.clear();
        sent
    }
}

const fn peer4() -> IpAddress {
    let [a, b, c, d] = PEER4;
    IpAddress::v4(a, b, c, d)
}

const fn peer6_address() -> IpAddress {
    IpAddress::Ipv6(Ipv6Address::from_octets(peer6()))
}

// ---- rows

#[divan::bench]
fn arp_reply_fictionet(bencher: Bencher<'_, '_>) {
    let mut ours = Ours::new(256);
    let frame = arp_request();
    let packets = ours.packets;
    let input = || {
        let mut p = packets.take(frame.len()).expect("a packet");
        p.as_mut().copy_from_slice(&frame);
        p
    };
    let mut call = |packet| {
        ours.receive(packet);
        assert_eq!(ours.drain(), (1, 0));
    };
    if profile("arp_reply", input, &mut call) {
        return;
    }
    Bench::new(bencher)
        .steady_state()
        .items(1)
        .run_with(input, call);
}

#[divan::bench]
fn arp_reply_smoltcp(bencher: Bencher<'_, '_>) {
    let mut smol = Smol::new(Medium::Ethernet);
    let frame = arp_request();
    Bench::new(bencher).steady_state().items(1).run_with(
        || Pooled::copy_of(&frame),
        |packet| assert_eq!(smol.receive(packet), 1),
    );
}

#[divan::bench]
fn ns_reply_fictionet(bencher: Bencher<'_, '_>) {
    let mut ours = Ours::new(256).with_peer();
    let frame = solicitation();
    let packets = ours.packets;
    let input = || {
        let mut p = packets.take(frame.len()).expect("a packet");
        p.as_mut().copy_from_slice(&frame);
        p
    };
    let mut call = |packet| {
        ours.receive(packet);
        assert_eq!(ours.drain(), (1, 0));
    };
    if profile("ns_reply", input, &mut call) {
        return;
    }
    Bench::new(bencher)
        .steady_state()
        .items(1)
        .run_with(input, call);
}

#[divan::bench]
fn ns_reply_smoltcp(bencher: Bencher<'_, '_>) {
    let mut smol = Smol::new(Medium::Ethernet);
    let frame = solicitation();
    // smoltcp's own Neighbor Discovery path allocates about once in 64
    // calls, so its row is not held to the steady-state check.
    Bench::new(bencher).items(1).run_with(
        || Pooled::copy_of(&frame),
        |packet| assert_eq!(smol.receive(packet), 1),
    );
}

const SIZES: [usize; 2] = [64, 1400];

fn receive_ours(bencher: Bencher<'_, '_>, label: &str, frame: &[u8]) {
    let mut ours = Ours::new(256).with_peer();
    let packets = ours.packets;
    let input = || {
        let mut p = packets.take(frame.len()).expect("a packet");
        p.as_mut().copy_from_slice(frame);
        p
    };
    let mut call = |packet| {
        ours.receive(packet);
        assert_eq!(ours.drain(), (0, 1));
    };
    if profile(label, input, &mut call) {
        return;
    }
    Bench::new(bencher)
        .case(label)
        .steady_state()
        .items(1)
        .run_with(input, call);
}

fn receive_smol(bencher: Bencher<'_, '_>, label: &str, medium: Medium, frame: &[u8], size: usize) {
    let mut smol = Smol::new(medium);
    Bench::new(bencher)
        .case(label)
        .steady_state()
        .items(1)
        .run_with(
            || Pooled::copy_of(frame),
            |packet| assert_eq!(smol.receive(packet), size),
        );
}

fn ipv4_frame(size: usize) -> Vec<u8> {
    ethernet(
        MAC,
        EthernetProtocol::Ipv4,
        &udp4(PEER4, LOCAL4, (PEER_PORT, LOCAL_PORT), size),
    )
}

fn ipv6_frame(size: usize) -> Vec<u8> {
    ethernet(
        MAC,
        EthernetProtocol::Ipv6,
        &udp6(peer6(), local6(), (PEER_PORT, LOCAL_PORT), size),
    )
}

#[divan::bench(args = SIZES)]
fn ipv4_receive_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    receive_ours(bencher, &format!("ipv4 {size}"), &ipv4_frame(size));
}

#[divan::bench(args = SIZES)]
fn ipv4_receive_smoltcp_ethernet(bencher: Bencher<'_, '_>, size: usize) {
    receive_smol(
        bencher,
        &format!("ipv4 ethernet {size}"),
        Medium::Ethernet,
        &ipv4_frame(size),
        size,
    );
}

#[divan::bench(args = SIZES)]
fn ipv4_receive_smoltcp_ip(bencher: Bencher<'_, '_>, size: usize) {
    let packet = udp4(PEER4, LOCAL4, (PEER_PORT, LOCAL_PORT), size);
    receive_smol(
        bencher,
        &format!("ipv4 ip {size}"),
        Medium::Ip,
        &packet,
        size,
    );
}

#[divan::bench(args = SIZES)]
fn ipv6_receive_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    receive_ours(bencher, &format!("ipv6 {size}"), &ipv6_frame(size));
}

#[divan::bench(args = SIZES)]
fn ipv6_receive_smoltcp_ethernet(bencher: Bencher<'_, '_>, size: usize) {
    receive_smol(
        bencher,
        &format!("ipv6 ethernet {size}"),
        Medium::Ethernet,
        &ipv6_frame(size),
        size,
    );
}

#[divan::bench(args = SIZES)]
fn ipv6_receive_smoltcp_ip(bencher: Bencher<'_, '_>, size: usize) {
    let packet = udp6(peer6(), local6(), (PEER_PORT, LOCAL_PORT), size);
    receive_smol(
        bencher,
        &format!("ipv6 ip {size}"),
        Medium::Ip,
        &packet,
        size,
    );
}

fn send_ours(bencher: Bencher<'_, '_>, label: &str, hop: Address, datagram: &[u8]) {
    let mut ours = Ours::new(256).with_peer();
    let packets = ours.packets;
    let input = || {
        let mut p = packets.take(datagram.len()).expect("a packet");
        p.as_mut().copy_from_slice(datagram);
        p
    };
    let mut call = |packet| {
        ours.send(hop, packet);
        assert_eq!(ours.drain(), (1, 0));
    };
    if profile(label, input, &mut call) {
        return;
    }
    Bench::new(bencher)
        .case(label)
        .steady_state()
        .items(1)
        .run_with(input, call);
}

fn send_smol(bencher: Bencher<'_, '_>, label: &str, medium: Medium, to: IpAddress, size: usize) {
    let mut smol = Smol::new(medium);
    Bench::new(bencher)
        .case(label)
        .steady_state()
        .items(1)
        .run(|| assert_eq!(smol.send(to, size), 1));
}

#[divan::bench(args = SIZES)]
fn ipv4_send_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    let datagram = udp4(LOCAL4, PEER4, (LOCAL_PORT, PEER_PORT), size);
    send_ours(
        bencher,
        &format!("ipv4 {size}"),
        Address::V4(u32::from_be_bytes(PEER4)),
        &datagram,
    );
}

#[divan::bench(args = SIZES)]
fn ipv4_send_smoltcp_ethernet(bencher: Bencher<'_, '_>, size: usize) {
    send_smol(
        bencher,
        &format!("ipv4 ethernet {size}"),
        Medium::Ethernet,
        peer4(),
        size,
    );
}

#[divan::bench(args = SIZES)]
fn ipv4_send_smoltcp_ip(bencher: Bencher<'_, '_>, size: usize) {
    send_smol(
        bencher,
        &format!("ipv4 ip {size}"),
        Medium::Ip,
        peer4(),
        size,
    );
}

#[divan::bench(args = SIZES)]
fn ipv6_send_fictionet(bencher: Bencher<'_, '_>, size: usize) {
    let datagram = udp6(local6(), peer6(), (LOCAL_PORT, PEER_PORT), size);
    send_ours(
        bencher,
        &format!("ipv6 {size}"),
        Address::V6(u128::from_be_bytes(peer6())),
        &datagram,
    );
}

#[divan::bench(args = SIZES)]
fn ipv6_send_smoltcp_ethernet(bencher: Bencher<'_, '_>, size: usize) {
    send_smol(
        bencher,
        &format!("ipv6 ethernet {size}"),
        Medium::Ethernet,
        peer6_address(),
        size,
    );
}

#[divan::bench(args = SIZES)]
fn ipv6_send_smoltcp_ip(bencher: Bencher<'_, '_>, size: usize) {
    send_smol(
        bencher,
        &format!("ipv6 ip {size}"),
        Medium::Ip,
        peer6_address(),
        size,
    );
}

/// IPv4 address of neighbor `i` and its MAC.
const fn neighbor(i: usize) -> ([u8; 4], [u8; 6]) {
    let n = i as u16 + 10;
    let [hi, lo] = n.to_be_bytes();
    ([192, 0, hi, lo], [2, 0, 0, hi, lo, 9])
}

#[divan::bench(args = [1, 8, 1024])]
fn ipv4_send_among_fictionet(bencher: Bencher<'_, '_>, n: usize) {
    let mut ours = Ours::new(4096);
    for i in 0..n {
        let (address, mac) = neighbor(i);
        let repr = ArpRepr::EthernetIpv4 {
            operation: ArpOperation::Request,
            source_hardware_addr: EthernetAddress(mac),
            source_protocol_addr: Ipv4Address::from_octets(address),
            target_hardware_addr: EthernetAddress([0; 6]),
            target_protocol_addr: Ipv4Address::from_octets(LOCAL4),
        };
        let mut arp = vec![0; repr.buffer_len()];
        repr.emit(&mut ArpPacket::new_unchecked(&mut arp[..]));
        let frame = ours.packet(&ethernet([0xff; 6], EthernetProtocol::Arp, &arp));
        ours.receive(frame);
        let _ = ours.drain();
    }
    let datagrams: Vec<(Address, Vec<u8>)> = (0..n)
        .map(|i| {
            let (address, _) = neighbor(i);
            let hop = Address::V4(u32::from_be_bytes(address));
            (hop, udp4(LOCAL4, address, (LOCAL_PORT, PEER_PORT), 64))
        })
        .collect();
    let packets = ours.packets;
    let mut at = 0;
    Bench::new(bencher)
        .case(n)
        .steady_state()
        .items(1)
        .run_with(
            || {
                let (hop, octets) = &datagrams[at % n];
                at += 1;
                let mut p = packets.take(octets.len()).expect("a packet");
                p.as_mut().copy_from_slice(octets);
                (*hop, p)
            },
            |(hop, packet)| {
                ours.send(hop, packet);
                assert_eq!(ours.drain(), (1, 0));
            },
        );
}
