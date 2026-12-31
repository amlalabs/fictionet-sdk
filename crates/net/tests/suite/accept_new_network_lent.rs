//! The rest of the native run beside `NetAccept.NewNetworkIsAsAsked`, through public
//! calls alone: `build_in` on memory that begins anywhere and is full of old octets, `acquiring`, each
//! secret in its own use, the receive limit, and a device that must not be touched.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::mem::MaybeUninit;

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::error::{
    BindError, BootstrapError, BootstrapRefusal, BuildError, ListenError, UdpRecvError,
};
use fictionet_net::memory::LayoutError;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Builder, Limits, Net, OwnedNet, Secrets};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(1024).send_bytes(512);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(5).bytes(1536);

const HOST: [u8; 4] = [10, 0, 0, 1];
const PEER: [u8; 4] = [10, 0, 0, 9];

/// Counts every call but `capabilities`.
struct Wire {
    mtu: usize,
    calls: usize,
    rx: Vec<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    frame: Vec<u8>,
}

impl Wire {
    const fn new(mtu: usize) -> Self {
        Self {
            mtu,
            calls: 0,
            rx: Vec::new(),
            tx: Vec::new(),
            frame: Vec::new(),
        }
    }
}

impl Device for Wire {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.calls += 1;
        if self.rx.is_empty() {
            return None;
        }
        self.frame = self.rx.remove(0);
        Some(&self.frame)
    }
    fn release(&mut self) {
        self.calls += 1;
    }
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.calls += 1;
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.calls += 1;
        self.tx.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: self.mtu,
            ..DeviceCapabilities::default()
        }
    }
}

/// Secrets of the octets given: the sequence numbers', the TCP ports', the UDP ports'.
const fn secrets(isn: u8, ports: u8, udp: u8) -> Secrets {
    Secrets {
        tcp_sequence_numbers: [isn; 32],
        tcp_ports: [ports; 32],
        udp_ports: [udp; 32],
        ipv4_identifications: [6; 32],
        neighbor_times: [3; 32],
        duplicate_address_nonces: [4; 32],
    }
}

/// `build_in` with `off` more or fewer octets than `memory_bytes` says, which begin at octet `at` of
/// a block and hold old octets.
fn lent(
    tcp: usize,
    udp: (usize, UdpBuffers),
    mtu: usize,
    at: usize,
    off: isize,
) -> Result<(), BuildError> {
    let (streams, sockets) = ([(tcp, TCP)], [udp]);
    let limits = Limits::new().tcp(&streams).udp(&sockets);
    let len = limits.try_memory_bytes().unwrap_or(0);
    let len = len.checked_add_signed(off).unwrap();
    let mut memory = vec![MaybeUninit::new(0xa5); at + len];
    let mut device = Wire::new(mtu);
    let made = Net::builder_in(HardwareAddress::Ip, secrets(1, 2, 5), limits).build_in(
        &mut memory[at..],
        &mut device,
        Instant::ZERO,
    );
    let answer = made.map(|mut net| fill(&mut net, tcp, udp.0));
    assert_eq!(device.calls, 0, "the device was touched");
    answer
}

/// Takes `tcp` TCP and `udp` UDP sockets, all there are, and finds each empty and of its size.
fn fill<TM, UM, LM, IM>(net: &mut Net<TM, UM, LM, IM>, tcp: usize, udp: usize)
where
    TM: fictionet_stack::sockets::TcpMemory,
    UM: fictionet_stack::sockets::UdpMemory,
    LM: fictionet_net::memory::LinkMemory,
    IM: fictionet_net::memory::IpMemory,
{
    let peer = Address::from(core::net::Ipv4Addr::from(PEER));
    let host = Address::from(core::net::Ipv4Addr::from(HOST));
    net.set_ip_addrs(&[Cidr::new(host, 24).unwrap()]).unwrap();
    for _ in 0..tcp {
        let stream = net
            .connect(
                Endpoint::new(peer, 80),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap();
        let status = net.tcp(&stream).status().unwrap();
        assert_eq!(status.recv_capacity, 1024);
        assert_eq!(status.send_capacity, 512);
        assert_eq!((status.recv_queue, status.send_queue), (0, 0));
    }
    assert_eq!(
        net.listen(99, 1, TCP, TcpOptions::new()).err(),
        Some(ListenError::Full)
    );
    for _ in 0..udp {
        let socket = net
            .bind_udp(LocalPort::Any, UDP, UdpOptions::new())
            .unwrap();
        let status = net.udp(&socket).status().unwrap();
        assert_eq!(status.packet_recv_capacity, 5);
        assert_eq!(status.packet_send_capacity, 5);
        assert_eq!(status.payload_recv_capacity, 1536);
        assert_eq!(status.payload_send_capacity, 1536);
        assert_eq!((status.recv_queue, status.send_queue), (0, 0));
    }
    assert_eq!(
        net.bind_udp(LocalPort::Any, UDP, UdpOptions::new()).err(),
        Some(BindError::Full)
    );
}

#[test]
fn accept_new_network_on_lent_memory() {
    for (connections, sockets) in [(0, 0), (1, 0), (0, 1), (3, 2)] {
        let (tcp, udp) = ([(connections, TCP)], [(sockets, UDP)]);
        let needed = Limits::new().tcp(&tcp).udp(&udp).memory_bytes();
        let u = (sockets, UDP);
        for at in 0..=16 {
            assert_eq!(lent(connections, u, 1500, at, 0), Ok(()));
            assert_eq!(lent(connections, u, 1500, at, 100), Ok(()));
            let short = Err(BuildError::TooSmall { needed });
            assert_eq!(lent(connections, u, 1500, at, -1), short);
        }
        // As in `build`, the device is looked at first, then the limits, then the memory.
        assert_eq!(lent(connections, u, 67, 0, -1), Err(BuildError::Device));
        let refused = (sockets, UDP.datagrams(0));
        assert_eq!(
            lent(connections, refused, 67, 0, 0),
            Err(BuildError::Device)
        );
        assert_eq!(
            lent(connections, refused, 1500, 0, 0),
            Err(BuildError::Layout(LayoutError::InvalidConfig))
        );
    }
}

#[test]
fn accept_the_memory_a_network_needs() {
    let empty = TCP.receive_bytes(0).send_bytes(0).early_runs(0);
    let octets = |of: TcpBuffers| Limits::new().tcp(&[(3, of)]).memory_bytes();
    // A send buffer brings the records of what is on its way.
    let runs =
        |send| fictionet_layer_tcp::runs_for(send) + fictionet_layer_tcp::flight_runs_for(send);
    let records = (runs(3000) - runs(0)) * size_of::<fictionet_layer_tcp::Run>();
    let sent = octets(empty.send_bytes(3000)) - octets(empty);
    assert_eq!(sent, 3 * (3000 + records));
    let received = octets(empty.receive_bytes(1001)) - octets(empty.receive_bytes(1000));
    assert_eq!(received, 3);
    // Each group needs what its own size does.
    let two = |a, b| Limits::new().tcp(&[(3, a), (3, b)]).memory_bytes();
    assert_eq!(2 * two(empty, TCP), two(empty, empty) + two(TCP, TCP));

    let limits = Limits::new();
    let bad = limits.tcp_resets(0);
    assert_eq!(bad.try_memory_bytes(), Err(LayoutError::InvalidConfig));
    // The rows alone are more than any memory; the sums of their parts are not.
    let many = Limits::new().tcp(&[(usize::MAX / 8, TCP)]);
    assert_eq!(many.try_memory_bytes(), Err(LayoutError::Overflow));
}

/// A network with room for two connections and two UDP sockets, and its device.
fn owned(builder: Builder, now: i64) -> (OwnedNet, Wire) {
    let mut device = Wire::new(1500);
    let mut net = builder
        .build(&mut device, Instant::from_millis(now))
        .unwrap();
    assert_eq!(device.calls, 0, "the device was touched");
    let host = Address::from(core::net::Ipv4Addr::from(HOST));
    net.set_ip_addrs(&[Cidr::new(host, 24).unwrap()]).unwrap();
    (net, device)
}

/// A network to make with `secrets`, with places for three TCP and two UDP sockets.
const fn three(secrets: Secrets) -> Builder {
    Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .udp_capacity(2)
}

/// The port and the sequence number of a new network's first SYN, and its first UDP port.
fn drawn(secrets: Secrets) -> (u16, u32, u16) {
    let (mut net, mut device) = owned(three(secrets), 0);
    let peer = Address::from(core::net::Ipv4Addr::from(PEER));
    let _stream = net
        .connect(
            Endpoint::new(peer, 80),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let socket = net
        .bind_udp(LocalPort::Any, UDP, UdpOptions::new())
        .unwrap();
    net.poll(Instant::ZERO, &mut device);
    let syn = &device.tx[0];
    (
        u16::from_be_bytes([syn[20], syn[21]]),
        u32::from_be_bytes(syn[24..28].try_into().unwrap()),
        net.udp(&socket).status().unwrap().endpoint.port,
    )
}

#[test]
fn accept_new_network_uses_each_secret_for_its_own() {
    let (port, isn, udp) = drawn(secrets(1, 2, 5));
    assert_eq!(
        (port, isn, udp),
        drawn(secrets(1, 2, 5)),
        "the same secrets draw the same"
    );
    let other = drawn(secrets(9, 2, 5));
    assert_eq!((port, udp), (other.0, other.2));
    assert_ne!(isn, other.1, "RFC 6528: the number is of its key");
    let other = drawn(secrets(1, 9, 5));
    assert_eq!(udp, other.2);
    assert_ne!(port, other.0, "RFC 6056: the port is of its source");
    let other = drawn(secrets(1, 2, 9));
    assert_eq!((port, isn), (other.0, other.1));
    assert_ne!(udp, other.2);
}

fn sum(parts: &[&[u8]]) -> [u8; 2] {
    let mut total = 0u32;
    for part in parts {
        for pair in part.chunks(2) {
            total += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
        }
    }
    while total > 0xffff {
        total = (total & 0xffff) + (total >> 16);
    }
    (!(total as u16)).to_be_bytes()
}

/// A packet from the peer; the checksum of the segment goes at `at`.
fn packet(protocol: u8, mut segment: Vec<u8>, at: usize) -> Vec<u8> {
    let len = (segment.len() as u16).to_be_bytes();
    let check = sum(&[&PEER, &HOST, &[0, protocol], &len, &segment]);
    segment[at..at + 2].copy_from_slice(&check);
    let mut p = vec![0x45, 0];
    p.extend((20 + segment.len() as u16).to_be_bytes());
    p.extend([0, 0, 0x40, 0, 64, protocol, 0, 0]);
    p.extend(PEER);
    p.extend(HOST);
    let check = sum(&[&p]);
    p[10..12].copy_from_slice(&check);
    p.extend(segment);
    p
}

fn tcp(port: u16, seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let mut s = port.to_be_bytes().to_vec();
    s.extend(80u16.to_be_bytes());
    s.extend(seq.to_be_bytes());
    s.extend(ack.to_be_bytes());
    s.extend([0x50, flags, 0x20, 0, 0, 0, 0, 0]);
    packet(6, s, 16)
}

/// The flags and the window of the answer to a SYN while no socket listens and one accepted
/// connection is open.
fn late_syn(builder: Builder) -> (u8, u16) {
    let (mut net, mut device) = owned(builder, 0);
    let mut listener = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    device.rx.push(tcp(4000, 100, 0, 2));
    net.poll(Instant::ZERO, &mut device);
    let theirs = u32::from_be_bytes(device.tx[0][24..28].try_into().unwrap());
    device.rx.push(tcp(4000, 101, theirs.wrapping_add(1), 16));
    net.poll(Instant::ZERO, &mut device);
    let _stream = net.accept(&mut listener).unwrap().unwrap();
    net.close(listener).unwrap();
    device.tx.clear();
    device.rx.push(tcp(4001, 500, 0, 2));
    net.poll(Instant::from_millis(1), &mut device);
    let answer = &device.tx[0];
    (
        answer[33] & 0x3f,
        u16::from_be_bytes([answer[34], answer[35]]),
    )
}

#[test]
fn accept_new_network_keeps_the_cookie_key() {
    assert_eq!(late_syn(three(secrets(1, 2, 5))).0, 4 | 16, "a reset");
    let keyed = three(secrets(1, 2, 5)).syn_cookies([7; 32]);
    assert_eq!(late_syn(keyed), (2 | 16, 0), "a cookie");
}

#[test]
fn accept_new_network_keeps_the_receive_limit() {
    let datagram = |octets: usize| {
        let mut s = 4000u16.to_be_bytes().to_vec();
        s.extend(53u16.to_be_bytes());
        s.extend((octets as u16 - 20).to_be_bytes());
        s.extend([0, 0]);
        s.resize(octets - 20, 1);
        packet(17, s, 6)
    };
    for (limit, takes) in [(None, 1500), (Some(1000), 1000), (Some(1400), 1400)] {
        let mut builder = three(secrets(1, 2, 5));
        if let Some(limit) = limit {
            builder = builder.receive_limit(limit);
        }
        let (mut net, mut device) = owned(builder, 0);
        let socket = net.bind_udp(53, UDP, UdpOptions::new()).unwrap();
        for octets in [takes, takes + 1] {
            device.rx.push(datagram(octets));
            net.poll(Instant::ZERO, &mut device);
            let got = net.udp_mut(&socket).recv_from(&mut [0; 2000]);
            // With no limit given, 1501 octets are only more than the device said it carries.
            if octets == takes || limit.is_none() {
                assert_eq!(got.unwrap().0, octets - 28, "limit {limit:?}");
            } else {
                assert_eq!(got.err(), Some(UdpRecvError::WouldBlock), "limit {limit:?}");
            }
        }
    }
}

#[test]
fn accept_new_network_acquires_only_when_asked() {
    let mut device = Wire::new(1500);
    let mut net = Net::builder(HardwareAddress::Ip, secrets(1, 2, 5))
        .build(&mut device, Instant::ZERO)
        .unwrap();
    let socket = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let refused = net.start_bootstrap(socket).err().unwrap();
    assert_eq!(
        refused.error(),
        BootstrapError::Refused(BootstrapRefusal::NotAcquiring)
    );

    // `acquiring` keeps the capacities set before it.
    let mut net = three(secrets(1, 2, 5))
        .acquiring()
        .build(&mut device, Instant::ZERO)
        .unwrap();
    let socket = net.bind_udp(68, UDP, UdpOptions::new()).unwrap();
    let socket = net.start_bootstrap(socket).ok().unwrap();
    net.send_broadcast(&socket, 67, b"who am I").unwrap();
    let _second = net.bind_udp(69, UDP, UdpOptions::new()).unwrap();
    let _listener = net.listen(80, 1, TCP, TcpOptions::new()).unwrap();
    assert_eq!(device.calls, 0);
    net.poll(Instant::ZERO, &mut device);
    assert_eq!(device.tx[0][12..20], [0, 0, 0, 0, 255, 255, 255, 255]);
}

#[test]
fn accept_new_network_keeps_the_hardware_address() {
    let own = EthernetAddress([2, 0, 0, 0, 0, 1]);
    let mut device = fictionet_net::phy::Loopback::new(Medium::Ethernet);
    let net = Net::builder(HardwareAddress::Ethernet(own), secrets(1, 2, 5))
        .build(&mut device, Instant::ZERO)
        .unwrap();
    assert_eq!(net.hardware_addr(), HardwareAddress::Ethernet(own));
}
