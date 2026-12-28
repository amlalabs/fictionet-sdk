//! The rest of the native run beside `NetAccept.NewNetworkIsAsAsked`, through public
//! calls alone: `build_in` on arenas of every length and full of old octets, `acquiring`, each
//! secret in its own use, the receive limit, and a device that must not be touched.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr};
use fictionet_net::error::{
    BindError, BootstrapError, BootstrapRefusal, BuildError, ListenError, UdpRecvError,
};
use fictionet_net::memory::{
    Arena, SocketArenas, TcpEntry, TcpRun, UdpEntry, UdpMeta, tcp_row, udp_row,
};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::{Endpoint, LocalPort};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress};
use fictionet_net::{Builder, Limits, Net, OwnedNet, Secrets};

use fictionet_layer_tcp::Config as TcpLimits;
use fictionet_layer_udp::Config as UdpLimits;

use super::memory::limits_of;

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

const ARENAS: [Arena; 9] = [
    Arena::TcpRows,
    Arena::TcpEntries,
    Arena::TcpBytes,
    Arena::TcpRuns,
    Arena::TcpOwed,
    Arena::UdpRows,
    Arena::UdpEntries,
    Arena::UdpMeta,
    Arena::UdpBytes,
];

/// `build_in` with every arena as long as it must be, but for `off` more or fewer places in one.
fn lent(
    t: &TcpLimits,
    u: &UdpLimits,
    mtu: usize,
    arena: Option<(usize, isize)>,
) -> Option<BuildError> {
    // The lengths by the documentation of `Limits::layout`, not by calling it.
    let runs = t.early_runs + t.runs + 2 * (t.send_bytes / 17 + 2);
    let mut lens = [
        t.connections,
        t.connections,
        t.connections * (t.receive_bytes + t.send_bytes),
        t.connections * runs,
        t.resets,
        u.sockets,
        u.sockets,
        2 * u.sockets * u.entries,
        2 * u.sockets * u.payload_bytes,
    ];
    if let Some((which, off)) = arena {
        lens[which] = lens[which].checked_add_signed(off).unwrap();
    }
    let mut tcp_bytes = vec![0xa5; lens[2]];
    let mut udp_bytes = vec![0x5a; lens[8]];
    let mut device = Wire::new(mtu);
    let answer =
        {
            let mut tcp_rows: Vec<_> = (0..lens[0]).map(|_| tcp_row()).collect();
            let mut udp_rows: Vec<_> = (0..lens[5]).map(|_| udp_row()).collect();
            let arenas = SocketArenas {
                tcp_rows: &mut tcp_rows,
                tcp_entries: &mut vec![TcpEntry::EMPTY; lens[1]],
                tcp_bytes: &mut tcp_bytes,
                tcp_runs: &mut vec![TcpRun::EMPTY; lens[3]],
                tcp_owed: &mut vec![fictionet_net::memory::NO_RESET; lens[4]],
                udp_rows: &mut udp_rows,
                udp_entries: &mut vec![UdpEntry::EMPTY; lens[6]],
                udp_meta: &mut vec![UdpMeta::EMPTY; lens[7]],
                udp_bytes: &mut udp_bytes,
            };
            let made = Net::builder(HardwareAddress::Ip, secrets(1, 2, 5), limits_of(t, u))
                .build_in(arenas, &mut device, Instant::ZERO);
            match made {
                Err(e) => Some(e),
                Ok(mut net) => {
                    fill(&mut net, t, u);
                    None
                }
            }
        };
    assert_eq!(device.calls, 0, "the device was touched");
    if answer.is_some() {
        assert!(tcp_bytes.iter().all(|&b| b == 0xa5));
        assert!(udp_bytes.iter().all(|&b| b == 0x5a));
    }
    answer
}

/// Takes every socket of `t` and `u`, and finds each empty and of its size.
fn fill<TM, UM>(net: &mut Net<TM, UM>, t: &TcpLimits, u: &UdpLimits)
where
    TM: fictionet_stack::sockets::TcpMemory,
    UM: fictionet_stack::sockets::UdpMemory,
{
    let peer = Address::from(core::net::Ipv4Addr::from(PEER));
    let host = Address::from(core::net::Ipv4Addr::from(HOST));
    net.set_ip_addrs(&[Cidr::new(host, 24).unwrap()]).unwrap();
    for _ in 0..t.connections {
        let stream = net
            .connect(Endpoint::new(peer, 80), LocalPort::Any)
            .unwrap();
        let status = net.tcp(&stream).status().unwrap();
        assert_eq!(status.recv_capacity, t.receive_bytes);
        assert_eq!(status.send_capacity, t.send_bytes);
        assert_eq!((status.recv_queue, status.send_queue), (0, 0));
    }
    assert_eq!(net.listen(99).err(), Some(ListenError::Full));
    for _ in 0..u.sockets {
        let socket = net.bind_udp(LocalPort::Any).unwrap();
        let status = net.udp(&socket).status().unwrap();
        assert_eq!(status.packet_recv_capacity, u.entries);
        assert_eq!(status.packet_send_capacity, u.entries);
        assert_eq!(status.payload_recv_capacity, u.payload_bytes);
        assert_eq!(status.payload_send_capacity, u.payload_bytes);
        assert_eq!((status.recv_queue, status.send_queue), (0, 0));
    }
    assert_eq!(net.bind_udp(LocalPort::Any).err(), Some(BindError::Full));
}

#[test]
fn accept_new_network_on_lent_arenas() {
    for (connections, sockets) in [(0, 0), (1, 0), (0, 1), (3, 2)] {
        let t = TcpLimits {
            connections,
            receive_bytes: 1024,
            send_bytes: 513,
            runs: fictionet_layer_tcp::runs_for(513),
            early_runs: fictionet_layer_tcp::EARLY_RUNS,
            resets: fictionet_layer_tcp::RESETS,
        };
        let u = UdpLimits {
            sockets,
            entries: 5,
            payload_bytes: 1536,
        };
        assert_eq!(lent(&t, &u, 1500, None), None);
        for (which, arena) in ARENAS.into_iter().enumerate() {
            assert_eq!(lent(&t, &u, 1500, Some((which, 3))), None);
            let empty = match which {
                0..=3 => connections == 0,
                4 => false,
                _ => sockets == 0,
            };
            if !empty {
                let short = Some((which, -1));
                assert_eq!(lent(&t, &u, 1500, short), Some(BuildError::TooSmall(arena)));
                // The device is looked at before the arenas.
                assert_eq!(lent(&t, &u, 67, short), Some(BuildError::Device));
            }
        }
        let refused = UdpLimits { entries: 0, ..u };
        assert!(matches!(
            lent(&t, &refused, 1500, None),
            Some(BuildError::Layout(_))
        ));
        assert_eq!(lent(&t, &refused, 67, None), Some(BuildError::Device));
    }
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

/// A network to make with `secrets`: three TCP sockets and two UDP sockets.
const fn three(secrets: Secrets) -> Builder {
    let limits = Limits::new()
        .tcp_sockets(3)
        .tcp_receive_bytes(2048)
        .tcp_send_bytes(2048)
        .udp_sockets(2)
        .udp_datagrams(4)
        .udp_queue_bytes(2048);
    Net::builder(HardwareAddress::Ip, secrets, limits)
}

/// The port and the sequence number of a new network's first SYN, and its first UDP port.
fn drawn(secrets: Secrets) -> (u16, u32, u16) {
    let (mut net, mut device) = owned(three(secrets), 0);
    let peer = Address::from(core::net::Ipv4Addr::from(PEER));
    let _stream = net
        .connect(Endpoint::new(peer, 80), LocalPort::Any)
        .unwrap();
    let socket = net.bind_udp(LocalPort::Any).unwrap();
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
    let mut listener = net.listen(80).unwrap();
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
        let socket = net.bind_udp(53).unwrap();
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
    let limits = Limits::new()
        .tcp_sockets(1)
        .tcp_receive_bytes(1024)
        .tcp_send_bytes(1024)
        .udp_sockets(2)
        .udp_datagrams(4)
        .udp_queue_bytes(1500);
    let mut device = Wire::new(1500);
    let mut net = Net::builder(HardwareAddress::Ip, secrets(1, 2, 5), limits)
        .build(&mut device, Instant::ZERO)
        .unwrap();
    let socket = net.bind_udp(68).unwrap();
    let refused = net.start_bootstrap(socket).err().unwrap();
    assert_eq!(
        refused.error(),
        BootstrapError::Refused(BootstrapRefusal::NotHere)
    );

    // `acquiring` keeps the limits set before it.
    let mut net = Net::builder(HardwareAddress::Ip, secrets(1, 2, 5), limits)
        .acquiring()
        .build(&mut device, Instant::ZERO)
        .unwrap();
    let socket = net.bind_udp(68).unwrap();
    let socket = net.start_bootstrap(socket).ok().unwrap();
    net.send_broadcast(&socket, 67, b"who am I").unwrap();
    let _second = net.bind_udp(69).unwrap();
    let _listener = net.listen(80).unwrap();
    assert_eq!(device.calls, 0);
    net.poll(Instant::ZERO, &mut device);
    assert_eq!(device.tx[0][12..20], [0, 0, 0, 0, 255, 255, 255, 255]);
}

#[test]
fn accept_new_network_keeps_the_hardware_address() {
    let own = EthernetAddress([2, 0, 0, 0, 0, 1]);
    let mut device = fictionet_net::phy::Loopback::new(Medium::Ethernet);
    let net = Net::builder(
        HardwareAddress::Ethernet(own),
        secrets(1, 2, 5),
        Limits::new(),
    )
    .build(&mut device, Instant::ZERO)
    .unwrap();
    assert_eq!(net.hardware_addr(), HardwareAddress::Ethernet(own));
}
