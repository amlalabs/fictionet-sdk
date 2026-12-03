//! An ICMPv4 Fragmentation Needed or an ICMPv6 Packet Too Big about a
//! datagram a UDP socket sent reaches that socket as an ICMP error (RFC 1122
//! section 4.1.3.3: "UDP MUST pass to the application layer all ICMP error
//! messages that it receives from the IP layer"), each time the path's MTU
//! drops, and the socket keeps sending.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::tcp;
use fictionet_net::socket::udp::{PacketBuffer, PacketMetadata, Socket};
use fictionet_net::time::Instant;
use fictionet_net::wire::{
    EthernetAddress, HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address, Ipv6Address,
};

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

const ETHERNET_HEADER: usize = 14;

struct Wire {
    rx: Shared,
    tx: Shared,
    tx_budget: Option<usize>,
    medium: Medium,
}

struct Rx(Vec<u8>);
struct Tx(Shared);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

impl TxToken for Tx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let r = f(&mut packet);
        self.0.borrow_mut().push_back(packet);
        r
    }
}

impl Device for Wire {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx;
    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx)> {
        let p = self.rx.borrow_mut().pop_front()?;
        Some((Rx(p), Tx(self.tx.clone())))
    }
    fn transmit(&mut self, _: Instant) -> Option<Tx> {
        if let Some(budget) = &mut self.tx_budget {
            if *budget == 0 {
                return None;
            }
            *budget -= 1;
        }
        Some(Tx(self.tx.clone()))
    }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = self.medium;
        caps.max_transmission_unit = match self.medium {
            Medium::Ethernet => 1500 + ETHERNET_HEADER,
            _ => 1500,
        };
        caps
    }
}

const LOCAL4: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
const REMOTE4: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
const ROUTER4: Ipv4Address = Ipv4Address::new(192, 168, 1, 254);
const LOCAL6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const REMOTE6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
const ROUTER6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00fe;
const PORT: u16 = 4000;
const REMOTE_PORT: u16 = 5000;

struct Host {
    iface: Interface,
    wire: Wire,
    set: SocketSet<'static>,
    inbound: Shared,
    outbound: Shared,
    socket: SocketHandle,
}

impl Host {
    fn new(address: IpCidr) -> Self {
        Self::on(address, HardwareAddress::Ip)
    }

    fn on(address: IpCidr, hardware: HardwareAddress) -> Self {
        Self::with_config(address, Config::new(hardware))
    }

    fn with_config(address: IpCidr, config: Config) -> Self {
        let hardware = config.hardware_addr;
        let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut wire = Wire {
            rx: inbound.clone(),
            tx: outbound.clone(),
            tx_budget: None,
            medium: match hardware {
                HardwareAddress::Ethernet(_) => Medium::Ethernet,
                _ => Medium::Ip,
            },
        };
        let mut iface = Interface::new(config, &mut wire, Instant::from_millis(0));
        iface.update_ip_addrs(|a| a.push(address).unwrap());
        let meta = || vec![PacketMetadata::EMPTY; 4];
        let mut socket = Socket::new(
            PacketBuffer::new(meta(), vec![0; 8192]),
            PacketBuffer::new(meta(), vec![0; 8192]),
        );
        socket.bind(PORT).unwrap();
        let mut set = SocketSet::new(vec![]);
        let socket = set.add(socket);
        let mut host = Self {
            iface,
            wire,
            set,
            inbound,
            outbound,
            socket,
        };
        host.poll();
        host
    }

    fn poll(&mut self) {
        let _ = self
            .iface
            .poll(Instant::from_millis(0), &mut self.wire, &mut self.set);
    }

    fn socket(&mut self) -> &mut Socket<'static> {
        self.set.get_mut(self.socket)
    }

    /// Sends `len` octets to `to` and returns the one packet that left.
    fn send(&mut self, to: IpEndpoint, len: usize) -> Vec<u8> {
        self.socket().send_slice(&vec![7; len], to).unwrap();
        self.poll();
        let mut sent: Vec<Vec<u8>> = self.outbound.borrow_mut().drain(..).collect();
        assert_eq!(sent.len(), 1, "one packet leaves");
        sent.pop().unwrap()
    }

    fn arrive(&mut self, packet: Vec<u8>) {
        self.inbound.borrow_mut().push_back(packet);
        self.poll();
    }
}

fn sum(octets: &[u8], mut acc: u32) -> u32 {
    let mut i = 0;
    while i + 1 < octets.len() {
        acc += u32::from(u16::from_be_bytes([octets[i], octets[i + 1]]));
        i += 2;
    }
    if i < octets.len() {
        acc += u32::from(octets[i]) << 8;
    }
    acc
}

fn fold(mut acc: u32) -> u16 {
    while acc > 0xffff {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    !(acc as u16)
}

/// An ICMPv4 Fragmentation Needed (type 3, code 4) from the router quoting
/// `quoted`'s header and first eight data octets, with next-hop MTU `mtu`
/// (RFC 1191 section 4).
fn frag_needed(quoted: &[u8], mtu: u16) -> Vec<u8> {
    let mut icmp = vec![3u8, 4, 0, 0, 0, 0];
    icmp.extend_from_slice(&mtu.to_be_bytes());
    icmp.extend_from_slice(&quoted[..28]);
    let c = fold(sum(&icmp, 0));
    icmp[2..4].copy_from_slice(&c.to_be_bytes());
    let total = 20 + icmp.len();
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&(total as u16).to_be_bytes());
    p[8] = 64;
    p[9] = 1;
    p[12..16].copy_from_slice(&ROUTER4.octets());
    p[16..20].copy_from_slice(&LOCAL4.octets());
    let hc = fold(sum(&p[..20], 0));
    p[10..12].copy_from_slice(&hc.to_be_bytes());
    p.extend_from_slice(&icmp);
    p
}

/// An ICMPv6 Packet Too Big (type 2) from the router quoting as much of
/// `quoted` as fits the minimum MTU, with MTU `mtu` (RFC 4443 section 3.2).
fn too_big(quoted: &[u8], mtu: u32) -> Vec<u8> {
    let mut icmp = vec![2u8, 0, 0, 0];
    icmp.extend_from_slice(&mtu.to_be_bytes());
    icmp.extend_from_slice(&quoted[..quoted.len().min(1280 - 48)]);
    let mut pseudo = Vec::new();
    pseudo.extend_from_slice(&ROUTER6.to_be_bytes());
    pseudo.extend_from_slice(&LOCAL6.to_be_bytes());
    pseudo.extend_from_slice(&(icmp.len() as u32).to_be_bytes());
    pseudo.extend_from_slice(&[0, 0, 0, 58]);
    let c = fold(sum(&icmp, sum(&pseudo, 0)));
    icmp[2..4].copy_from_slice(&c.to_be_bytes());
    let mut p = vec![0x60, 0, 0, 0];
    p.extend_from_slice(&(icmp.len() as u16).to_be_bytes());
    p.push(58);
    p.push(64);
    p.extend_from_slice(&ROUTER6.to_be_bytes());
    p.extend_from_slice(&LOCAL6.to_be_bytes());
    p.extend_from_slice(&icmp);
    p
}

#[test]
fn fragmentation_needed_reaches_the_udp_socket_as_the_mtu_drops() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24));
    let to = IpEndpoint::new(REMOTE4.into(), REMOTE_PORT);
    for (len, mtu) in [(1400, 1300u16), (1200, 1000), (900, 576)] {
        let sent = host.send(to, len);
        assert_eq!(&sent[16..20], &REMOTE4.octets());
        host.arrive(frag_needed(&sent, mtu));
        let error = host
            .socket()
            .take_icmp_error()
            .expect("the Fragmentation Needed reaches the socket");
        assert_eq!((error.kind, error.code), (3, 4));
        assert_eq!(error.rest[2..4], mtu.to_be_bytes());
        assert!(host.socket().take_icmp_error().is_none());
    }
    host.send(to, 500);
}

#[test]
fn packet_too_big_reaches_the_udp_socket_as_the_mtu_drops() {
    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let mut host = Host::new(IpCidr::new(local, 64));
    let to = IpEndpoint::new(
        IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6)),
        REMOTE_PORT,
    );
    for (len, mtu) in [(1400, 1400u32), (1300, 1350), (1200, 1280)] {
        let sent = host.send(to, len);
        assert_eq!(&sent[24..40], &REMOTE6.to_be_bytes());
        host.arrive(too_big(&sent, mtu));
        let error = host
            .socket()
            .take_icmp_error()
            .expect("the Packet Too Big reaches the socket");
        assert_eq!((error.kind, error.code), (2, 0));
        assert_eq!(error.rest, mtu.to_be_bytes());
        assert!(host.socket().take_icmp_error().is_none());
    }
    host.send(to, 500);
}

#[test]
fn udp_max_sizes_follows_the_ipv4_destination_path() {
    let local = IpAddress::Ipv4(LOCAL4);
    let remote = IpAddress::Ipv4(REMOTE4);
    let other = IpAddress::v4(192, 168, 1, 3);
    let mut host = Host::new(IpCidr::new(local, 24));
    let before = host.iface.udp_max_sizes(local, remote, 0);
    assert_eq!(before.1, 1480);

    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(frag_needed(&sent, 1300));

    assert_eq!(host.iface.udp_max_sizes(local, remote, 0), (before.0, 1280));
    assert_eq!(host.iface.udp_max_sizes(local, other, 0), before);
}

#[test]
fn udp_max_sizes_follows_the_ipv6_destination_path() {
    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let remote = IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6));
    let other = IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6 + 1));
    let mut host = Host::new(IpCidr::new(local, 64));
    let before = host.iface.udp_max_sizes(local, remote, 0);
    assert_eq!(before.1, 1460);

    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(too_big(&sent, 1400));

    assert_eq!(host.iface.udp_max_sizes(local, remote, 0), (before.0, 1360));
    assert_eq!(host.iface.udp_max_sizes(local, other, 0), before);
}

fn tcp_socket() -> tcp::Socket<'static> {
    let mut socket = tcp::Socket::new(
        tcp::SocketBuffer::new(vec![0; 4096]),
        tcp::SocketBuffer::new(vec![0; 4096]),
    );
    socket.set_ack_delay(None);
    socket
}

fn exchange_tcp(host: &mut Host, peer: &mut Host) -> Vec<Vec<u8>> {
    let mut sent = Vec::new();
    for _ in 0..100 {
        host.poll();
        let packets: Vec<_> = host.outbound.borrow_mut().drain(..).collect();
        if packets.is_empty() {
            return sent;
        }
        peer.inbound.borrow_mut().extend(packets.iter().cloned());
        sent.extend(packets);
        peer.poll();
        host.inbound
            .borrow_mut()
            .extend(peer.outbound.borrow_mut().drain(..));
    }
    panic!("the link never went quiet");
}

#[test]
fn ipv6_tcp_fits_the_path_after_udp_packet_too_big() {
    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let mut host = Host::new(IpCidr::new(local, 64));
    let mut peers = [REMOTE6, REMOTE6 + 1].map(|address| {
        let address = IpAddress::Ipv6(Ipv6Address::from_bits(address));
        let mut peer = Host::new(IpCidr::new(address, 64));
        let mut server = tcp_socket();
        server.listen(REMOTE_PORT).unwrap();
        let server = peer.set.add(server);
        let mut client = tcp_socket();
        client
            .connect(host.iface.context(), (address, REMOTE_PORT), 6000)
            .unwrap();
        let client = host.set.add(client);
        exchange_tcp(&mut host, &mut peer);
        assert_eq!(
            peer.set.get::<tcp::Socket<'_>>(server).state(),
            tcp::State::Established
        );
        (address, peer, client, server)
    });

    let remote = peers[0].0;
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1460);
    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(too_big(&sent, 1280));
    assert_eq!(
        host.socket().take_icmp_error().unwrap().rest,
        1280u32.to_be_bytes()
    );
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1240);
    assert_eq!(host.iface.udp_max_sizes(local, peers[1].0, 0).1, 1460);

    let payload = [7; 2048];
    // The path the Packet Too Big named is 1280; the other path keeps the
    // first hop's MTU (RFC 8201 section 3).
    for ((_, peer, client, server), largest) in peers.iter_mut().zip([1280, 1500]) {
        let client = host.set.get_mut::<tcp::Socket<'_>>(*client);
        assert_eq!(client.send_slice(&payload).unwrap(), payload.len());
        let packets = exchange_tcp(&mut host, peer);
        assert_eq!(packets.iter().map(Vec::len).max(), Some(largest));
        let server = peer.set.get_mut::<tcp::Socket<'_>>(*server);
        let mut received = [0; 2048];
        assert_eq!(server.recv_slice(&mut received).unwrap(), payload.len());
        assert_eq!(received, payload);
    }
}

/// RFC 1191 section 6.4 and RFC 9293 section 3.7.1: TCP sends no segment
/// larger than the path MTU IP holds for the destination, whatever
/// learned it. A Fragmentation Needed about a UDP datagram lowers the
/// path to the peer; a TCP connection made before it and one made after
/// it then send all their data in datagrams that fit that path, and IP
/// refusing a larger one does not lose its octets.
#[test]
fn ipv4_tcp_fits_the_path_after_fragmentation_needed() {
    let local = IpAddress::Ipv4(LOCAL4);
    let remote = IpAddress::Ipv4(REMOTE4);
    let mut host = Host::new(IpCidr::new(local, 24));
    let mut peer = Host::new(IpCidr::new(remote, 24));
    let open = |host: &mut Host, peer: &mut Host, port: u16| {
        let mut server = tcp_socket();
        server.listen(port).unwrap();
        let server = peer.set.add(server);
        let mut client = tcp_socket();
        client
            .connect(host.iface.context(), (remote, port), port + 1000)
            .unwrap();
        let client = host.set.add(client);
        exchange_tcp(host, peer);
        assert_eq!(
            peer.set.get::<tcp::Socket<'_>>(server).state(),
            tcp::State::Established
        );
        (client, server)
    };
    let before = open(&mut host, &mut peer, 7000);

    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(frag_needed(&sent, 1000));
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 980);
    let after = open(&mut host, &mut peer, 7001);

    let payload = [7; 2048];
    for (client, server) in [before, after] {
        let client = host.set.get_mut::<tcp::Socket<'_>>(client);
        assert_eq!(client.send_slice(&payload).unwrap(), payload.len());
        let packets = exchange_tcp(&mut host, &mut peer);
        let longest = packets.iter().map(Vec::len).max();
        assert!(
            longest.is_some_and(|n| n <= 1000),
            "longest datagram {longest:?} on a 1000-octet path"
        );
        let server = peer.set.get_mut::<tcp::Socket<'_>>(server);
        let mut received = [0; 2048];
        assert_eq!(server.recv_slice(&mut received).unwrap(), payload.len());
        assert_eq!(received, payload);
    }
}

/// Sends `len` octets from `host` to `peer` after the path to it was
/// lowered, carries what leaves to `peer`, and returns the packet lengths
/// and what `peer`'s socket received.
fn datagram_over_the_path(
    host: &mut Host,
    peer: &mut Host,
    to: IpEndpoint,
    len: usize,
) -> (Vec<usize>, Option<Vec<u8>>) {
    let payload: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
    host.socket().send_slice(&payload, to).unwrap();
    host.poll();
    let packets: Vec<Vec<u8>> = host.outbound.borrow_mut().drain(..).collect();
    let lengths = packets.iter().map(Vec::len).collect();
    peer.inbound.borrow_mut().extend(packets);
    peer.poll();
    let got = peer.socket().recv().ok().map(|(data, _)| data.to_vec());
    assert!(
        got.as_ref().is_none_or(|g| *g == payload),
        "the octets sent"
    );
    (lengths, got)
}

/// DST round 6 (seed 1009656, a Fragmentation Needed of 296, then a
/// 1,402-octet datagram with nothing on the wire): a UDP datagram longer
/// than the IPv4 path MTU but within the device MTU is accepted by the
/// socket and then lost. Linux sends it in fragments that fit the path
/// (IP_PMTUDISC_WANT, the UDP default: __ip_make_skb sets DF only when the
/// datagram fits dst_mtu, and ip_fragment splits it).
#[test]
fn a_udp_datagram_over_the_ipv4_path_mtu_goes_in_fragments() {
    let remote = IpAddress::Ipv4(REMOTE4);
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24));
    let mut peer = Host::new(IpCidr::new(remote, 24));
    peer.socket().close();
    peer.socket().bind(REMOTE_PORT).unwrap();
    let to = IpEndpoint::new(remote, REMOTE_PORT);
    let sent = host.send(to, 1400);
    host.arrive(frag_needed(&sent, 1000));
    let (lengths, got) = datagram_over_the_path(&mut host, &mut peer, to, 1400);
    assert!(
        got.is_some() && lengths.iter().all(|&n| n <= 1000),
        "packets {lengths:?} on a 1000-octet path; delivered {:?} octets",
        got.map(|g| g.len())
    );
}

/// Control for the two tests above: a datagram that fits the lowered path
/// crosses in one packet.
#[test]
fn a_udp_datagram_within_the_lowered_path_crosses() {
    let remote = IpAddress::Ipv4(REMOTE4);
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24));
    let mut peer = Host::new(IpCidr::new(remote, 24));
    peer.socket().close();
    peer.socket().bind(REMOTE_PORT).unwrap();
    let to = IpEndpoint::new(remote, REMOTE_PORT);
    let sent = host.send(to, 1400);
    host.arrive(frag_needed(&sent, 1000));
    let (lengths, got) = datagram_over_the_path(&mut host, &mut peer, to, 900);
    assert_eq!(lengths, [928]);
    assert_eq!(got.map(|g| g.len()), Some(900));
}

/// The same over IPv6 after a Packet Too Big of 1280: Linux fragments at
/// the source (RFC 8200 section 4.5; IPV6_PMTUDISC_WANT, ip6_fragment).
#[test]
fn a_udp_datagram_over_the_ipv6_path_mtu_goes_in_fragments() {
    let remote = IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6));
    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let mut host = Host::new(IpCidr::new(local, 64));
    let mut peer = Host::new(IpCidr::new(remote, 64));
    peer.socket().close();
    peer.socket().bind(REMOTE_PORT).unwrap();
    let to = IpEndpoint::new(remote, REMOTE_PORT);
    let sent = host.send(to, 1400);
    host.arrive(too_big(&sent, 1280));
    let (lengths, got) = datagram_over_the_path(&mut host, &mut peer, to, 1400);
    assert!(
        got.is_some() && lengths.iter().all(|&n| n <= 1280),
        "packets {lengths:?} on a 1280-octet path; delivered {:?} octets",
        got.map(|g| g.len())
    );
}

#[test]
fn an_ethernet_udp_datagram_resumes_fragmenting_after_transmit_stalls() {
    let remote = IpAddress::Ipv4(REMOTE4);
    let local_mac = [2, 0, 0, 0, 0, 1];
    let peer_mac = [2, 0, 0, 0, 0, 2];
    let mut host = Host::on(
        IpCidr::new(IpAddress::Ipv4(LOCAL4), 24),
        HardwareAddress::Ethernet(EthernetAddress(local_mac)),
    );
    let mut peer = Host::on(
        IpCidr::new(remote, 24),
        HardwareAddress::Ethernet(EthernetAddress(peer_mac)),
    );
    peer.socket().close();
    peer.socket().bind(REMOTE_PORT).unwrap();
    let to = IpEndpoint::new(remote, REMOTE_PORT);

    host.socket().send_slice(&[7; 1400], to).unwrap();
    host.poll();
    let arp_request = host.outbound.borrow_mut().pop_front().unwrap();
    peer.arrive(arp_request);
    let arp_reply = peer.outbound.borrow_mut().pop_front().unwrap();
    host.arrive(arp_reply);
    let sent = host.outbound.borrow_mut().pop_front().unwrap();
    let mut error = Vec::new();
    error.extend_from_slice(&local_mac);
    error.extend_from_slice(&peer_mac);
    error.extend_from_slice(&[8, 0]);
    error.extend(frag_needed(&sent[ETHERNET_HEADER..], 1000));
    host.arrive(error);

    let payload: Vec<u8> = (0..1399).map(|i| (i % 251) as u8).collect();
    host.socket().send_slice(&payload, to).unwrap();
    for complete in [false, true] {
        host.wire.tx_budget = Some(1);
        host.poll();
        assert_eq!(host.outbound.borrow().len(), 1);
        let frame = host.outbound.borrow_mut().pop_front().unwrap();
        assert!(frame.len() <= ETHERNET_HEADER + 1000);
        peer.arrive(frame);
        if complete {
            let (received, _) = peer.socket().recv().unwrap();
            assert_eq!(received, payload);
        } else {
            assert!(peer.socket().recv().is_err());
        }
    }
}

#[test]
fn udp_can_send_from_a_fifth_configured_address() {
    use fictionet_net::socket::udp::UdpMetadata;

    let mut config = Config::new(HardwareAddress::Ip);
    config.link_limits.addresses = 5;
    config.ip_limits = Some(fictionet_net::iface::IpLimits {
        addresses4: 5,
        ..fictionet_net::iface::IpLimits::new(1500, fictionet_net::iface::REASSEMBLY_DATA)
    });
    let mut host = Host::with_config(IpCidr::new(LOCAL4.into(), 24), config);
    let explicit = Ipv4Address::new(192, 168, 1, 6);
    host.iface.update_ip_addrs(|addresses| {
        for octet in 3..=6 {
            addresses
                .push(IpCidr::new(Ipv4Address::new(192, 168, 1, octet).into(), 24))
                .unwrap();
        }
        let excess = IpCidr::new(Ipv4Address::new(192, 168, 1, 7).into(), 24);
        assert_eq!(addresses.push(excess), Err(excess));
    });
    let mut metadata = UdpMetadata::from(IpEndpoint::new(REMOTE4.into(), REMOTE_PORT));
    metadata.local_address = Some(explicit.into());
    host.socket().send_slice(&[1, 2, 3], metadata).unwrap();
    host.poll();
    let packet = host.outbound.borrow_mut().pop_front().expect("UDP packet");
    assert_eq!(&packet[12..16], &explicit.octets());

    host.iface.update_ip_addrs(|addresses| {
        assert_eq!(addresses.pop().unwrap().address(), explicit.into());
    });
    host.socket().send_slice(&[4, 5, 6], metadata).unwrap();
    host.poll();
    assert!(host.outbound.borrow().is_empty());
}

fn poll_at(host: &mut Host, ms: i64) {
    let _ = host
        .iface
        .poll(Instant::from_millis(ms), &mut host.wire, &mut host.set);
}

/// RFC 5927 section 4.1, Linux `tcp_v4_err`: a Fragmentation Needed whose
/// quoted TCP sequence number lies outside SND.UNA up to SND.MAX changes
/// no path; one quoting a segment in flight lowers it.
#[test]
fn a_fragmentation_needed_quoting_a_tcp_sequence_outside_the_window_changes_no_path() {
    let local = IpAddress::Ipv4(LOCAL4);
    let remote = IpAddress::Ipv4(REMOTE4);
    let mut host = Host::new(IpCidr::new(local, 24));
    let mut peer = Host::new(IpCidr::new(remote, 24));
    let mut server = tcp_socket();
    server.listen(7000).unwrap();
    let _server = peer.set.add(server);
    let mut client = tcp_socket();
    client
        .connect(host.iface.context(), (remote, 7000), 8000)
        .unwrap();
    let client = host.set.add(client);
    exchange_tcp(&mut host, &mut peer);
    let socket = host.set.get_mut::<tcp::Socket<'_>>(client);
    assert_eq!(socket.send_slice(&[7; 1000]).unwrap(), 1000);
    host.poll();
    let segment = host
        .outbound
        .borrow_mut()
        .pop_front()
        .expect("a segment in flight");
    let mut forged = segment.clone();
    let seq = u32::from_be_bytes([forged[24], forged[25], forged[26], forged[27]]);
    forged[24..28].copy_from_slice(&seq.wrapping_add(1 << 30).to_be_bytes());
    host.arrive(frag_needed(&forged, 1000));
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1480);
    host.arrive(frag_needed(&segment, 1000));
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 980);
}

/// Linux `ip_rt_mtu_expires` and `ip6_rt_mtu_expires`: a path MTU learned
/// from an ICMP message holds ten minutes, then the path is back at the
/// link's MTU (RFC 1191 section 6.3, RFC 8201 section 5.3).
#[test]
fn a_learned_path_mtu_returns_to_the_link_mtu_after_ten_minutes() {
    let local = IpAddress::Ipv4(LOCAL4);
    let remote = IpAddress::Ipv4(REMOTE4);
    let mut host = Host::new(IpCidr::new(local, 24));
    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(frag_needed(&sent, 1300));
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1280);
    poll_at(&mut host, 599_999);
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1280);
    poll_at(&mut host, 600_000);
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1480);

    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let remote = IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6));
    let mut host = Host::new(IpCidr::new(local, 64));
    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(too_big(&sent, 1400));
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1360);
    poll_at(&mut host, 599_999);
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1360);
    poll_at(&mut host, 600_000);
    assert_eq!(host.iface.udp_max_sizes(local, remote, 0).1, 1460);
}
