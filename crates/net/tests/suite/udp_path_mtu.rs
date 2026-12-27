//! An ICMPv4 Fragmentation Needed or an ICMPv6 Packet Too Big about a
//! datagram a UDP socket sent reaches that socket as an ICMP error (RFC 1122
//! section 4.1.3.3: "UDP MUST pass to the application layer all ICMP error
//! messages that it receives from the IP layer"), each time the path's MTU
//! drops, and the socket keeps sending.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use fictionet_interface_datagrams::IcmpMessage;
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::tcp;
use fictionet_net::socket::tcp::TcpOptions;
use fictionet_net::socket::udp::{DfMode, SendRefusal, UdpError};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::wire::{
    HardwareAddress, IpAddress, IpCidr, IpEndpoint, Ipv4Address, Ipv6Address,
};
use fictionet_net::{Error, Net, OwnedNet, TcpStream, UdpSocket};

use super::memory::net_sized;

type Shared = Rc<RefCell<VecDeque<Vec<u8>>>>;

struct Wire {
    rx: Shared,
    tx: Shared,
    frame: Vec<u8>,
}

impl Device for Wire {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.frame = self.rx.borrow_mut().pop_front()?;
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        let packet = core::mem::take(&mut self.frame);
        self.tx.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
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
    net: OwnedNet,
    wire: Wire,
    inbound: Shared,
    outbound: Shared,
    socket: UdpSocket,
}

impl Host {
    fn new(address: IpCidr) -> Self {
        let inbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let outbound: Shared = Rc::new(RefCell::new(VecDeque::new()));
        let mut wire = Wire {
            frame: Vec::new(),
            rx: inbound.clone(),
            tx: outbound.clone(),
        };
        // The UDP ports are drawn from the low octet of the address.
        let id = match address.address() {
            IpAddress::Ipv4(a) => a.to_bits(),
            IpAddress::Ipv6(a) => a.to_bits() as u32,
        };
        // Two TCP connections of 4096-octet buffers; one UDP socket of
        // queues of 4 datagrams and 8192 octets.
        let mut net = Net::builder(
            HardwareAddress::Ip,
            super::secrets_of(1, id as u8),
            net_sized(2, 4096, 1, 4, 8192),
        )
        .build(&mut wire, Instant::from_millis(0))
        .unwrap();
        net.set_ip_addrs(&[address]).unwrap();
        let socket = net.bind_udp(PORT).unwrap();
        let mut host = Self {
            net,
            wire,
            inbound,
            outbound,
            socket,
        };
        host.poll();
        host
    }

    fn poll(&mut self) {
        let _ = self.net.poll(Instant::from_millis(0), &mut self.wire);
    }

    /// Queues `data` to `to` on the UDP socket.
    fn send_slice(&mut self, data: &[u8], to: impl Into<IpEndpoint>) {
        self.net
            .udp_mut(&self.socket)
            .send_to(data, to.into())
            .unwrap();
    }

    fn set_df_mode(&mut self, mode: DfMode) {
        let mut udp = self.net.udp_mut(&self.socket);
        let options = udp.options().unwrap().df_mode(mode);
        udp.set_options(options).unwrap();
    }

    fn df_mode(&mut self) -> DfMode {
        self.net.udp(&self.socket).options().unwrap().get_df_mode()
    }

    fn take_icmp_error(&mut self) -> Option<IcmpMessage> {
        match self.net.udp_mut(&self.socket).take_error().unwrap() {
            Some(UdpError::Icmp(m)) => Some(m),
            Some(other) => panic!("not an ICMP error: {other:?}"),
            None => None,
        }
    }

    fn send_queue(&mut self) -> usize {
        self.net.udp(&self.socket).status().unwrap().send_queue
    }

    /// A TCP socket with immediate ACKs listening on `port`.
    fn listen(&mut self, port: u16) -> fictionet_net::TcpListener {
        self.net
            .listen_with(port, TcpOptions::new().ack_delay(None))
            .unwrap()
    }

    /// The connection `listener` took. The listener, the host's only one on
    /// its port, is closed then, as a socket that became the connection
    /// once left the port: it holds no second row.
    fn accept(&mut self, mut listener: fictionet_net::TcpListener) -> TcpStream {
        let stream = self
            .net
            .accept(&mut listener)
            .unwrap()
            .expect("the handshake is done");
        self.net.close(listener).unwrap();
        stream
    }

    /// A TCP socket with immediate ACKs connecting to `remote` from
    /// `port`.
    fn connect(&mut self, remote: IpEndpoint, port: u16) -> TcpStream {
        self.net
            .connect_with(remote, port, TcpOptions::new().ack_delay(None))
            .unwrap()
    }

    /// The next time the network needs a poll, from `now`.
    fn poll_at(&mut self, now: Instant) -> Option<Instant> {
        self.net.poll_at(now)
    }

    fn udp_max_sizes(&self, local: IpAddress, remote: IpAddress) -> (usize, usize) {
        self.net.udp_max_sizes(local, remote, 0)
    }

    /// Sends `len` octets to `to` and returns the one packet that left.
    fn send(&mut self, to: IpEndpoint, len: usize) -> Vec<u8> {
        self.send_slice(&vec![7; len], to);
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
fn default_udp_sends_remain_atomic_in_a_same_instant_burst() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    let to = IpEndpoint::new(REMOTE4.into(), REMOTE_PORT);
    let mut all_atomic = true;
    for sent in 0..200_000 {
        host.send_slice(&[7], to);
        host.poll();
        let mut wire = host.outbound.borrow_mut();
        assert_eq!(wire.len(), 1, "datagram {sent} leaves at the same instant");
        let packet = wire.pop_front().unwrap();
        all_atomic &= packet[4..8] == [0, 0, 0x40, 0];
    }
    assert!(
        all_atomic,
        "default datagrams carry DF and identification zero"
    );
    assert_eq!(host.send_queue(), 0);
}

/// Datagrams without DF to 65 peers all go at once: no table of tuples
/// fills (Linux `__ip_select_ident` hashes into counters).
#[test]
fn datagrams_without_df_to_many_peers_go_at_once() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    host.set_df_mode(DfMode::Dont);
    for peer in 2..=66 {
        let address = IpAddress::v4(192, 168, 1, peer);
        let packet = host.send(IpEndpoint::new(address, REMOTE_PORT), 1);
        assert_eq!(packet[6] & 0x40, 0, "peer {peer}: DF clear");
    }
    assert_eq!(host.send_queue(), 0);
    assert_eq!(host.poll_at(Instant::ZERO), None);
}

/// A counter keeps stepping while an Identification it gave may be alive,
/// under the lifetime that Identification was given with, even after the
/// reassembly timeout is lowered; it starts again at its keyed value only
/// once every one has outlived its lifetime (RFC 6864 section 4.3).
#[test]
fn reducing_reassembly_timeout_keeps_outstanding_ipv4_identifications() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    let to = IpEndpoint::new(REMOTE4.into(), REMOTE_PORT);
    host.net
        .set_reassembly_timeout(Duration::from_millis(240_000));
    host.set_df_mode(DfMode::Dont);
    let first = host.send(to, 1);
    let first = u16::from_be_bytes([first[4], first[5]]);

    host.net
        .set_reassembly_timeout(Duration::from_millis(60_000));
    host.send_slice(&[7], to);
    let _ = host.net.poll(Instant::from_millis(130_000), &mut host.wire);
    let second = host.outbound.borrow_mut().pop_front().unwrap();
    assert_eq!(
        u16::from_be_bytes([second[4], second[5]]),
        first.wrapping_add(1)
    );

    host.send_slice(&[7], to);
    let _ = host.net.poll(Instant::from_millis(250_000), &mut host.wire);
    let after_expiry = host.outbound.borrow_mut().pop_front().unwrap();
    let key = fictionet_core::siphash::fold_key(&super::IPV4_ID_KEY);
    let (source, destination) = (u32::from(LOCAL4), u32::from(REMOTE4));
    let counter = fictionet_core::endpoints::ipv4_id_bucket(key, source, destination, 17) as usize
        % fictionet_layer_ip::ID4_BUCKETS;
    let start = fictionet_core::endpoints::ipv4_id_start(key, counter as u32, 250_000);
    assert_eq!(
        u16::from_be_bytes([after_expiry[4], after_expiry[5]]),
        start
    );
}

#[test]
fn udp_socket_queues_each_datagram_with_its_current_df_policy() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    let to = IpEndpoint::new(REMOTE4.into(), REMOTE_PORT);
    assert_eq!(host.df_mode(), DfMode::Want);
    let initial = host.send(to, 1400);
    host.arrive(frag_needed(&initial, 508));
    assert_eq!(host.take_icmp_error().unwrap().rest[2..4], [1, 252]);

    for (index, mode) in [DfMode::Do, DfMode::Dont, DfMode::Want]
        .into_iter()
        .enumerate()
    {
        host.set_df_mode(mode);
        host.send_slice(&[u8::try_from(index).unwrap()], to);
    }
    host.poll();
    let wire = host.outbound.borrow();
    assert_eq!(wire.len(), 3);
    for (index, (packet, df_set)) in wire.iter().zip([true, false, false]).enumerate() {
        assert_eq!(packet[6] & 0x40 != 0, df_set);
        assert_eq!(packet[28..], [u8::try_from(index).unwrap()]);
    }
}

#[test]
fn fragmentation_needed_reaches_the_udp_socket_as_the_mtu_drops() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    let to = IpEndpoint::new(REMOTE4.into(), REMOTE_PORT);
    for (len, mtu) in [(1400, 1300u16), (1200, 1000), (900, 576)] {
        let sent = host.send(to, len);
        assert_eq!(&sent[16..20], &REMOTE4.octets());
        host.arrive(frag_needed(&sent, mtu));
        let error = host
            .take_icmp_error()
            .expect("the Fragmentation Needed reaches the socket");
        assert_eq!((error.kind, error.code), (3, 4));
        assert_eq!(error.rest[2..4], mtu.to_be_bytes());
        assert!(host.take_icmp_error().is_none());
    }
    host.send(to, 500);
}

/// A UDP datagram from the remote, with no checksum (RFC 768).
fn datagram(data: &[u8]) -> Vec<u8> {
    let udp = 8 + data.len() as u16;
    let mut p = vec![0x45, 0, 0, 0, 0, 0, 0, 0, 64, 17, 0, 0];
    p[2..4].copy_from_slice(&(20 + udp).to_be_bytes());
    p.extend_from_slice(&REMOTE4.octets());
    p.extend_from_slice(&LOCAL4.octets());
    let c = fold(sum(&p, 0));
    p[10..12].copy_from_slice(&c.to_be_bytes());
    for field in [REMOTE_PORT, PORT, udp, 0] {
        p.extend_from_slice(&field.to_be_bytes());
    }
    p.extend_from_slice(data);
    p
}

/// The native run beside `ProgramOf.next`: the datagram a peek showed stays the one shown over an
/// ICMP report, a poll that drops a datagram over the path's MTU, and an arrival in the same poll.
#[test]
fn a_datagram_shown_stays_over_a_report_and_a_dropped_send() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    let to = IpEndpoint::new(REMOTE4.into(), REMOTE_PORT);
    let shown = |host: &Host| {
        let socket = host.net.udp(&host.socket);
        socket.peek().map(|(lent, _)| lent.to_vec())
    };
    host.set_df_mode(DfMode::Do);
    let sent = host.send(to, 1400);
    host.arrive(datagram(b"one"));
    assert_eq!(shown(&host), Ok(b"one".to_vec()));

    host.send_slice(&[7; 1400], to);
    host.inbound.borrow_mut().push_back(datagram(b"two"));
    host.arrive(frag_needed(&sent, 1300));
    assert!(host.outbound.borrow().is_empty(), "it no longer fits");
    assert_eq!(host.send_queue(), 0, "and is dropped");
    assert_eq!(shown(&host), Ok(b"one".to_vec()));
    let mut socket = host.net.udp_mut(&host.socket);
    assert!(socket.take_error().unwrap().is_some());
    let mut out = [0; 8];
    for data in [b"one", b"two"] {
        assert_eq!(socket.recv_from(&mut out).unwrap().0, 3);
        assert_eq!(&out[..3], data);
    }
}

#[test]
fn packet_too_big_reaches_the_udp_socket_as_the_mtu_drops() {
    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let mut host = Host::new(IpCidr::new(local, 64).unwrap());
    let to = IpEndpoint::new(
        IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6)),
        REMOTE_PORT,
    );
    for (len, mtu) in [(1400, 1400u32), (1300, 1350), (1200, 1280)] {
        let sent = host.send(to, len);
        assert_eq!(&sent[24..40], &REMOTE6.to_be_bytes());
        host.arrive(too_big(&sent, mtu));
        let error = host
            .take_icmp_error()
            .expect("the Packet Too Big reaches the socket");
        assert_eq!((error.kind, error.code), (2, 0));
        assert_eq!(error.rest, mtu.to_be_bytes());
        assert!(host.take_icmp_error().is_none());
    }
    host.send(to, 500);
}

#[test]
fn udp_max_sizes_follows_the_ipv4_destination_path() {
    let local = IpAddress::Ipv4(LOCAL4);
    let remote = IpAddress::Ipv4(REMOTE4);
    let other = IpAddress::v4(192, 168, 1, 3);
    let mut host = Host::new(IpCidr::new(local, 24).unwrap());
    let before = host.udp_max_sizes(local, remote);
    assert_eq!(before.1, 1480);

    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(frag_needed(&sent, 1300));

    assert_eq!(host.udp_max_sizes(local, remote), (before.0, 1280));
    assert_eq!(host.udp_max_sizes(local, other), before);
}

#[test]
fn udp_max_sizes_follows_the_ipv6_destination_path() {
    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let remote = IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6));
    let other = IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6 + 1));
    let mut host = Host::new(IpCidr::new(local, 64).unwrap());
    let before = host.udp_max_sizes(local, remote);
    assert_eq!(before.1, 1460);

    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(too_big(&sent, 1400));

    assert_eq!(host.udp_max_sizes(local, remote), (before.0, 1360));
    assert_eq!(host.udp_max_sizes(local, other), before);
}

fn exchange_tcp(host: &mut Host, peer: &mut Host) -> Vec<Vec<u8>> {
    let mut sent = Vec::new();
    for _ in 0..100 {
        host.poll();
        let packets: Vec<_> = host.outbound.borrow_mut().drain(..).collect();
        if packets.is_empty() {
            // A segment IP refused ends that poll's egress; the host asks
            // for the next poll at once.
            let due = host.poll_at(Instant::from_millis(0));
            if due.is_some_and(|t| t.total_millis() == 0) {
                continue;
            }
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
    let mut host = Host::new(IpCidr::new(local, 64).unwrap());
    let mut peers = [REMOTE6, REMOTE6 + 1].map(|address| {
        let address = IpAddress::Ipv6(Ipv6Address::from_bits(address));
        let mut peer = Host::new(IpCidr::new(address, 64).unwrap());
        let listener = peer.listen(REMOTE_PORT);
        let client = host.connect(IpEndpoint::new(address, REMOTE_PORT), 6000);
        exchange_tcp(&mut host, &mut peer);
        let server = peer.accept(listener);
        assert_eq!(
            peer.net.tcp(&server).status().unwrap().state,
            tcp::State::Established
        );
        (address, peer, client, server)
    });

    let remote = peers[0].0;
    assert_eq!(host.udp_max_sizes(local, remote).1, 1460);
    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(too_big(&sent, 1280));
    assert_eq!(host.take_icmp_error().unwrap().rest, 1280u32.to_be_bytes());
    assert_eq!(host.udp_max_sizes(local, remote).1, 1240);
    assert_eq!(host.udp_max_sizes(local, peers[1].0).1, 1460);

    let payload = [7; 2048];
    for (expected_max, (_, peer, client, server)) in [1280, 1500].into_iter().zip(&mut peers) {
        assert_eq!(
            host.net.tcp_mut(client).send(&payload).unwrap(),
            payload.len()
        );
        let packets = exchange_tcp(&mut host, peer);
        assert_eq!(packets.iter().map(Vec::len).max(), Some(expected_max));
        let mut received = [0; 2048];
        assert_eq!(
            peer.net.tcp_mut(server).recv(&mut received).unwrap(),
            payload.len()
        );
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
    let mut host = Host::new(IpCidr::new(local, 24).unwrap());
    let mut peer = Host::new(IpCidr::new(remote, 24).unwrap());
    let open = |host: &mut Host, peer: &mut Host, port: u16| {
        let listener = peer.listen(port);
        let client = host.connect(IpEndpoint::new(remote, port), port + 1000);
        exchange_tcp(host, peer);
        let server = peer.accept(listener);
        assert_eq!(
            peer.net.tcp(&server).status().unwrap().state,
            tcp::State::Established
        );
        (client, server)
    };
    let before = open(&mut host, &mut peer, 7000);

    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(frag_needed(&sent, 1000));
    assert_eq!(host.udp_max_sizes(local, remote).1, 980);
    let after = open(&mut host, &mut peer, 7001);

    let payload = [7; 2048];
    for (client, server) in [before, after] {
        assert_eq!(
            host.net.tcp_mut(&client).send(&payload).unwrap(),
            payload.len()
        );
        let packets = exchange_tcp(&mut host, &mut peer);
        let longest = packets.iter().map(Vec::len).max();
        assert!(
            longest.is_some_and(|n| n <= 1000),
            "longest datagram {longest:?} on a 1000-octet path"
        );
        let mut received = [0; 2048];
        assert_eq!(
            peer.net.tcp_mut(&server).recv(&mut received).unwrap(),
            payload.len()
        );
        assert_eq!(received, payload);
    }
}

/// RFC 5927 section 4.1, Linux `tcp_v4_err`: a Fragmentation Needed whose
/// quoted TCP sequence number lies outside SND.UNA up to SND.MAX changes
/// no path; one quoting a segment in flight lowers it.
#[test]
fn a_fragmentation_needed_quoting_a_tcp_sequence_outside_the_window_changes_no_path() {
    let local = IpAddress::Ipv4(LOCAL4);
    let remote = IpAddress::Ipv4(REMOTE4);
    let mut host = Host::new(IpCidr::new(local, 24).unwrap());
    let mut peer = Host::new(IpCidr::new(remote, 24).unwrap());
    let _server = peer.listen(7000);
    let client = host.connect(IpEndpoint::new(remote, 7000), 8000);
    exchange_tcp(&mut host, &mut peer);
    assert_eq!(host.net.tcp_mut(&client).send(&[7; 1000]).unwrap(), 1000);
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
    assert_eq!(host.udp_max_sizes(local, remote).1, 1480);
    host.arrive(frag_needed(&segment, 1000));
    assert_eq!(host.udp_max_sizes(local, remote).1, 980);
}

fn poll_at(host: &mut Host, ms: i64) {
    let _ = host.net.poll(Instant::from_millis(ms), &mut host.wire);
}

/// Linux `ip_rt_mtu_expires` and `ip6_rt_mtu_expires` (ten minutes): a path
/// MTU learned from a transport-validated Fragmentation Needed or Packet Too
/// Big holds until the expiry and returns to the link MTU at ten minutes.
#[test]
fn a_learned_path_mtu_returns_to_the_link_mtu_after_ten_minutes() {
    let local = IpAddress::Ipv4(LOCAL4);
    let remote = IpAddress::Ipv4(REMOTE4);
    let mut host = Host::new(IpCidr::new(local, 24).unwrap());
    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(frag_needed(&sent, 1300));
    assert_eq!(host.udp_max_sizes(local, remote).1, 1280);
    poll_at(&mut host, 599_999);
    assert_eq!(host.udp_max_sizes(local, remote).1, 1280);
    poll_at(&mut host, 600_000);
    assert_eq!(host.udp_max_sizes(local, remote).1, 1480);

    let local = IpAddress::Ipv6(Ipv6Address::from_bits(LOCAL6));
    let remote = IpAddress::Ipv6(Ipv6Address::from_bits(REMOTE6));
    let mut host = Host::new(IpCidr::new(local, 64).unwrap());
    let sent = host.send(IpEndpoint::new(remote, REMOTE_PORT), 1400);
    host.arrive(too_big(&sent, 1400));
    assert_eq!(host.udp_max_sizes(local, remote).1, 1360);
    poll_at(&mut host, 599_999);
    assert_eq!(host.udp_max_sizes(local, remote).1, 1360);
    poll_at(&mut host, 600_000);
    assert_eq!(host.udp_max_sizes(local, remote).1, 1460);
}

/// A datagram longer than the path is known to take does not go, and the
/// program is told so (RFC 1122 section 4.1.3.3; RFC 1191 section 6.1), as
/// after the Fragmentation Needed that taught the path: a program that hears
/// nothing sends the same length for ever and none arrives (long seed
/// 300005483712: 201 datagrams of 1400 octets on a path of 1280).
#[test]
fn a_datagram_over_the_known_path_mtu_tells_its_socket() {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    let to = IpEndpoint::new(REMOTE4.into(), REMOTE_PORT);
    let sent = host.send(to, 1400);
    host.arrive(frag_needed(&sent, 1280));
    assert!(host.take_icmp_error().is_some(), "control: told once");

    let taken = host.net.udp_mut(&host.socket).send_to(&[7; 1400], to);
    host.poll();
    assert!(
        host.outbound.borrow().is_empty(),
        "it does not fit the path"
    );
    assert_eq!(host.send_queue(), 0, "nor does it wait");
    assert_eq!(taken, Ok(()));
    let mut told = || host.net.udp_mut(&host.socket).take_error().unwrap();
    assert_eq!(
        told(),
        Some(UdpError::Refused(SendRefusal::TooLarge(1260))),
        "the most IP carries on the path, the UDP header included"
    );
    assert_eq!(told(), None, "read once");
}

/// Under `Do` a datagram the path is known not to take is refused by the
/// call that sends it, as on Linux (EMSGSIZE, and no error after it): the
/// longest it takes is the longest IP sends.
#[test]
fn under_do_a_send_takes_what_the_path_takes() {
    let v6 = |a| IpAddress::Ipv6(Ipv6Address::from_bits(a));
    for (local, remote, header) in [
        (IpAddress::Ipv4(LOCAL4), REMOTE4.into(), 28),
        (v6(LOCAL6), v6(REMOTE6), 48),
    ] {
        let mut host = Host::new(IpCidr::new(local, 24).unwrap());
        let to = IpEndpoint::new(remote, REMOTE_PORT);
        let sent = host.send(to, 1400);
        host.arrive(match local {
            IpAddress::Ipv4(_) => frag_needed(&sent, 1300),
            IpAddress::Ipv6(_) => too_big(&sent, 1300),
        });
        assert!(host.take_icmp_error().is_some(), "control: the path's MTU");
        host.set_df_mode(DfMode::Do);
        let most = 1300 - header;
        for len in most - 30..=most + 30 {
            let data = vec![7; len];
            for way in 0..3 {
                let mut udp = host.net.udp_mut(&host.socket);
                let taken = match way {
                    0 => udp.send_to(&data, to),
                    1 => udp
                        .send_to_with(len, to, |room| {
                            room.copy_from_slice(&data);
                            Some(())
                        })
                        .map(|_| ()),
                    _ => udp
                        .reserve(len, to)
                        .map(|room| room.copy_from_slice(&data))
                        .and_then(|()| udp.commit()),
                };
                host.poll();
                let went: Vec<usize> = host
                    .outbound
                    .borrow_mut()
                    .drain(..)
                    .map(|p| p.len())
                    .collect();
                if len <= most {
                    assert_eq!((taken, went), (Ok(()), vec![len + header]), "{len} fits");
                } else {
                    assert_eq!(
                        (taken, went),
                        (Err(Error::TooLarge), vec![]),
                        "{len} does not"
                    );
                }
                assert_eq!(host.net.udp_mut(&host.socket).take_error(), Ok(None));
                assert_eq!(host.send_queue(), 0);
            }
        }
        // `Want` and `Dont` take it as before, and so does another path.
        host.set_df_mode(DfMode::Want);
        assert_eq!(
            host.net.udp_mut(&host.socket).send_to(&[7; 1400], to),
            Ok(())
        );
    }
}

/// The same for a datagram reserved before the path was known to take less,
/// or before the mode was `Do`: the commit refuses it, as `send_to` does.
#[test]
fn under_do_a_commit_takes_what_the_path_takes_now() {
    let v6 = |a| IpAddress::Ipv6(Ipv6Address::from_bits(a));
    for (local, remote) in [
        (IpAddress::Ipv4(LOCAL4), REMOTE4.into()),
        (v6(LOCAL6), v6(REMOTE6)),
    ] {
        for set_before in [true, false] {
            for reserved in [false, true] {
                let mut host = Host::new(IpCidr::new(local, 24).unwrap());
                let to = IpEndpoint::new(remote, REMOTE_PORT);
                let sent = host.send(to, 1400);
                if set_before {
                    host.set_df_mode(DfMode::Do);
                }
                if reserved {
                    host.net
                        .udp_mut(&host.socket)
                        .reserve(1400, to)
                        .unwrap()
                        .fill(7);
                }
                host.arrive(match local {
                    IpAddress::Ipv4(_) => frag_needed(&sent, 1300),
                    IpAddress::Ipv6(_) => too_big(&sent, 1300),
                });
                assert!(host.take_icmp_error().is_some(), "control: the path's MTU");
                host.set_df_mode(DfMode::Do);
                let mut udp = host.net.udp_mut(&host.socket);
                let taken = if reserved {
                    udp.commit()
                } else {
                    udp.send_to(&[7; 1400], to)
                };
                let case = format!("{local} set before {set_before} reserved {reserved}");
                assert_eq!(taken, Err(Error::TooLarge), "{case}");
                assert_eq!(host.send_queue(), 0, "{case}");
                host.poll();
                assert!(host.outbound.borrow().is_empty(), "{case}");
                assert_eq!(host.net.udp_mut(&host.socket).take_error(), Ok(None));
            }
        }
    }
}

/// What someone off the path sends the host: one ICMP message, from an
/// address of no router on the way.
#[derive(Clone, Copy, Debug)]
enum Forged {
    Nothing,
    /// Quotes the TCP connection's addresses and ports, with a sequence
    /// number the sender does not know.
    TcpWrongSequence,
    /// Quotes a UDP datagram from the host's bound port to the peer, which
    /// the host never sent.
    UdpNeverSent,
}

/// A TCP transfer of at most 40 s over a path of 1500 octets, `forged` in
/// its first second: how many segments with data went without DF, and how
/// long the longest silence was, in ms.
fn transfer(forged: Forged) -> (u32, i64) {
    let mut host = Host::new(IpCidr::new(IpAddress::Ipv4(LOCAL4), 24).unwrap());
    let mut peer = Host::new(IpCidr::new(IpAddress::Ipv4(REMOTE4), 24).unwrap());
    let mut listener = peer.listen(7000);
    let client = host.connect(IpEndpoint::new(REMOTE4.into(), 7000), 8000);
    let mut server = None;
    let (mut without_df, mut moved_at, mut silence) = (0, 0, 0);
    let mut out = vec![0; 8192];
    for ms in 0..40_000 {
        let now = Instant::from_millis(ms);
        if ms == 500 {
            let mut quoted = vec![0; 28];
            quoted[0] = 0x45;
            quoted[2..4].copy_from_slice(&1500u16.to_be_bytes());
            quoted[8] = 64;
            quoted[12..16].copy_from_slice(&LOCAL4.octets());
            quoted[16..20].copy_from_slice(&REMOTE4.octets());
            let (protocol, from, to) = match forged {
                Forged::UdpNeverSent => (17, PORT, 9u16),
                _ => (6, 8000, 7000),
            };
            quoted[9] = protocol;
            quoted[20..22].copy_from_slice(&from.to_be_bytes());
            quoted[22..24].copy_from_slice(&to.to_be_bytes());
            if !matches!(forged, Forged::Nothing) {
                host.inbound
                    .borrow_mut()
                    .push_back(frag_needed(&quoted, 68));
            }
        }
        if server.is_none() {
            server = peer.net.accept(&mut listener).unwrap();
        }
        let _ = host.net.tcp_mut(&client).send(&[7; 8192]);
        let _ = host.net.poll(now, &mut host.wire);
        for packet in host.outbound.borrow_mut().drain(..) {
            without_df += u32::from(packet[9] == 6 && packet.len() > 60 && packet[6] & 0x40 == 0);
            peer.inbound.borrow_mut().push_back(packet);
        }
        let _ = peer.net.poll(now, &mut peer.wire);
        if let Some(server) = &server
            && peer.net.tcp_mut(server).recv(&mut out).is_ok_and(|n| n > 0)
        {
            silence = silence.max(ms - moved_at);
            moved_at = ms;
        }
        let _ = peer.net.poll(now, &mut peer.wire);
        host.inbound
            .borrow_mut()
            .extend(peer.outbound.borrow_mut().drain(..));
    }
    (without_df, silence.max(40_000 - moved_at))
}

/// One message from off the path must not stop a connection. Quoting a UDP
/// datagram takes no guess but the host's port: it puts the path to the
/// peer at 552 octets without DF for every protocol, and after 65,536 such
/// segments TCP holds the next back.
#[test]
fn one_forged_message_stops_no_connection() {
    let runs = [
        Forged::Nothing,
        Forged::TcpWrongSequence,
        Forged::UdpNeverSent,
    ]
    .map(|forged| (forged, transfer(forged)));
    for (forged, (without_df, silence)) in runs {
        eprintln!("{forged:?}: {without_df} segments without DF, longest silence {silence} ms");
    }
    for (forged, (_, silence)) in runs {
        assert!(silence < 5_000, "{forged:?}: silent for {silence} ms");
    }
}
