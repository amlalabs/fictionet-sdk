//! End-to-end integration tests for `fictionet_net::socket::dhcpv4`, driving
//! the formally verified `fictionet_engine_dhcp::Client` through
//! `Interface::poll`, `poll_egress`, and `poll_ingress_single` alongside TCP,
//! UDP, and DNS sockets in the same `SocketSet`.
#![cfg(feature = "socket-dhcpv4")]
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;
#[cfg(feature = "async")]
use std::sync::Arc;
#[cfg(feature = "async")]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(feature = "async")]
use std::task::{Wake, Waker};

use fictionet_net::iface::{
    Config, Interface, PollIngressSingleResult, PollResult, SocketSet, SocketStorage,
};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::dhcpv4::{
    self, DHCP_CLIENT_PORT, DHCP_SERVER_PORT, DhcpOption, Event as DhcpEvent, Socket as DhcpSocket,
};
use fictionet_net::socket::dns::{self, DnsQuery};
use fictionet_net::socket::{Socket as AnySocket, tcp, udp};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, IpAddress, Ipv4Address, Ipv4Cidr};
use fictionet_proto_dhcp::dhcp;

const CLIENT_MAC: EthernetAddress = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x10]);
const SERVER_MAC: [u8; 6] = [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee];
const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
const CLIENT_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 50);
const ROUTER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 254);
const DNS1: Ipv4Address = Ipv4Address::new(1, 1, 1, 1);
const DNS2: Ipv4Address = Ipv4Address::new(8, 8, 8, 8);

struct QueueDevice {
    rx: VecDeque<Vec<u8>>,
    tx: VecDeque<Vec<u8>>,
    medium: Medium,
}

impl QueueDevice {
    fn new(medium: Medium) -> Self {
        Self {
            rx: VecDeque::new(),
            tx: VecDeque::new(),
            medium,
        }
    }
}

struct VecRx(Vec<u8>);
impl RxToken for VecRx {
    fn consume<R, F: FnOnce(&[u8]) -> R>(self, f: F) -> R {
        f(&self.0)
    }
}

struct VecTx<'a>(&'a mut VecDeque<Vec<u8>>);
impl TxToken for VecTx<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut buf = vec![0u8; len];
        let res = f(&mut buf);
        self.0.push_back(buf);
        res
    }
}

impl Device for QueueDevice {
    type RxToken<'a>
        = VecRx
    where
        Self: 'a;
    type TxToken<'a>
        = VecTx<'a>
    where
        Self: 'a;

    fn receive(&mut self, _timestamp: Instant) -> Option<(Self::RxToken<'_>, Self::TxToken<'_>)> {
        let frame = self.rx.pop_front()?;
        Some((VecRx(frame), VecTx(&mut self.tx)))
    }

    fn transmit(&mut self, _timestamp: Instant) -> Option<Self::TxToken<'_>> {
        Some(VecTx(&mut self.tx))
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = self.medium;
        caps.max_transmission_unit = match self.medium {
            Medium::Ethernet => 1514,
            Medium::Ip => 1500,
        };
        caps
    }
}

#[cfg(feature = "async")]
struct CountWake(AtomicUsize);

#[cfg(feature = "async")]
impl Wake for CountWake {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

#[cfg(feature = "async")]
fn count_waker() -> (Arc<CountWake>, Waker) {
    let c = Arc::new(CountWake(AtomicUsize::new(0)));
    (Arc::clone(&c), Waker::from(c))
}

fn internet_sum(mut acc: u32, data: &[u8]) -> u32 {
    let mut i = 0;
    while i + 1 < data.len() {
        acc += u32::from(u16::from_be_bytes([data[i], data[i + 1]]));
        i += 2;
    }
    if i < data.len() {
        acc += u32::from(data[i]) << 8;
    }
    acc
}

fn checksum(acc: u32) -> u16 {
    let mut acc = acc;
    while (acc >> 16) != 0 {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    !(acc as u16)
}

fn build_eth_udp_v4(
    src_mac: [u8; 6],
    dst_mac: [u8; 6],
    src_ip: Ipv4Address,
    dst_ip: Ipv4Address,
    src_port: u16,
    dst_port: u16,
    payload: &[u8],
) -> Vec<u8> {
    let udp_len = (8 + payload.len()) as u16;
    let ip_len = 20 + udp_len;
    let mut frame = vec![0u8; 14 + ip_len as usize];
    frame[0..6].copy_from_slice(&dst_mac);
    frame[6..12].copy_from_slice(&src_mac);
    frame[12..14].copy_from_slice(&[0x08, 0x00]);
    let ip = &mut frame[14..];
    ip[0] = 0x45;
    ip[2..4].copy_from_slice(&ip_len.to_be_bytes());
    ip[4..6].copy_from_slice(&1u16.to_be_bytes());
    ip[8] = 64;
    ip[9] = 17;
    ip[12..16].copy_from_slice(&src_ip.octets());
    ip[16..20].copy_from_slice(&dst_ip.octets());
    let ip_sum = checksum(internet_sum(0, &ip[..20]));
    ip[10..12].copy_from_slice(&ip_sum.to_be_bytes());
    let udp = &mut ip[20..];
    udp[0..2].copy_from_slice(&src_port.to_be_bytes());
    udp[2..4].copy_from_slice(&dst_port.to_be_bytes());
    udp[4..6].copy_from_slice(&udp_len.to_be_bytes());
    udp[8..].copy_from_slice(payload);
    let mut pseudo = [0u8; 12];
    pseudo[0..4].copy_from_slice(&src_ip.octets());
    pseudo[4..8].copy_from_slice(&dst_ip.octets());
    pseudo[9] = 17;
    pseudo[10..12].copy_from_slice(&udp_len.to_be_bytes());
    let mut c = checksum(internet_sum(internet_sum(0, &pseudo), udp));
    if c == 0 {
        c = 0xffff;
    }
    udp[6..8].copy_from_slice(&c.to_be_bytes());
    frame
}

fn parse_eth_udp_v4(frame: &[u8]) -> (Ipv4Address, Ipv4Address, u16, u16, &[u8]) {
    assert!(frame.len() >= 42);
    assert_eq!(&frame[12..14], &[0x08, 0x00]);
    let ip = &frame[14..];
    let ihl = usize::from(ip[0] & 0x0f) * 4;
    let total = usize::from(u16::from_be_bytes([ip[2], ip[3]]));
    assert_eq!(ip[9], 17);
    let src = Ipv4Address::new(ip[12], ip[13], ip[14], ip[15]);
    let dst = Ipv4Address::new(ip[16], ip[17], ip[18], ip[19]);
    let udp = &ip[ihl..total];
    let sp = u16::from_be_bytes([udp[0], udp[1]]);
    let dp = u16::from_be_bytes([udp[2], udp[3]]);
    let ulen = usize::from(u16::from_be_bytes([udp[4], udp[5]]));
    (src, dst, sp, dp, &udp[8..ulen])
}

/// The ARP reply of `mac` at `ip` to the ARP request `request`.
fn arp_reply(request: &[u8], mac: [u8; 6], ip: Ipv4Address) -> Vec<u8> {
    let mut f = vec![0u8; 42];
    f[0..6].copy_from_slice(&request[6..12]);
    f[6..12].copy_from_slice(&mac);
    f[12..14].copy_from_slice(&[0x08, 0x06]);
    let arp = &mut f[14..];
    arp[0..2].copy_from_slice(&[0, 1]);
    arp[2..4].copy_from_slice(&[0x08, 0x00]);
    arp[4] = 6;
    arp[5] = 4;
    arp[6..8].copy_from_slice(&[0, 2]);
    arp[8..14].copy_from_slice(&mac);
    arp[14..18].copy_from_slice(&ip.octets());
    arp[18..24].copy_from_slice(&request[22..28]);
    arp[24..28].copy_from_slice(&request[28..32]);
    f
}

fn build_dhcp_reply(msg_type: u8, xid: u32, yiaddr: Ipv4Address, lease_secs: u32) -> Vec<u8> {
    build_dhcp_reply_from(SERVER_IP, msg_type, xid, yiaddr, lease_secs)
}

/// As `build_dhcp_reply`, from the server whose identifier is `server`.
fn build_dhcp_reply_from(
    server: Ipv4Address,
    msg_type: u8,
    xid: u32,
    yiaddr: Ipv4Address,
    lease_secs: u32,
) -> Vec<u8> {
    let mut buf = vec![0u8; 240];
    buf[0] = 2; // BOOTREPLY
    buf[1] = 1; // Ethernet
    buf[2] = 6; // hlen
    buf[4..8].copy_from_slice(&xid.to_be_bytes());
    buf[16..20].copy_from_slice(&yiaddr.octets());
    buf[28..34].copy_from_slice(&CLIENT_MAC.0);
    buf[236..240].copy_from_slice(&[99, 130, 83, 99]);

    let push = |out: &mut Vec<u8>, code: u8, val: &[u8]| {
        out.push(code);
        out.push(val.len() as u8);
        out.extend_from_slice(val);
    };

    push(&mut buf, 53, &[msg_type]);
    push(&mut buf, 54, &server.octets());
    let mut cid = vec![1];
    cid.extend_from_slice(&CLIENT_MAC.0);
    push(&mut buf, 61, &cid);
    if msg_type != 6 {
        push(&mut buf, 51, &lease_secs.to_be_bytes());
        push(&mut buf, 1, &[255, 255, 255, 0]);
        push(&mut buf, 3, &ROUTER_IP.octets());
        let mut dns = Vec::new();
        dns.extend_from_slice(&DNS1.octets());
        dns.extend_from_slice(&DNS2.octets());
        push(&mut buf, 6, &dns);
    }
    buf.push(255);
    if buf.len() < 300 {
        buf.resize(300, 0);
    }
    buf
}

#[test]
fn dhcpv4_dora_renewal_bounded_poll_and_waker() {
    let mut device = QueueDevice::new(Medium::Ethernet);
    let mut cfg = Config::new(HardwareAddress::Ethernet(CLIENT_MAC));
    cfg.random_seed = 0xfeed_cafe;
    let mut iface = Interface::new(cfg, &mut device, Instant::ZERO);

    let mut storage = [SocketStorage::EMPTY; 2];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let mut ack_buf = [0u8; 576];
    let opts = [DhcpOption {
        kind: 12,
        data: b"fictionet-node",
    }];
    let mut sock = DhcpSocket::new();
    sock.set_receive_packet_buffer(&mut ack_buf);
    sock.set_outgoing_options(&opts);
    let handle = sockets.add(sock);

    assert_eq!(
        sockets.get_mut::<DhcpSocket<'_>>(handle).poll(),
        Some(DhcpEvent::Deconfigured)
    );

    #[cfg(feature = "async")]
    let (wakes, waker) = count_waker();
    #[cfg(feature = "async")]
    sockets
        .get_mut::<DhcpSocket<'_>>(handle)
        .register_waker(&waker);

    // Boot DHCP via poll_egress -> schedules startup delay.
    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    let t_disc = iface
        .poll_at(Instant::ZERO, &sockets)
        .expect("startup timer");

    // Emit DHCPDISCOVER via bounded poll_egress.
    assert_eq!(
        iface.poll_egress(t_disc, &mut device, &mut sockets),
        PollResult::SocketStateChanged
    );
    let disc_frame = device.tx.pop_front().expect("DHCPDISCOVER frame");
    let (src, dst, sp, dp, disc_payload) = parse_eth_udp_v4(&disc_frame);
    assert_eq!(src, Ipv4Address::UNSPECIFIED);
    assert_eq!(dst, Ipv4Address::BROADCAST);
    assert_eq!(sp, DHCP_CLIENT_PORT);
    assert_eq!(dp, DHCP_SERVER_PORT);
    let m = dhcp::decode(disc_payload).expect("valid DISCOVER");
    assert_eq!(m.kind, dhcp::MessageType::Discover);
    let xid = u32::from_be_bytes([
        disc_payload[4],
        disc_payload[5],
        disc_payload[6],
        disc_payload[7],
    ]);

    // Deliver DHCPOFFER via bounded poll_ingress_single.
    let offer = build_dhcp_reply(2, xid, CLIENT_IP, 600);
    device.rx.push_back(build_eth_udp_v4(
        SERVER_MAC,
        EthernetAddress::BROADCAST.0,
        SERVER_IP,
        Ipv4Address::BROADCAST,
        DHCP_SERVER_PORT,
        DHCP_CLIENT_PORT,
        &offer,
    ));
    assert_eq!(
        iface.poll_ingress_single(t_disc, &mut device, &mut sockets),
        PollIngressSingleResult::SocketStateChanged
    );
    assert_eq!(
        iface.poll_egress(t_disc, &mut device, &mut sockets),
        PollResult::SocketStateChanged
    );
    let req_frame = device.tx.pop_front().expect("DHCPREQUEST frame");
    let (_, _, _, _, req_payload) = parse_eth_udp_v4(&req_frame);
    assert_eq!(
        dhcp::decode(req_payload).unwrap().kind,
        dhcp::MessageType::Request
    );

    // Deliver DHCPACK via bounded poll_ingress_single -> Configured + Waker woken!
    let ack = build_dhcp_reply(5, xid, CLIENT_IP, 600);
    device.rx.push_back(build_eth_udp_v4(
        SERVER_MAC,
        EthernetAddress::BROADCAST.0,
        SERVER_IP,
        Ipv4Address::BROADCAST,
        DHCP_SERVER_PORT,
        DHCP_CLIENT_PORT,
        &ack,
    ));
    assert_eq!(
        iface.poll_ingress_single(t_disc, &mut device, &mut sockets),
        PollIngressSingleResult::SocketStateChanged
    );
    #[cfg(feature = "async")]
    assert_eq!(wakes.0.load(Ordering::SeqCst), 1);

    match sockets.get_mut::<DhcpSocket<'_>>(handle).poll() {
        Some(DhcpEvent::Configured(c)) => {
            assert_eq!(c.address, Ipv4Cidr::new(CLIENT_IP, 24));
            assert_eq!(c.router, Some(ROUTER_IP));
            assert_eq!(c.dns_servers.as_slice(), &[DNS1, DNS2]);
            assert_eq!(c.server.identifier, SERVER_IP);
            assert!(c.packet.is_some());
        }
        other => panic!("expected Configured, got {other:?}"),
    }

    // Install acquired IP on interface and test unicast T1 renewal ACK does not emit ICMP.
    iface.update_ip_addrs(|a| {
        a.push(Ipv4Cidr::new(CLIENT_IP, 24).into()).unwrap();
    });
    // Run from wake to wake until T1's renewal starts.
    let mut t1 = t_disc;
    for _ in 0..8 {
        t1 = iface.poll_at(t1, &sockets).expect("T1 scheduled");
        let _ = iface.poll(t1, &mut device, &mut sockets);
        if !device.tx.is_empty() {
            break;
        }
    }
    // RFC 2131 section 4.4.5: the renewal goes "(via unicast)" to the
    // server, so the stack first asks for the server's hardware address
    // (RFC 1122 section 2.3.2.1), then sends the DHCPREQUEST there.
    let arp = device.tx.pop_front().expect("ARP request for the server");
    assert_eq!(&arp[12..14], &[0x08, 0x06]);
    assert_eq!(&arp[38..42], &SERVER_IP.octets());
    device.rx.push_back(arp_reply(&arp, SERVER_MAC, SERVER_IP));
    let _ = iface.poll(t1, &mut device, &mut sockets);
    let renew_frame = device.tx.pop_front().expect("T1 DHCPREQUEST");
    assert_eq!(&renew_frame[..6], &SERVER_MAC);
    let (r_src, r_dst, _, _, r_payload) = parse_eth_udp_v4(&renew_frame);
    assert_eq!(r_src, CLIENT_IP);
    assert_eq!(r_dst, SERVER_IP);
    let renew_xid = u32::from_be_bytes([r_payload[4], r_payload[5], r_payload[6], r_payload[7]]);

    // Unicast DHCPACK from SERVER_IP to CLIENT_IP must be consumed cleanly with no ICMP.
    let renew_ack = build_dhcp_reply(5, renew_xid, CLIENT_IP, 600);
    device.rx.push_back(build_eth_udp_v4(
        SERVER_MAC,
        CLIENT_MAC.0,
        SERVER_IP,
        CLIENT_IP,
        DHCP_SERVER_PORT,
        DHCP_CLIENT_PORT,
        &renew_ack,
    ));
    let _ = iface.poll(t1, &mut device, &mut sockets);
    assert!(
        device.tx.is_empty(),
        "unicast DHCPACK must be consumed without ICMP Port Unreachable"
    );
}

#[test]
fn socket_set_holds_tcp_udp_dhcpv4_and_dns_together() {
    let mut storage = [
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
        SocketStorage::EMPTY,
    ];
    let mut set = SocketSet::new(&mut storage[..]);

    let mut tcp_rx = [0u8; 64];
    let mut tcp_tx = [0u8; 64];
    let mut udp_rm = [udp::PacketMetadata::EMPTY; 2];
    let mut udp_rp = [0u8; 64];
    let mut udp_tm = [udp::PacketMetadata::EMPTY; 2];
    let mut udp_tp = [0u8; 64];
    let mut dns_slots: [Option<DnsQuery>; 2] = [const { None }; 2];

    let h_tcp = set.add(tcp::Socket::new(
        tcp::SocketBuffer::new(&mut tcp_rx[..]),
        tcp::SocketBuffer::new(&mut tcp_tx[..]),
    ));
    let h_udp = set.add(udp::Socket::new(
        udp::PacketBuffer::new(&mut udp_rm[..], &mut udp_rp[..]),
        udp::PacketBuffer::new(&mut udp_tm[..], &mut udp_tp[..]),
    ));
    let h_dhcp = set.add(dhcpv4::Socket::new());
    let h_dns = set.add(dns::Socket::new(
        &[IpAddress::Ipv4(DNS1)],
        &mut dns_slots[..],
    ));

    let mut kinds = [0usize; 4];
    for (_, sock) in set.iter() {
        match sock {
            AnySocket::Tcp(_) => kinds[0] += 1,
            AnySocket::Udp(_) => kinds[1] += 1,
            AnySocket::Dhcpv4(_) => kinds[2] += 1,
            AnySocket::Dns(_) => kinds[3] += 1,
        }
    }
    assert_eq!(kinds, [1, 1, 1, 1]);

    assert!(matches!(set.remove(h_dhcp), AnySocket::Dhcpv4(_)));
    assert!(matches!(set.remove(h_dns), AnySocket::Dns(_)));
    assert_eq!(set.iter().count(), 2);
    assert_eq!(
        set.get::<tcp::Socket<'_>>(h_tcp).state(),
        tcp::State::Closed
    );
    assert!(!set.get::<udp::Socket<'_>>(h_udp).is_open());
}

/// The second server of the rebinding test.
const SERVER2_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 2);
const SERVER2_MAC: [u8; 6] = [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0x02];

/// RFC 2131 section 4.4.5: "If no DHCPACK arrives before time T2, the
/// client moves to REBINDING state and sends (via broadcast) a
/// DHCPREQUEST message to extend its lease." The renewal goes by unicast
/// to the server that gave the lease, whose hardware address never
/// resolves here; the rebinding broadcast still leaves at T2, and a
/// second server's DHCPACK extends the lease. While the only work waits
/// for the link, the client asks for no poll before the link's own wake.
#[test]
fn rebinding_leaves_while_the_renewal_waits_for_the_server_address() {
    let mut device = QueueDevice::new(Medium::Ethernet);
    let mut cfg = Config::new(HardwareAddress::Ethernet(CLIENT_MAC));
    cfg.random_seed = 0xfeed_cafe;
    let mut iface = Interface::new(cfg, &mut device, Instant::ZERO);
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut sockets = SocketSet::new(&mut storage[..]);
    let handle = sockets.add(DhcpSocket::new());
    let _ = sockets.get_mut::<DhcpSocket<'_>>(handle).poll();

    let _ = iface.poll_egress(Instant::ZERO, &mut device, &mut sockets);
    let t0 = iface
        .poll_at(Instant::ZERO, &sockets)
        .expect("startup timer");
    let _ = iface.poll_egress(t0, &mut device, &mut sockets);
    let disc = device.tx.pop_front().expect("DHCPDISCOVER frame");
    let (_, _, _, _, payload) = parse_eth_udp_v4(&disc);
    let xid = u32::from_be_bytes([payload[4], payload[5], payload[6], payload[7]]);
    for kind in [2, 5] {
        device.rx.push_back(build_eth_udp_v4(
            SERVER_MAC,
            EthernetAddress::BROADCAST.0,
            SERVER_IP,
            Ipv4Address::BROADCAST,
            DHCP_SERVER_PORT,
            DHCP_CLIENT_PORT,
            &build_dhcp_reply(kind, xid, CLIENT_IP, 600),
        ));
        let _ = iface.poll(t0, &mut device, &mut sockets);
        device.tx.clear();
    }
    assert!(matches!(
        sockets.get_mut::<DhcpSocket<'_>>(handle).poll(),
        Some(DhcpEvent::Configured(_))
    ));
    iface.update_ip_addrs(|a| {
        a.push(Ipv4Cidr::new(CLIENT_IP, 24).into()).unwrap();
    });

    // From wake to wake, leaving every ARP request unanswered, until a
    // DHCPREQUEST goes to the broadcast address.
    let mut t = t0;
    let mut arp_asked = false;
    let mut rebind = None;
    for _ in 0..2000 {
        let next = iface.poll_at(t, &sockets).expect("a wake");
        let _ = iface.poll(next, &mut device, &mut sockets);
        let mut sent = false;
        while let Some(frame) = device.tx.pop_front() {
            sent = true;
            if frame[12..14] == [0x08, 0x06] {
                assert_eq!(&frame[38..42], &SERVER_IP.octets());
                arp_asked = true;
                continue;
            }
            let (_, dst, _, _, payload) = parse_eth_udp_v4(&frame);
            let m = dhcp::decode(payload).expect("a DHCP message");
            assert_eq!(m.kind, dhcp::MessageType::Request);
            if dst == Ipv4Address::BROADCAST {
                rebind = Some(u32::from_be_bytes([
                    payload[4], payload[5], payload[6], payload[7],
                ]));
            }
        }
        if rebind.is_some() {
            t = next;
            break;
        }
        assert!(
            sent || next > t,
            "a poll at {next} sent nothing and the next wake is the same instant"
        );
        t = next;
    }
    assert!(arp_asked, "the renewal asked for the server's address");
    let rebind_xid = rebind.expect("the rebinding DHCPREQUEST was broadcast");
    assert!(
        t >= t0 + fictionet_net::time::Duration::from_secs(525),
        "at T2 (0.875 of 600 s), not before: {t}"
    );

    device.rx.push_back(build_eth_udp_v4(
        SERVER2_MAC,
        EthernetAddress::BROADCAST.0,
        SERVER2_IP,
        Ipv4Address::BROADCAST,
        DHCP_SERVER_PORT,
        DHCP_CLIENT_PORT,
        &build_dhcp_reply_from(SERVER2_IP, 5, rebind_xid, CLIENT_IP, 600),
    ));
    let _ = iface.poll(t, &mut device, &mut sockets);
    match sockets.get_mut::<DhcpSocket<'_>>(handle).poll() {
        Some(DhcpEvent::Configured(c)) => {
            assert_eq!(c.server.identifier, SERVER2_IP, "the second server's lease");
        }
        other => panic!("the lease extended by the second server, got {other:?}"),
    }
}
