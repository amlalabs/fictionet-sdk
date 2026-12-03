//! The stack's DHCP client socket on an Ethernet link: what it sends and
//! what it takes, frame by frame.
#![cfg(feature = "socket-dhcpv4")]
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod support;

use std::collections::VecDeque;

use fictionet_engine_dhcp::Phase;
use fictionet_net::iface::{Config, Interface, SocketHandle, SocketSet, SocketStorage};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use fictionet_net::socket::dhcpv4::{
    DHCP_CLIENT_PORT, DHCP_SERVER_PORT, DhcpOption, Event as DhcpEvent, Socket as DhcpSocket,
};
use fictionet_net::time::Instant;
use fictionet_net::wire::{EthernetAddress, HardwareAddress, Ipv4Address, Ipv4Cidr};
use fictionet_proto_dhcp::dhcp;

const CLIENT_MAC: EthernetAddress = EthernetAddress([0x02, 0x00, 0x00, 0x00, 0x00, 0x10]);
const SERVER_MAC: [u8; 6] = [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee];
const OTHER_MAC: [u8; 6] = [0x02, 0x11, 0x22, 0x33, 0x44, 0x55];
const SERVER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 1);
const CLIENT_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 50);
const ROUTER_IP: Ipv4Address = Ipv4Address::new(192, 0, 2, 254);
const BCAST_MAC: [u8; 6] = [0xff; 6];

struct QueueDevice {
    rx: VecDeque<Vec<u8>>,
    tx: VecDeque<Vec<u8>>,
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
        caps.medium = Medium::Ethernet;
        caps.max_transmission_unit = 1514;
        caps
    }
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

fn frame(dst_mac: [u8; 6], src_ip: Ipv4Address, dst_ip: Ipv4Address, payload: &[u8]) -> Vec<u8> {
    let udp_len = (8 + payload.len()) as u16;
    let ip_len = 20 + udp_len;
    let mut frame = vec![0u8; 14 + ip_len as usize];
    frame[0..6].copy_from_slice(&dst_mac);
    frame[6..12].copy_from_slice(&SERVER_MAC);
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
    udp[0..2].copy_from_slice(&DHCP_SERVER_PORT.to_be_bytes());
    udp[2..4].copy_from_slice(&DHCP_CLIENT_PORT.to_be_bytes());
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

fn bcast(payload: &[u8]) -> Vec<u8> {
    frame(BCAST_MAC, SERVER_IP, Ipv4Address::BROADCAST, payload)
}

/// A server reply with the given options (in order) after 53.
fn reply(kind: u8, xid: u32, yiaddr: Ipv4Address, options: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let mut buf = vec![0u8; 240];
    buf[0] = 2;
    buf[1] = 1;
    buf[2] = 6;
    buf[4..8].copy_from_slice(&xid.to_be_bytes());
    buf[16..20].copy_from_slice(&yiaddr.octets());
    buf[28..34].copy_from_slice(&CLIENT_MAC.0);
    buf[236..240].copy_from_slice(&[99, 130, 83, 99]);
    buf.extend_from_slice(&[53, 1, kind]);
    for (code, value) in options {
        buf.push(*code);
        buf.push(value.len() as u8);
        buf.extend_from_slice(value);
    }
    buf.push(255);
    if buf.len() < 300 {
        buf.resize(300, 0);
    }
    buf
}

fn standard(lease: u32) -> Vec<(u8, Vec<u8>)> {
    vec![
        (54, SERVER_IP.octets().to_vec()),
        (51, lease.to_be_bytes().to_vec()),
        (1, vec![255, 255, 255, 0]),
        (3, ROUTER_IP.octets().to_vec()),
        (6, vec![1, 1, 1, 1]),
    ]
}

fn parse(frame: &[u8]) -> ([u8; 6], Ipv4Address, Ipv4Address, Vec<u8>) {
    let mut mac = [0u8; 6];
    mac.copy_from_slice(&frame[0..6]);
    let ip = &frame[14..];
    let ihl = usize::from(ip[0] & 0x0f) * 4;
    let total = usize::from(u16::from_be_bytes([ip[2], ip[3]]));
    let src = Ipv4Address::new(ip[12], ip[13], ip[14], ip[15]);
    let dst = Ipv4Address::new(ip[16], ip[17], ip[18], ip[19]);
    let udp = &ip[ihl..total];
    let ulen = usize::from(u16::from_be_bytes([udp[4], udp[5]]));
    (mac, src, dst, udp[8..ulen].to_vec())
}

fn xid_of(payload: &[u8]) -> u32 {
    u32::from_be_bytes([payload[4], payload[5], payload[6], payload[7]])
}

struct Rig<'a> {
    iface: Interface,
    device: QueueDevice,
    sockets: SocketSet<'a>,
    handle: SocketHandle,
    now: Instant,
}

impl<'a> Rig<'a> {
    fn new(storage: &'a mut [SocketStorage<'a>], sock: DhcpSocket<'a>, seed: u64) -> Self {
        let mut device = QueueDevice {
            rx: VecDeque::new(),
            tx: VecDeque::new(),
        };
        let mut cfg = Config::new(HardwareAddress::Ethernet(CLIENT_MAC));
        support::seed_sources(&mut cfg, seed);
        let iface = Interface::new(cfg, &mut device, Instant::ZERO);
        let mut sockets = SocketSet::new(storage);
        let handle = sockets.add(sock);
        Rig {
            iface,
            device,
            sockets,
            handle,
            now: Instant::ZERO,
        }
    }

    fn sock(&mut self) -> &mut DhcpSocket<'a> {
        self.sockets.get_mut::<DhcpSocket<'a>>(self.handle)
    }

    fn poll(&mut self) {
        let _ = self
            .iface
            .poll(self.now, &mut self.device, &mut self.sockets);
    }

    /// Runs to the next wake and returns the frames sent.
    fn next(&mut self) -> Vec<Vec<u8>> {
        self.poll();
        if let Some(at) = self.iface.poll_at(self.now, &self.sockets)
            && at > self.now
        {
            self.now = at;
        }
        self.poll();
        self.device.tx.drain(..).collect()
    }

    /// Runs from wake to wake until something is sent, and returns it.
    fn next_sent(&mut self) -> Vec<Vec<u8>> {
        for _ in 0..8 {
            let sent = self.next();
            if !sent.is_empty() {
                return sent;
            }
        }
        panic!("nothing sent");
    }

    fn deliver(&mut self, f: Vec<u8>) {
        self.device.rx.push_back(f);
        self.poll();
    }

    /// Runs to the DHCPDISCOVER, returns its xid.
    fn discover(&mut self) -> u32 {
        for _ in 0..4 {
            let sent = self.next();
            if let Some(f) = sent.first() {
                let (_, _, _, p) = parse(f);
                return xid_of(&p);
            }
        }
        panic!("no DHCPDISCOVER");
    }

    /// DISCOVER, OFFER, REQUEST, ACK with `ack_options` and the ACK sent as `ack_frame`.
    fn bind_with(
        &mut self,
        yiaddr: Ipv4Address,
        ack_options: &[(u8, Vec<u8>)],
        ack_frame: impl FnOnce(Vec<u8>) -> Vec<u8>,
    ) -> u32 {
        let xid = self.discover();
        self.deliver(bcast(&reply(2, xid, yiaddr, &standard(600))));
        let sent = self.next();
        assert!(!sent.is_empty(), "no DHCPREQUEST");
        let ack = reply(5, xid, yiaddr, ack_options);
        self.deliver(ack_frame(ack));
        xid
    }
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

/// The address an ARP request asks for, when `f` is one.
fn arp_target(f: &[u8]) -> Option<Ipv4Address> {
    if (f.len() >= 42) & (f[12..14] == [0x08, 0x06]) & (f[20..22] == [0, 1]) {
        Some(Ipv4Address::new(f[38], f[39], f[40], f[41]))
    } else {
        None
    }
}

/// The first configuration the socket reports.
fn configured(rig: &mut Rig<'_>) -> fictionet_net::socket::dhcpv4::Config<'static> {
    for _ in 0..3 {
        if let Some(DhcpEvent::Configured(c)) = rig.sock().poll() {
            return fictionet_net::socket::dhcpv4::Config {
                server: c.server,
                address: c.address,
                router: c.router,
                dns_servers: c.dns_servers,
                packet: None,
            };
        }
    }
    panic!("not configured");
}

#[test]
fn renew_and_release_go_to_the_servers_hardware_address() {
    // RFC 2131 section 4.4.5: "At time T1 the client moves to RENEWING state
    // and sends (via unicast) a DHCPREQUEST message to the server"; RFC 1122
    // section 3.3.6: "When a host sends a datagram to a link-layer broadcast
    // address, the IP destination address MUST be a legal IP broadcast or IP
    // multicast address."
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    rig.bind_with(CLIENT_IP, &standard(600), |a| bcast(&a));
    assert_eq!(rig.sock().phase(), Some(Phase::Bound));
    rig.iface.update_ip_addrs(|a| {
        a.push(Ipv4Cidr::new(CLIENT_IP, 24).into()).unwrap();
    });
    let sent = rig.next_sent();
    assert_eq!(arp_target(&sent[0]), Some(SERVER_IP));
    rig.deliver(arp_reply(&sent[0], SERVER_MAC, SERVER_IP));
    let renew = rig.next_sent();
    let (mac, src, dst, p) = parse(&renew[0]);
    assert_eq!(dhcp::decode(&p).unwrap().kind, dhcp::MessageType::Request);
    assert_eq!((mac, src, dst), (SERVER_MAC, CLIENT_IP, SERVER_IP));
    rig.sock().release();
    let rel = rig.next_sent();
    let (rmac, rsrc, rdst, rp) = parse(&rel[0]);
    assert_eq!(dhcp::decode(&rp).unwrap().kind, dhcp::MessageType::Release);
    assert_eq!((rmac, rsrc, rdst), (SERVER_MAC, CLIENT_IP, SERVER_IP));
}

#[test]
fn a_renewal_to_an_off_link_server_goes_to_the_router() {
    // With the server reached through a relay agent, its 'server
    // identifier' is off the client's link: the unicast renewal is routed
    // (RFC 1122 section 3.3.1), in a frame to the router.
    let remote = Ipv4Address::new(198, 51, 100, 1);
    let router_mac = [0x02, 0x99, 0, 0, 0, 0x01];
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    let mut opts = standard(600);
    opts[0] = (54, remote.octets().to_vec());
    let xid = rig.discover();
    rig.deliver(bcast(&reply(2, xid, CLIENT_IP, &opts)));
    let _ = rig.next();
    rig.deliver(bcast(&reply(5, xid, CLIENT_IP, &opts)));
    assert_eq!(rig.sock().phase(), Some(Phase::Bound));
    rig.iface.update_ip_addrs(|a| {
        a.push(Ipv4Cidr::new(CLIENT_IP, 24).into()).unwrap();
    });
    rig.iface
        .routes_mut()
        .add_default_ipv4_route(ROUTER_IP)
        .unwrap();
    let sent = rig.next_sent();
    assert_eq!(arp_target(&sent[0]), Some(ROUTER_IP));
    rig.deliver(arp_reply(&sent[0], router_mac, ROUTER_IP));
    let renew = rig.next_sent();
    let (mac, src, dst, _) = parse(&renew[0]);
    assert_eq!((mac, src, dst), (router_mac, CLIENT_IP, remote));
}

#[test]
fn an_ack_with_a_bad_checksum_is_not_taken() {
    // RFC 1122 section 3.2.1.2: "A host MUST verify the IP header checksum
    // on every received datagram and silently discard every datagram that
    // has a bad checksum"; section 4.1.3.4: "If a UDP datagram is received
    // with a checksum that is non-zero and invalid, UDP MUST silently
    // discard the datagram."
    for at in [40, 24] {
        let mut storage = [SocketStorage::EMPTY; 2];
        let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
        rig.bind_with(CLIENT_IP, &standard(600), |a| {
            let mut f = bcast(&a);
            f[at] ^= 0x5a;
            f
        });
        assert_ne!(rig.sock().phase(), Some(Phase::Bound), "octet {at}");
    }
    // A datagram with no UDP checksum (0) is taken.
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    rig.bind_with(CLIENT_IP, &standard(600), |a| {
        let mut f = bcast(&a);
        f[40] = 0;
        f[41] = 0;
        f
    });
    assert_eq!(rig.sock().phase(), Some(Phase::Bound));
}

#[test]
fn an_ack_for_another_host_is_not_taken() {
    // A frame to another hardware address, or a link-layer broadcast that
    // carries a unicast IP address (RFC 1122 section 3.3.6: "A host SHOULD
    // silently discard a datagram that is received via a link-layer
    // broadcast (see Section 2.4) but does not specify an IP multicast or
    // broadcast destination address").
    let other = Ipv4Address::new(192, 0, 2, 99);
    for (mac, ip) in [(OTHER_MAC, other), (BCAST_MAC, other)] {
        let mut storage = [SocketStorage::EMPTY; 2];
        let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
        rig.bind_with(CLIENT_IP, &standard(600), |a| frame(mac, SERVER_IP, ip, &a));
        assert_ne!(rig.sock().phase(), Some(Phase::Bound));
    }
    // A reply to this host's hardware address and its new address is.
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    rig.bind_with(CLIENT_IP, &standard(600), |a| {
        frame(CLIENT_MAC.0, SERVER_IP, CLIENT_IP, &a)
    });
    assert_eq!(rig.sock().phase(), Some(Phase::Bound));
}

#[test]
fn with_no_subnet_mask_the_address_takes_its_class_mask() {
    // RFC 1122 section 3.2.2.9: with no mask a host will "use an
    // unsubnetted mask"; the engine judged the address under it.
    let yiaddr = Ipv4Address::new(172, 16, 1, 0);
    let opts = vec![
        (54, SERVER_IP.octets().to_vec()),
        (51, 600u32.to_be_bytes().to_vec()),
    ];
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    rig.bind_with(yiaddr, &opts, |a| bcast(&a));
    assert_eq!(configured(&mut rig).address, Ipv4Cidr::new(yiaddr, 16));
}

#[test]
fn the_server_address_is_the_one_that_acknowledged() {
    // `ServerInfo.address`, the destination of the client's datagrams to
    // the server, is not taken from a datagram the engine dropped.
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut sock = DhcpSocket::new();
    sock.set_auto_probe(false);
    let mut rig = Rig::new(&mut storage[..], sock, 0xfeed_cafe);
    let xid = rig.bind_with(CLIENT_IP, &standard(600), |a| bcast(&a));
    let stray = Ipv4Address::new(198, 51, 100, 7);
    let other = reply(2, xid ^ 1, CLIENT_IP, &standard(600));
    rig.deliver(frame(BCAST_MAC, stray, Ipv4Address::BROADCAST, &other));
    rig.sock().report_probe(CLIENT_IP, false);
    assert_eq!(configured(&mut rig).server.address, SERVER_IP);
}

#[test]
fn a_long_dns_server_list_keeps_its_first_servers() {
    // RFC 2132 section 3.8: option 6 is "a list of DNS name servers", of
    // any length that is a multiple of 4.
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    let mut opts = standard(600);
    opts.retain(|(c, _)| *c != 6);
    let mut dns = Vec::new();
    for i in 1..=17u8 {
        dns.extend_from_slice(&[10, 0, 0, i]);
    }
    opts.push((6, dns));
    rig.bind_with(CLIENT_IP, &opts, |a| bcast(&a));
    let servers = configured(&mut rig).dns_servers;
    assert_eq!(
        servers.as_slice(),
        &[
            Ipv4Address::new(10, 0, 0, 1),
            Ipv4Address::new(10, 0, 0, 2),
            Ipv4Address::new(10, 0, 0, 3)
        ]
    );
}

#[test]
fn an_outgoing_option_too_long_is_left_out() {
    // RFC 3396: instances of an option "are concatenated together to form a
    // single option prior to processing", so a part sent alone would be
    // read as the whole value.
    let value: Vec<u8> = (0..400u32).map(|i| b'a' + (i % 26) as u8).collect();
    let opts = [DhcpOption {
        kind: 77,
        data: &value,
    }];
    let mut sock = DhcpSocket::new();
    sock.set_outgoing_options(&opts);
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], sock, 0xfeed_cafe);
    let mut payload = None;
    for _ in 0..4 {
        let sent = rig.next();
        if let Some(f) = sent.first() {
            payload = Some(parse(f).3);
            break;
        }
    }
    let p = payload.expect("DISCOVER");
    let m = dhcp::decode(&p).expect("decodes");
    assert_eq!(m.kind, dhcp::MessageType::Discover);
    let mut out = vec![0u8; 2000];
    assert_eq!(
        dhcp::option(&p, m.overload, 77, &mut out),
        dhcp::Value::Absent
    );
}

#[test]
fn decline_and_release_carry_no_outgoing_options() {
    // RFC 2131 section 4.4.1, Table 5: in DHCPDECLINE and DHCPRELEASE,
    // "All others" options are "MUST NOT"; the caller's outgoing options
    // (here a host name, option 12) go only in DHCPDISCOVER, DHCPREQUEST
    // and DHCPINFORM, where they are "MAY".
    let host_name = b"fictionet-host";
    let opts = [DhcpOption {
        kind: 12,
        data: host_name,
    }];
    let has_host_name = |p: &[u8]| {
        let m = dhcp::decode(p).expect("decodes");
        let mut out = vec![0u8; 2000];
        (
            m.kind,
            dhcp::option(p, m.overload, 12, &mut out) != dhcp::Value::Absent,
        )
    };

    // DHCPDECLINE after the address check finds the address in use.
    let mut sock = DhcpSocket::new();
    sock.set_outgoing_options(&opts);
    sock.set_auto_probe(false);
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], sock, 0xfeed_cafe);
    rig.bind_with(CLIENT_IP, &standard(600), |a| bcast(&a));
    assert_eq!(rig.sock().pending_probe(), Some(CLIENT_IP));
    rig.sock().report_probe(CLIENT_IP, true);
    let decline = rig.next_sent();
    let (_, _, _, p) = parse(&decline[0]);
    assert_eq!(has_host_name(&p), (dhcp::MessageType::Decline, false));

    // DHCPRELEASE of a bound lease; the renewal before it carries the name.
    let mut sock = DhcpSocket::new();
    sock.set_outgoing_options(&opts);
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], sock, 0xfeed_cafe);
    rig.bind_with(CLIENT_IP, &standard(600), |a| bcast(&a));
    rig.iface.update_ip_addrs(|a| {
        a.push(Ipv4Cidr::new(CLIENT_IP, 24).into()).unwrap();
    });
    let sent = rig.next_sent();
    rig.deliver(arp_reply(&sent[0], SERVER_MAC, SERVER_IP));
    let renew = rig.next_sent();
    let (_, _, _, p) = parse(&renew[0]);
    assert_eq!(has_host_name(&p), (dhcp::MessageType::Request, true));
    rig.sock().release();
    let rel = rig.next_sent();
    let (_, _, _, p) = parse(&rel[0]);
    assert_eq!(has_host_name(&p), (dhcp::MessageType::Release, false));
}

#[test]
fn dns_servers_that_are_not_unicast_are_left_out() {
    // A DNS server address is a query's destination; 0.0.0.0, the limited
    // broadcast address and multicast addresses are not unicast host
    // addresses (RFC 1122 section 3.2.1.3: { 0, 0 } "MUST NOT be sent,
    // except as a source address"). smoltcp 0.14 keeps only unicast
    // servers (some routers send 0.0.0.0 as an unset second server).
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    let mut opts = standard(600);
    opts.retain(|(c, _)| *c != 6);
    opts.push((
        6,
        vec![
            1, 1, 1, 1, 0, 0, 0, 0, 255, 255, 255, 255, 224, 0, 0, 1, 8, 8, 8, 8,
        ],
    ));
    rig.bind_with(CLIENT_IP, &opts, |a| bcast(&a));
    let servers = configured(&mut rig).dns_servers;
    assert_eq!(
        servers.as_slice(),
        &[Ipv4Address::new(1, 1, 1, 1), Ipv4Address::new(8, 8, 8, 8)]
    );
}

#[test]
fn a_reset_client_starts_with_a_new_xid() {
    // RFC 2131 section 4.1: "a client may choose a different, random
    // initial 'xid' each time the client is rebooted"; the 'xid' "is used
    // by the client to match incoming DHCP messages with pending
    // requests". After `reset` (smoltcp's restart, as on a link change) a
    // late DHCPOFFER of the exchange before it answers no pending request.
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    let old = rig.discover();
    rig.sock().reset();
    let new = rig.discover();
    assert_ne!(old, new, "the restarted client reused its first 'xid'");
    rig.deliver(bcast(&reply(2, old, CLIENT_IP, &standard(600))));
    assert_eq!(rig.sock().phase(), Some(Phase::Selecting));
}

/// `frame` with the destination port set to `port` (checksum fixed).
fn to_port(mut f: Vec<u8>, port: u16) -> Vec<u8> {
    let ip = &mut f[14..];
    let src = Ipv4Address::new(ip[12], ip[13], ip[14], ip[15]);
    let dst = Ipv4Address::new(ip[16], ip[17], ip[18], ip[19]);
    let udp = &mut ip[20..];
    udp[2..4].copy_from_slice(&port.to_be_bytes());
    udp[6..8].copy_from_slice(&[0, 0]);
    let mut pseudo = [0u8; 12];
    pseudo[0..4].copy_from_slice(&src.octets());
    pseudo[4..8].copy_from_slice(&dst.octets());
    pseudo[9] = 17;
    pseudo[10..12].copy_from_slice(&(udp.len() as u16).to_be_bytes());
    let mut c = checksum(internet_sum(internet_sum(0, &pseudo), udp));
    if c == 0 {
        c = 0xffff;
    }
    udp[6..8].copy_from_slice(&c.to_be_bytes());
    f
}

/// RFC 2131 section 4.1: a server that does not broadcast "unicasts
/// DHCPOFFER and DHCPACK messages to the client's hardware address and
/// 'yiaddr' address". While the client acquires its address, its binding
/// takes such a unicast OFFER and ACK in a frame to its own hardware
/// address, and the DISCOVER and REQUEST go from 0.0.0.0 to the limited
/// broadcast address.
#[test]
fn a_unicast_offer_and_ack_to_the_clients_hardware_address_are_taken() {
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    let xid = {
        let sent = rig.next_sent();
        let (mac, src, dst, p) = parse(&sent[0]);
        assert_eq!(
            (mac, src, dst),
            (BCAST_MAC, Ipv4Address::UNSPECIFIED, Ipv4Address::BROADCAST)
        );
        xid_of(&p)
    };
    rig.deliver(frame(
        CLIENT_MAC.0,
        SERVER_IP,
        CLIENT_IP,
        &reply(2, xid, CLIENT_IP, &standard(600)),
    ));
    let sent = rig.next();
    let (mac, src, dst, p) = parse(&sent[0]);
    assert_eq!(
        (mac, src, dst),
        (BCAST_MAC, Ipv4Address::UNSPECIFIED, Ipv4Address::BROADCAST)
    );
    assert_eq!(dhcp::decode(&p).unwrap().kind, dhcp::MessageType::Request);
    rig.deliver(frame(
        CLIENT_MAC.0,
        SERVER_IP,
        CLIENT_IP,
        &reply(5, xid, CLIENT_IP, &standard(600)),
    ));
    assert_eq!(rig.sock().phase(), Some(Phase::Bound));
}

/// A unicast for the acquisition reaches the client's binding alone: one
/// to another port, or once the client holds its lease (the acquisition
/// over, the address not yet on the interface), is dropped, and no ICMP
/// error answers it (RFC 1122 section 3.2.1.3: "A host MUST silently
/// discard an incoming datagram that is not destined for the host").
#[test]
fn a_unicast_for_another_port_or_after_the_acquisition_is_dropped_silently() {
    let mut storage = [SocketStorage::EMPTY; 2];
    let mut rig = Rig::new(&mut storage[..], DhcpSocket::new(), 0xfeed_cafe);
    let xid = rig.discover();
    let offer = frame(
        CLIENT_MAC.0,
        SERVER_IP,
        CLIENT_IP,
        &reply(2, xid, CLIENT_IP, &standard(600)),
    );
    rig.deliver(to_port(offer.clone(), DHCP_CLIENT_PORT + 1));
    assert_eq!(rig.sock().phase(), Some(Phase::Selecting));
    assert!(rig.device.tx.is_empty(), "no ICMP error");
    rig.bind_with(CLIENT_IP, &standard(600), |a| bcast(&a));
    assert_eq!(rig.sock().phase(), Some(Phase::Bound));
    rig.device.tx.clear();
    // The same unicast now: not the host's address, and nothing acquires.
    let late = frame(
        CLIENT_MAC.0,
        SERVER_IP,
        CLIENT_IP,
        &reply(5, xid, CLIENT_IP, &standard(900)),
    );
    rig.deliver(late);
    assert!(rig.device.tx.is_empty(), "no ICMP error");
    assert_eq!(rig.sock().phase(), Some(Phase::Bound));
}
