//! A datagram to one of the host's own addresses is delivered to the host
//! itself and is not put on the link, as Linux does: its `local` table
//! (`ip route show table local`) holds every address of the host, and an
//! output route of type `RTN_LOCAL` goes out on the loopback device
//! (`net/ipv4/route.c`, `ip_route_output_key_hash_rcu`; IPv6 likewise,
//! `net/ipv6/route.c`, `ip6_rt_init_dst`), so the datagram arrives however
//! the outside link behaves, and the host never ARPs or solicits a
//! neighbour for an address it holds.
//!
//! Likewise, an IPv6 packet from the link naming one of the host's own
//! addresses as its source earns no reply, error, or Neighbor Solicitation
//! on the link (RFC 4861 section 7.2.2 resolves only a neighbor).
//!
//! The device here never brings a frame back, as a real link does not, so
//! only the host can deliver the datagram.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use core::net::Ipv6Addr;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_interface_datagrams::{IcmpMessage, SendRefusal};
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::State;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::UdpError;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::{Duration, Instant};
use fictionet_net::{Net, OwnedNet, Route, UdpMetadata};

const TCP_DEFAULT: TcpBuffers = TcpBuffers::new();
const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
const TCP_32768: TcpBuffers = TcpBuffers::new().receive_bytes(32768).send_bytes(32768);
const UDP_128_8192: UdpBuffers = UdpBuffers::new().datagrams(128).bytes(8192);
const UDP_16_4096: UdpBuffers = UdpBuffers::new().datagrams(16).bytes(4096);
const UDP_4_2048: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(2048);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(4096);

/// A link that keeps the frames sent and delivers only frames explicitly
/// injected into `rx`.
pub(super) struct Link {
    pub(super) medium: Medium,
    pub(super) rx: VecDeque<Vec<u8>>,
    pub(super) frame: Vec<u8>,
    pub(super) sent: Vec<Vec<u8>>,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.rx.front().map(Vec::as_slice)
    }
    fn release(&mut self) {
        let _ = self.rx.pop_front();
    }
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: self.medium,
            max_transmission_unit: match self.medium {
                Medium::Ethernet => 1514,
                Medium::Ip => 1500,
            },
            ..DeviceCapabilities::default()
        }
    }
}

pub(super) const HOST_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
pub(super) const OWN4: [u8; 4] = [10, 0, 0, 1];
pub(super) const OWN6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];

pub(super) fn own(v6: bool) -> Address {
    if v6 {
        Address::from(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 1))
    } else {
        Address::V4([10, 0, 0, 1])
    }
}

/// A host on `medium` holding 10.0.0.1/24 and fd00::1/64, polled for 3 s
/// so its IPv6 address is past Duplicate Address Detection; the frames of
/// those 3 s are cleared.
fn host(medium: Medium, link: &mut Link, now: &mut i64) -> OwnedNet {
    let hardware = match medium {
        Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
        Medium::Ip => HardwareAddress::Ip,
    };
    let mut net = Net::builder(hardware, super::secrets_of(1, 1))
        .tcp_capacity(3)
        .udp_capacity(2)
        .build(link, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(own(false), 24).unwrap(),
        Cidr::new(own(true), 64).unwrap(),
    ])
    .unwrap();
    run(&mut net, link, now, 3000);
    link.sent.clear();
    net
}

fn run(net: &mut OwnedNet, link: &mut Link, now: &mut i64, ms: usize) {
    for _ in 0..ms {
        net.poll(Instant::from_millis(*now), link);
        *now += 1;
    }
}

pub(super) fn sum(mut s: u32, octets: &[u8]) -> u32 {
    for b in octets.chunks(2) {
        s += u32::from(b[0]) << 8 | u32::from(*b.get(1).unwrap_or(&0));
    }
    s
}

pub(super) fn fold(mut s: u32) -> u16 {
    while s > 0xffff {
        s = (s & 0xffff) + (s >> 16);
    }
    !(s as u16)
}

pub(super) fn v6_packet(
    src: [u8; 16],
    dst: [u8; 16],
    next: u8,
    body: &[u8],
    checksum_at: Option<usize>,
) -> Vec<u8> {
    let mut b = body.to_vec();
    if let Some(at) = checksum_at {
        let len = b.len() as u32;
        let mut pseudo = [src, dst].concat();
        pseudo.extend(len.to_be_bytes());
        pseudo.extend([0, 0, 0, next]);
        let s = fold(sum(sum(0, &pseudo), &b));
        b[at..at + 2].copy_from_slice(&s.to_be_bytes());
    }
    let mut p = vec![0x60, 0, 0, 0];
    p.extend((b.len() as u16).to_be_bytes());
    p.extend([next, 64]);
    p.extend(src);
    p.extend(dst);
    p.extend(b);
    p
}

pub(super) fn frame_v6(medium: Medium, ip6: Vec<u8>) -> Vec<u8> {
    match medium {
        Medium::Ip => ip6,
        Medium::Ethernet => {
            let mut f = Vec::with_capacity(14 + ip6.len());
            f.extend_from_slice(&HOST_MAC);
            f.extend_from_slice(&PEER_MAC);
            f.extend_from_slice(&[0x86, 0xdd]);
            f.extend_from_slice(&ip6);
            if f.len() < 60 {
                f.resize(60, 0);
            }
            f
        }
    }
}

/// Each frame sent, named by its link type and, for IP, its protocol and
/// destination.
fn frames(medium: Medium, sent: &[Vec<u8>]) -> Vec<String> {
    let mut named = Vec::new();
    for frame in sent {
        let ip = match medium {
            Medium::Ethernet => {
                let kind = u16::from_be_bytes([frame[12], frame[13]]);
                if kind == 0x0806 {
                    named.push(format!("ARP for {:?}", frame.get(38..42)));
                    continue;
                }
                &frame[14..]
            }
            Medium::Ip => &frame[..],
        };
        match ip.first().map(|b| b >> 4) {
            Some(4) => named.push(format!("IPv4 protocol {} to {:?}", ip[9], ip.get(16..20))),
            Some(6) => named.push(format!(
                "IPv6 next header {} type {:?} to {:?}",
                ip[6],
                ip.get(40),
                ip.get(24..40)
            )),
            _ => named.push(format!("{} octets", frame.len())),
        }
    }
    named
}

/// The frames sent that carry a packet to one of the host's own
/// addresses, or ask the link for one (an ARP request or a Neighbor
/// Solicitation naming it as its target).
fn asking_for_own(medium: Medium, sent: &[Vec<u8>]) -> Vec<String> {
    let mut found = Vec::new();
    for frame in sent {
        let ip = match medium {
            Medium::Ethernet => {
                let kind = u16::from_be_bytes([frame[12], frame[13]]);
                if kind == 0x0806 {
                    if frame.get(38..42) == Some(&OWN4[..]) {
                        found.push("ARP request for the host's own address".to_string());
                    }
                    continue;
                }
                &frame[14..]
            }
            Medium::Ip => &frame[..],
        };
        match ip.first().map(|b| b >> 4) {
            Some(4) if ip.get(16..20) == Some(&OWN4[..]) => {
                found.push(format!("IPv4 packet to 10.0.0.1, protocol {}", ip[9]));
            }
            Some(6) if ip.get(24..40) == Some(&OWN6[..]) => {
                found.push(format!("IPv6 packet to fd00::1, next header {}", ip[6]));
            }
            Some(6)
                if ip.get(6) == Some(&58)
                    && ip.get(40) == Some(&135)
                    && ip.get(48..64) == Some(&OWN6[..]) =>
            {
                found.push("Neighbor Solicitation for fd00::1".to_string());
            }
            _ => {}
        }
    }
    found
}

/// A UDP datagram from one socket of the host to another at one of the
/// host's own addresses, IPv4 and IPv6, on a bare IP link and on
/// Ethernet: the second socket reads it, from the host's address and the
/// first socket's port; the sender reads no error; no frame carries it or
/// asks the link for the address.
#[test]
fn a_udp_datagram_to_the_hosts_own_address_is_delivered_to_the_host() {
    let mut wrong = Vec::new();
    for medium in [Medium::Ip, Medium::Ethernet] {
        for v6 in [false, true] {
            let mut link = Link {
                medium,
                rx: VecDeque::new(),
                frame: Vec::new(),
                sent: Vec::new(),
            };
            let mut now = 0;
            let mut net = host(medium, &mut link, &mut now);
            let a = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
            let b = net.bind_udp(4001, UDP, UdpOptions::new()).unwrap();
            let to = Endpoint::new(own(v6), 4001);
            let sent = net.udp_mut(&a).send_to_with(4, to, |room| {
                room.copy_from_slice(b"self");
                Some(())
            });
            run(&mut net, &mut link, &mut now, 2000);
            let read = net
                .udp_mut(&b)
                .recv_from_with(|data, from| (data.to_vec(), from.endpoint()));
            let error = net.udp_mut(&a).take_error().unwrap();
            let asked = asking_for_own(medium, &link.sent);
            let expected = Ok((b"self".to_vec(), Endpoint::new(own(v6), 4000)));
            if sent != Ok(Some(())) || read != expected || error.is_some() || !asked.is_empty() {
                wrong.push(format!(
                    "{medium:?} to {to}: send {sent:?}; port 4001 reads {read:?}; \
                     sender's error {error:?}; on the link {asked:?}"
                ));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "datagrams to the host's own address not delivered to the host, or put on the link:\n{}",
        wrong.join("\n")
    );
}

/// A TCP connect to a listener at one of the host's own addresses,
/// IPv4 and IPv6, on a bare IP link and on Ethernet: the connection is
/// ESTABLISHED within 2 s, the listener accepts it, and five octets sent
/// arrive; no frame carries it or asks the link for the address.
#[test]
fn a_tcp_connect_to_the_hosts_own_address_is_established() {
    let mut wrong = Vec::new();
    for medium in [Medium::Ip, Medium::Ethernet] {
        for v6 in [false, true] {
            let mut link = Link {
                medium,
                rx: VecDeque::new(),
                frame: Vec::new(),
                sent: Vec::new(),
            };
            let mut now = 0;
            let mut net = host(medium, &mut link, &mut now);
            let mut listener = net.listen(7, 1, TCP, TcpOptions::new()).unwrap();
            let to = Endpoint::new(own(v6), 7);
            let client = net
                .connect(to, LocalPort::Any, TCP, TcpOptions::new())
                .unwrap();
            let mut server = None;
            for _ in 0..2000 {
                run(&mut net, &mut link, &mut now, 1);
                if server.is_none() {
                    server = net.accept(&mut listener).unwrap();
                }
            }
            let state = net.tcp(&client).status().unwrap().state;
            let sent = net.tcp_mut(&client).send_with(|room| {
                let n = room.len().min(5);
                room[..n].copy_from_slice(&b"hello"[..n]);
                (n, n)
            });
            run(&mut net, &mut link, &mut now, 1000);
            let read = server
                .as_ref()
                .map(|s| net.tcp_mut(s).recv_with(|data| (data.len(), data.to_vec())));
            let error = net.tcp_mut(&client).take_error();
            let asked = asking_for_own(medium, &link.sent);
            if state != State::Established
                || sent != Ok(5)
                || read != Some(Ok(b"hello".to_vec()))
                || !asked.is_empty()
            {
                wrong.push(format!(
                    "{medium:?} to {to}: client {state:?}; accepted {}; send {sent:?}; \
                     server reads {read:?}; client's error {error:?}; on the link {asked:?}",
                    server.is_some()
                ));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "connects to the host's own address not established through the host:\n{}",
        wrong.join("\n")
    );
}

/// A packet from the link naming the host's own IPv6 address as its source
/// earns no error, no echo reply, and no Neighbor Solicitation on the link.
#[test]
fn a_packet_from_the_hosts_own_ipv6_address_earns_nothing_on_the_link() {
    let mut wrong = Vec::new();
    let echo = [128, 0, 0, 0, 0, 1, 0, 1, b'p', b'i', b'n', b'g'];
    let mut udp_closed = vec![0, 7, 0, 9, 0, 14, 0, 0];
    udp_closed.extend_from_slice(b"closed");
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(medium, &mut link, &mut now);
        for (next, body, csum) in [
            (249u8, vec![0u8; 8], None),
            (17u8, udp_closed.clone(), Some(6)),
            (58u8, echo.to_vec(), Some(2)),
        ] {
            let p = v6_packet(OWN6, OWN6, next, &body, csum);
            link.rx.push_back(frame_v6(medium, p));
            run(&mut net, &mut link, &mut now, 10);
            let asked = asking_for_own(medium, &link.sent);
            if !asked.is_empty() {
                wrong.push(format!("{medium:?} next header {next}: {asked:?}"));
            }
            link.sent.clear();
        }
    }
    assert!(
        wrong.is_empty(),
        "packets from the host's own IPv6 address drew frames on the link:\n{}",
        wrong.join("\n")
    );
}

/// A UDP datagram sent to a closed port at one of the host's own addresses
/// delivers an ICMP Port Unreachable back to the sender inside the host and
/// puts nothing on the link.
#[test]
fn a_udp_datagram_to_a_closed_own_port_earns_icmp_error_inside_the_host() {
    let mut wrong = Vec::new();
    for medium in [Medium::Ip, Medium::Ethernet] {
        for v6 in [false, true] {
            let mut link = Link {
                medium,
                rx: VecDeque::new(),
                frame: Vec::new(),
                sent: Vec::new(),
            };
            let mut now = 0;
            let mut net = host(medium, &mut link, &mut now);
            let a = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
            let to = Endpoint::new(own(v6), 9999);
            net.udp_mut(&a).send_to(b"closed", to).unwrap();
            run(&mut net, &mut link, &mut now, 10);
            let err = net.udp_mut(&a).take_error().unwrap();
            let asked = asking_for_own(medium, &link.sent);
            if !matches!(err, Some(UdpError::Icmp(_))) || !asked.is_empty() {
                wrong.push(format!(
                    "{medium:?} to {to}: error {err:?}; on the link {asked:?}"
                ));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "closed own port did not earn an internal ICMP error cleanly:\n{}",
        wrong.join("\n")
    );
}

/// A datagram to an own address does not delay a datagram sent after it.
#[test]
fn a_datagram_after_one_to_the_hosts_own_address_is_not_delayed() {
    let mut link = Link {
        medium: Medium::Ethernet,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut now = 0;
    let mut net = host(Medium::Ethernet, &mut link, &mut now);
    let a = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
    let b = net.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
    let own6 = Endpoint::new(own(true), 5000);
    let group6 = Endpoint::new(
        Address::from(Ipv6Addr::new(0xff0e, 0, 0, 0, 0, 0, 0, 2)),
        5000,
    );
    net.udp_mut(&b).send_to(b"self", own6).unwrap();
    net.udp_mut(&b).send_to(b"group", group6).unwrap();
    net.poll(Instant::from_millis(now), &mut link);
    let mut buf = [0u8; 64];
    let (n, from) = net.udp_mut(&a).recv_from(&mut buf).unwrap();
    assert_eq!(
        (&buf[..n], from.endpoint()),
        (&b"self"[..], Endpoint::new(own(true), 5001))
    );
    assert!(asking_for_own(Medium::Ethernet, &link.sent).is_empty());
    assert_eq!(
        link.sent.len(),
        1,
        "the group datagram left on the same poll"
    );
}

/// An Ethernet loopback device reaches its own address for both TCP and UDP.
#[test]
fn ethernet_loopback_reaches_its_own_address() {
    let mut device = Loopback::new(Medium::Ethernet).with_mtu(1514);
    let mut net = Net::builder(
        HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
        super::secrets_of(1, 1),
    )
    .tcp_capacity(3)
    .udp_capacity(1)
    .build(&mut device, Instant::ZERO)
    .unwrap();
    let addr = own(false);
    net.set_ip_addrs(&[Cidr::new(addr, 24).unwrap()]).unwrap();
    let mut listener = net.listen(7, 1, TCP_DEFAULT, TcpOptions::new()).unwrap();
    let client = net
        .connect(
            Endpoint::new(addr, 7),
            LocalPort::Any,
            TCP_DEFAULT,
            TcpOptions::new(),
        )
        .unwrap();
    let udp = net.bind_udp(9, UDP_4_2048, UdpOptions::new()).unwrap();
    net.udp_mut(&udp)
        .send_to(b"hi", Endpoint::new(addr, 9))
        .unwrap();
    let mut server = None;
    let mut tcp_sent = false;
    let mut tcp_got = Vec::new();
    let mut udp_got = Vec::new();
    let mut buf = [0u8; 64];
    for ms in 0..50 {
        net.poll(Instant::from_millis(ms), &mut device);
        if server.is_none() {
            server = net.accept(&mut listener).unwrap();
        }
        if !tcp_sent && net.tcp(&client).status().unwrap().may_send {
            tcp_sent = net.tcp_mut(&client).send(b"hello").unwrap() == 5;
        }
        if let Some(s) = &server
            && let Ok(n) = net.tcp_mut(s).recv(&mut buf)
            && n > 0
        {
            tcp_got.extend_from_slice(&buf[..n]);
        }
        if let Ok((n, _)) = net.udp_mut(&udp).recv_from(&mut buf) {
            udp_got.extend_from_slice(&buf[..n]);
        }
    }
    assert_eq!(tcp_got, b"hello");
    assert_eq!(udp_got, b"hi");
}

/// An own-address datagram queued after a remote datagram in the same poll
/// still stays inside the host while the remote datagrams leave on the link.
#[test]
fn an_own_address_datagram_after_a_remote_datagram_stays_inside_the_host() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(medium, &mut link, &mut now);
        let a = net.bind_udp(5100, UDP_4_2048, UdpOptions::new()).unwrap();
        let b = net.bind_udp(5101, UDP_4_2048, UdpOptions::new()).unwrap();
        let group = Endpoint::new(
            Address::from(Ipv6Addr::new(0xff0e, 0, 0, 0, 0, 0, 0, 2)),
            9000,
        );
        net.udp_mut(&a).send_to(b"out1", group).unwrap();
        net.udp_mut(&a)
            .send_to(b"self", Endpoint::new(own(true), 5101))
            .unwrap();
        net.udp_mut(&a).send_to(b"out2", group).unwrap();
        net.poll(Instant::from_millis(now), &mut link);
        let mut buf = [0u8; 16];
        let (n, from) = net.udp_mut(&b).recv_from(&mut buf).unwrap();
        assert_eq!(
            (&buf[..n], from.endpoint()),
            (&b"self"[..], Endpoint::new(own(true), 5100))
        );
        assert!(asking_for_own(medium, &link.sent).is_empty());
        assert_eq!(link.sent.len(), 2, "{medium:?}: both remote datagrams left");
    }
}

fn ipv4_checksum(header: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    let mut i = 0;
    while i < header.len() {
        sum += u32::from(u16::from_be_bytes([header[i], header[i + 1]]));
        i += 2;
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

fn ipv4_fragment(id: u16, offset_units: u16, more: bool, payload: &[u8]) -> Vec<u8> {
    let total_len = (20 + payload.len()) as u16;
    let flags_frag = (if more { 0x2000u16 } else { 0 }) | (offset_units & 0x1fff);
    let mut pkt = Vec::with_capacity(20 + payload.len());
    pkt.extend_from_slice(&[
        0x45,
        0,
        (total_len >> 8) as u8,
        total_len as u8,
        (id >> 8) as u8,
        id as u8,
        (flags_frag >> 8) as u8,
        flags_frag as u8,
        64,
        17,
        0,
        0,
        10,
        0,
        0,
        2,
        10,
        0,
        0,
        1,
    ]);
    let csum = ipv4_checksum(&pkt[..20]);
    pkt[10] = (csum >> 8) as u8;
    pkt[11] = csum as u8;
    pkt.extend_from_slice(payload);
    pkt
}

/// While fragments from the link hold every reassembly slot, a datagram to an
/// own address is delivered at once, as on Linux, whose loopback device needs
/// no reassembly slot, and every datagram in reassembly still completes.
#[test]
fn fragments_from_the_link_do_not_delay_a_datagram_to_an_own_address() {
    let mut link = Link {
        medium: Medium::Ip,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(2)
        .build(&mut link, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(own(false), 24).unwrap()])
        .unwrap();
    let sender = net.bind_udp(4000, UDP_16_4096, UdpOptions::new()).unwrap();
    let recv = net.bind_udp(4001, UDP_16_4096, UdpOptions::new()).unwrap();

    // Fill all 4 reassembly slots with first fragments of UDP datagrams
    // addressed to port 4001 (UDP header in fragment 0, 8-byte payload in fragment 1).
    for id in 1u16..=4 {
        let udp_hdr = [
            (5000u16 >> 8) as u8,
            5000u16 as u8,
            (4001u16 >> 8) as u8,
            4001u16 as u8,
            0,
            16, // 8-byte UDP header + 8-byte payload
            0,
            0, // checksum 0 (valid in IPv4 UDP)
        ];
        link.rx.push_back(ipv4_fragment(id, 0, true, &udp_hdr));
    }
    net.poll(Instant::from_millis(10), &mut link);

    // Queue a local UDP datagram while every reassembly slot is live.
    net.udp_mut(&sender)
        .send_to(b"stay", Endpoint::new(own(false), 4001))
        .unwrap();
    net.poll(Instant::from_millis(20), &mut link);

    assert!(link.sent.is_empty());
    let mut buf = [0u8; 32];
    let (n, from) = net
        .udp_mut(&recv)
        .recv_from(&mut buf)
        .expect("the datagram arrives while the slots are held");
    assert_eq!(&buf[..n], b"stay");
    assert_eq!(from.endpoint(), Endpoint::new(own(false), 4000));

    // Now finish all 4 fragmented datagrams from the link.
    for id in 1u16..=4 {
        let payload = [b'f', b'r', b'a', b'g', b'0' + (id as u8), b'!', b'!', b'!'];
        link.rx.push_back(ipv4_fragment(id, 1, false, &payload));
    }
    net.poll(Instant::from_millis(30), &mut link);

    // All 4 fragmented datagrams arrive intact.
    let mut got = Vec::new();
    while let Ok((n, from)) = net.udp_mut(&recv).recv_from(&mut buf) {
        got.push((buf[..n].to_vec(), from.endpoint()));
    }
    assert!(link.sent.is_empty());
    assert_eq!(got.len(), 4, "{got:?}");
    for id in 1u8..=4 {
        let expected = vec![b'f', b'r', b'a', b'g', b'0' + id, b'!', b'!', b'!'];
        assert!(
            got.iter()
                .any(|(d, ep)| *d == expected
                    && *ep == Endpoint::new(Address::V4([10, 0, 0, 2]), 5000)),
            "missing reassembled datagram {id}: {got:?}"
        );
    }
}

/// A local TCP stream exceeding the per-poll local turn-back limit
/// stops cleanly at the per-poll limit, reports an immediate next poll
/// (`poll_at(now) == Some(now)` and `poll_delay(now) == Some(Duration::ZERO)`),
/// and completes across polls without hanging or writing frames to the link.
#[test]
fn a_large_local_tcp_stream_completes_across_polls_without_writing_a_frame() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut net = Net::builder(
            match medium {
                Medium::Ip => HardwareAddress::Ip,
                Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
            },
            super::secrets_of(1, 1),
        )
        .tcp_capacity(9)
        .udp_capacity(2)
        .build(&mut link, Instant::ZERO)
        .unwrap();
        net.set_ip_addrs(&[Cidr::new(own(false), 24).unwrap()])
            .unwrap();
        let mut listener = net.listen(9090, 1, TCP_32768, TcpOptions::new()).unwrap();

        let mut now = 0i64;
        let mut pairs = Vec::with_capacity(4);
        for _ in 0..4 {
            let client = net
                .connect(
                    Endpoint::new(own(false), 9090),
                    LocalPort::Any,
                    TCP_32768,
                    TcpOptions::new(),
                )
                .unwrap();
            let mut server = None;
            for _ in 0..16 {
                now += 10;
                net.poll(Instant::from_millis(now), &mut link);
                if server.is_none()
                    && let Ok(Some(h)) = net.accept(&mut listener)
                {
                    server = Some(h);
                }
                if server.is_some()
                    && net.tcp(&client).status().unwrap().state == State::Established
                {
                    break;
                }
            }
            let server = server.expect("listener accepts local connection");
            assert_eq!(net.tcp(&client).status().unwrap().state, State::Established);
            pairs.push((client, server));
        }

        // Queue 32 KiB on each of 4 connections (128 KiB total, >85 MSS segments,
        // exceeding the 64-delivery per-poll local cap in a single poll).
        let per_conn = 32 * 1024;
        let payloads: Vec<Vec<u8>> = (0..pairs.len())
            .map(|k| {
                (0usize..per_conn)
                    .map(|i| (i.wrapping_mul(31).wrapping_add(k * 7) & 0xff) as u8)
                    .collect()
            })
            .collect();
        for (k, (client, _)) in pairs.iter().enumerate() {
            let n = net
                .tcp_mut(client)
                .send_with(|room| {
                    let n = room.len().min(per_conn);
                    room[..n].copy_from_slice(&payloads[k][..n]);
                    (n, n)
                })
                .unwrap();
            assert_eq!(n, per_conn, "{medium:?}: pair {k} queued full buffer");
        }

        // One single poll hits the 64-delivery local cap mid-stream and leaves
        // remaining local work immediately due at the same timestamp.
        let t = Instant::from_millis(now);
        net.poll(t, &mut link);
        let mut received: Vec<Vec<u8>> = (0..pairs.len())
            .map(|_| Vec::with_capacity(per_conn))
            .collect();
        for (k, (_, server)) in pairs.iter().enumerate() {
            while let Ok(chunk) = net
                .tcp_mut(server)
                .recv_with(|data| (data.len(), data.to_vec()))
            {
                if chunk.is_empty() {
                    break;
                }
                received[k].extend_from_slice(&chunk);
            }
        }
        let got_after_one: usize = received.iter().map(Vec::len).sum();
        let total = per_conn * pairs.len();
        assert!(
            got_after_one > 0 && got_after_one < total,
            "{medium:?}: expected partial progress after one capped poll, got {got_after_one}/{total}"
        );
        assert_eq!(
            net.poll_at(t),
            Some(t),
            "{medium:?}: capped poll must report immediate next poll at now"
        );
        assert_eq!(
            net.poll_delay(t),
            Some(Duration::ZERO),
            "{medium:?}: capped poll must report zero poll delay"
        );

        // Continuing to poll at the same timestamp finishes all remaining local
        // segments with zero frames written to the link.
        for _ in 0..32 {
            net.poll(t, &mut link);
            for (k, (_, server)) in pairs.iter().enumerate() {
                while let Ok(chunk) = net
                    .tcp_mut(server)
                    .recv_with(|data| (data.len(), data.to_vec()))
                {
                    if chunk.is_empty() {
                        break;
                    }
                    received[k].extend_from_slice(&chunk);
                }
            }
            if received.iter().map(Vec::len).sum::<usize>() == total {
                break;
            }
        }
        for k in 0..pairs.len() {
            assert_eq!(
                received[k], payloads[k],
                "{medium:?}: pair {k} received stream mismatch"
            );
        }
        assert!(
            link.sent.is_empty(),
            "{medium:?}: unexpected frames on link: {}",
            link.sent.len()
        );
    }
}

/// Two IPv4 addresses on different subnets with a default gateway: a UDP
/// datagram from one own address to a closed port on the other earns an ICMP
/// Port Unreachable delivered inside the host, never leaked onto the link.
#[test]
fn port_unreachable_between_two_own_ipv4_addresses_stays_inside_the_host_with_gateway() {
    let addr1 = Address::V4([10, 0, 0, 1]);
    let addr2 = Address::V4([192, 168, 1, 1]);
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let hardware = match medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
            Medium::Ip => HardwareAddress::Ip,
        };
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .tcp_capacity(1)
            .udp_capacity(2)
            .build(&mut link, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(addr1, 24).unwrap(), Cidr::new(addr2, 24).unwrap()])
            .unwrap();
        net.set_routes(&[Route::new_ipv4_gateway(Ipv4Address::new(10, 0, 0, 254))])
            .unwrap();
        run(&mut net, &mut link, &mut now, 10);
        link.sent.clear();

        let a = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
        let meta = UdpMetadata::new(Endpoint::new(addr2, 9999), Some(addr1));
        net.udp_mut(&a).send_to(b"closed", meta).unwrap();
        run(&mut net, &mut link, &mut now, 10);

        let err = net.udp_mut(&a).take_error().unwrap();
        assert!(
            matches!(err, Some(UdpError::Icmp(_))),
            "{medium:?}: expected internal ICMP error, got {err:?}; link.sent={}",
            link.sent.len()
        );
        assert!(
            link.sent.is_empty(),
            "{medium:?}: Port Unreachable leaked onto the link ({} frames)",
            link.sent.len()
        );
    }
}

/// Two IPv4 addresses on different subnets with no gateway and no static route:
/// a UDP datagram from one own address to an open port on the other arrives
/// inside the host without leaving on the link.
#[test]
fn udp_between_two_own_ipv4_addresses_without_gateway_or_route() {
    let addr1 = Address::V4([10, 0, 0, 1]);
    let addr2 = Address::V4([192, 168, 1, 1]);
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let hardware = match medium {
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
            Medium::Ip => HardwareAddress::Ip,
        };
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .tcp_capacity(1)
            .udp_capacity(2)
            .build(&mut link, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(addr1, 24).unwrap(), Cidr::new(addr2, 24).unwrap()])
            .unwrap();
        run(&mut net, &mut link, &mut now, 10);
        link.sent.clear();

        let a = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
        let b = net.bind_udp(4001, UDP, UdpOptions::new()).unwrap();
        let meta = UdpMetadata::new(Endpoint::new(addr2, 4001), Some(addr1));
        net.udp_mut(&a).send_to(b"cross", meta).unwrap();
        run(&mut net, &mut link, &mut now, 10);

        let read = net
            .udp_mut(&b)
            .recv_from_with(|data, from| (data.to_vec(), from.endpoint()));
        assert_eq!(
            read,
            Ok((b"cross".to_vec(), Endpoint::new(addr1, 4000))),
            "{medium:?}: cross-subnet own-address datagram not delivered; link.sent={}",
            link.sent.len()
        );
        assert!(
            link.sent.is_empty(),
            "{medium:?}: unexpected frames on link: {}",
            link.sent.len()
        );
    }
}

/// Under `any_ip`, a destination routed through one of the host's own addresses
/// is delivered inside the host and never asks the link for the host's address.
#[test]
fn any_ip_destination_routed_to_own_address_stays_inside_the_host() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        for v6 in [false, true] {
            let mut link = Link {
                medium,
                rx: VecDeque::new(),
                frame: Vec::new(),
                sent: Vec::new(),
            };
            let mut now = 0;
            let mut net = host(medium, &mut link, &mut now);
            net.set_any_ip(true);
            let route = if v6 {
                Route {
                    cidr: Cidr::new(
                        Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
                        64,
                    )
                    .unwrap(),
                    via_router: own(true),
                    expires_at: None,
                }
            } else {
                Route {
                    cidr: Cidr::new(Address::V4([10, 99, 0, 0]), 16).unwrap(),
                    via_router: own(false),
                    expires_at: None,
                }
            };
            net.set_routes(&[route]).unwrap();
            run(&mut net, &mut link, &mut now, 10);
            link.sent.clear();

            let a = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
            let b = net.bind_udp(4001, UDP, UdpOptions::new()).unwrap();
            let dst = if v6 {
                Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 5))
            } else {
                Address::V4([10, 99, 0, 5])
            };
            net.udp_mut(&a)
                .send_to(b"anyip", Endpoint::new(dst, 4001))
                .unwrap();
            run(&mut net, &mut link, &mut now, 20);

            let read = net
                .udp_mut(&b)
                .recv_from_with(|data, from| (data.to_vec(), from.endpoint()));
            assert_eq!(
                read,
                Ok((b"anyip".to_vec(), Endpoint::new(own(v6), 4000))),
                "{medium:?} v6={v6}: any_ip local datagram not delivered; link.sent={}",
                link.sent.len()
            );
            assert!(
                link.sent.is_empty(),
                "{medium:?} v6={v6}: any_ip local datagram put {} frames on link: {:?}",
                link.sent.len(),
                asking_for_own(medium, &link.sent)
            );
        }
    }
}

/// The network of an IPv6 address is on the link while the address is still
/// under Duplicate Address Detection (RFC 5942 section 1: "The on-link
/// determination is separate from the address assignment."). So under `any_ip`
/// another address on it is a neighbor's, also when a route gives it to the
/// host, and the host solicits the neighbor.
#[test]
fn an_address_on_the_network_of_a_tentative_address_is_a_neighbor() {
    let mut link = Link {
        medium: Medium::Ethernet,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut now = 0;
    let mut net = host(Medium::Ethernet, &mut link, &mut now);
    net.set_any_ip(true);
    net.set_routes(&[Route {
        cidr: Cidr::new(
            Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
            32,
        )
        .unwrap(),
        via_router: own(true),
        expires_at: None,
    }])
    .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(own(false), 24).unwrap(),
        Cidr::new(own(true), 64).unwrap(),
        Cidr::new(
            Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 1)),
            64,
        )
        .unwrap(),
    ])
    .unwrap();
    run(&mut net, &mut link, &mut now, 2);
    link.sent.clear();

    let a = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
    let b = net.bind_udp(4001, UDP, UdpOptions::new()).unwrap();
    let neighbor = Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 5));
    net.udp_mut(&a)
        .send_to(b"near", Endpoint::new(neighbor, 4001))
        .unwrap();
    run(&mut net, &mut link, &mut now, 20);

    assert!(
        net.udp_mut(&b).recv_from_with(|_, _| ()).is_err(),
        "a datagram for a neighbor was delivered inside the host"
    );
    let target = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5];
    assert!(
        link.sent.iter().any(|f| f.len() >= 78
            && f[12..14] == [0x86, 0xdd]
            && f[54] == 135
            && f[62..78] == target),
        "the neighbor was not solicited: {:?}",
        link.sent
    );
}

/// An oversized fragmented IPv6 Echo Request from the link naming the host's
/// own IPv6 address (or an `any_ip`-routed address) as source earns nothing
/// on the link and never writes a frame or Neighbor Solicitation.
#[test]
fn oversized_ipv6_echo_request_from_own_address_earns_nothing_on_the_link() {
    // 1400-byte ICMPv6 Echo Request (8-byte header + 1392-byte data), split
    // into two IPv6 fragments (800 bytes + 600 bytes) under 1500-byte MTU.
    let mut echo = vec![0u8; 1400];
    echo[0] = 128; // Echo Request
    echo[5] = 1;
    echo[7] = 1;
    let src = OWN6;
    let dst = OWN6;
    let mut pseudo = [src, dst].concat();
    pseudo.extend((echo.len() as u32).to_be_bytes());
    pseudo.extend([0, 0, 0, 58]);
    let csum = fold(sum(sum(0, &pseudo), &echo));
    echo[2..4].copy_from_slice(&csum.to_be_bytes());

    let mut frag1 = vec![58, 0, 0, 1, 0, 0, 0, 42]; // next=58, offset=0, M=1, id=42
    frag1.extend_from_slice(&echo[..800]);
    let mut frag2 = vec![
        58,
        0,
        (100u16 >> 5) as u8,
        ((100u16 & 0x1f) << 3) as u8,
        0,
        0,
        0,
        42,
    ]; // offset=800/8=100, M=0
    frag2.extend_from_slice(&echo[800..]);

    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(medium, &mut link, &mut now);
        link.rx
            .push_back(frame_v6(medium, v6_packet(src, dst, 44, &frag1, None)));
        link.rx
            .push_back(frame_v6(medium, v6_packet(src, dst, 44, &frag2, None)));
        run(&mut net, &mut link, &mut now, 20);
        assert!(
            link.sent.is_empty(),
            "{medium:?}: oversized own-source IPv6 Echo Request drew {} frames: {:?}",
            link.sent.len(),
            asking_for_own(medium, &link.sent)
        );

        // Also test an oversized fragmented Echo Request whose source is taken
        // in under `any_ip` via a route to `fd00::1`.
        net.set_any_ip(true);
        net.set_routes(&[Route {
            cidr: Cidr::new(
                Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
                64,
            )
            .unwrap(),
            via_router: own(true),
            expires_at: None,
        }])
        .unwrap();
        let any_src: [u8; 16] = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5];
        let mut echo_any = vec![0u8; 1400];
        echo_any[0] = 128;
        echo_any[5] = 2;
        echo_any[7] = 1;
        let mut pseudo_any = [any_src, dst].concat();
        pseudo_any.extend((echo_any.len() as u32).to_be_bytes());
        pseudo_any.extend([0, 0, 0, 58]);
        let csum_any = fold(sum(sum(0, &pseudo_any), &echo_any));
        echo_any[2..4].copy_from_slice(&csum_any.to_be_bytes());
        let mut f1 = vec![58, 0, 0, 1, 0, 0, 0, 43];
        f1.extend_from_slice(&echo_any[..800]);
        let mut f2 = vec![
            58,
            0,
            (100u16 >> 5) as u8,
            ((100u16 & 0x1f) << 3) as u8,
            0,
            0,
            0,
            43,
        ];
        f2.extend_from_slice(&echo_any[800..]);
        link.rx
            .push_back(frame_v6(medium, v6_packet(any_src, dst, 44, &f1, None)));
        link.rx
            .push_back(frame_v6(medium, v6_packet(any_src, dst, 44, &f2, None)));
        run(&mut net, &mut link, &mut now, 20);
        assert!(
            link.sent.is_empty(),
            "{medium:?}: oversized any_ip IPv6 Echo Request drew {} frames: {:?}",
            link.sent.len(),
            asking_for_own(medium, &link.sent)
        );
    }
}

/// While fragments from the link hold every reassembly slot, the ICMP Port
/// Unreachable for a datagram to a closed port of an own address reaches the
/// sender at once, with nothing put on the link.
#[test]
fn fragments_from_the_link_do_not_delay_an_error_to_an_own_address() {
    let mut link = Link {
        medium: Medium::Ip,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
        .tcp_capacity(1)
        .udp_capacity(2)
        .build(&mut link, Instant::ZERO)
        .unwrap();
    net.set_ip_addrs(&[Cidr::new(own(false), 24).unwrap()])
        .unwrap();
    let sender = net.bind_udp(4000, UDP_16_4096, UdpOptions::new()).unwrap();
    let _frag_receiver = net.bind_udp(4001, UDP_16_4096, UdpOptions::new()).unwrap();

    // Fill all 4 reassembly slots.
    for id in 1u16..=4 {
        let udp_hdr = [
            (5000u16 >> 8) as u8,
            5000u16 as u8,
            (4001u16 >> 8) as u8,
            4001u16 as u8,
            0,
            16,
            0,
            0,
        ];
        link.rx.push_back(ipv4_fragment(id, 0, true, &udp_hdr));
    }
    net.poll(Instant::from_millis(10), &mut link);

    net.udp_mut(&sender)
        .send_to(b"closed", Endpoint::new(own(false), 9999))
        .unwrap();
    net.poll(Instant::from_millis(20), &mut link);
    assert!(link.sent.is_empty());
    let err = net.udp_mut(&sender).take_error().unwrap();
    assert!(
        matches!(err, Some(UdpError::Icmp(_))),
        "expected the ICMP error while the slots are held, got {err:?}"
    );
}

/// More than 64 queued local UDP datagrams stop at the per-poll local delivery
/// limit (64), report an immediate next poll at `now`, and finish draining on
/// subsequent polls with zero frames written to the link.
#[test]
fn more_than_64_local_udp_datagrams_stop_at_per_poll_cap_and_drain_cleanly() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let hardware = match medium {
            Medium::Ip => HardwareAddress::Ip,
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
        };
        let mut net = Net::builder(hardware, super::secrets_of(1, 1))
            .tcp_capacity(1)
            .udp_capacity(2)
            .build(&mut link, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(own(false), 24).unwrap()])
            .unwrap();
        let sender = net.bind_udp(4000, UDP_128_8192, UdpOptions::new()).unwrap();
        let receiver = net.bind_udp(4001, UDP_128_8192, UdpOptions::new()).unwrap();

        for i in 0u8..100 {
            net.udp_mut(&sender)
                .send_to(&[i, i.wrapping_add(1)], Endpoint::new(own(false), 4001))
                .unwrap();
        }

        let t = Instant::from_millis(10);
        net.poll(t, &mut link);
        let mut buf = [0u8; 8];
        let mut first_batch = Vec::new();
        while let Ok((n, _)) = net.udp_mut(&receiver).recv_from(&mut buf) {
            first_batch.push(buf[..n].to_vec());
        }
        assert_eq!(
            first_batch.len(),
            64,
            "{medium:?}: first poll must cap local UDP deliveries at 64, got {}",
            first_batch.len()
        );
        assert_eq!(
            net.poll_at(t),
            Some(t),
            "{medium:?}: capped local UDP poll must report immediate next poll"
        );
        assert_eq!(
            net.poll_delay(t),
            Some(Duration::ZERO),
            "{medium:?}: capped local UDP poll must report zero delay"
        );
        assert!(link.sent.is_empty());

        net.poll(t, &mut link);
        let mut second_batch = Vec::new();
        while let Ok((n, _)) = net.udp_mut(&receiver).recv_from(&mut buf) {
            second_batch.push(buf[..n].to_vec());
        }
        assert_eq!(
            second_batch.len(),
            36,
            "{medium:?}: second poll must deliver remaining 36 datagrams, got {}",
            second_batch.len()
        );
        assert!(link.sent.is_empty());
    }
}

/// Port Unreachable about a datagram from the link waits for its next hop: the
/// route to the sender names the host itself, which answers no ARP request and
/// no Neighbor Solicitation of its own. `any_ip` then makes the sender's
/// address the host's, so the error can be delivered inside at once, and
/// `poll_at` says so.
#[test]
fn turning_any_ip_on_makes_a_waiting_error_due_at_once() {
    for v6 in [false, true] {
        let mut link = Link {
            medium: Medium::Ethernet,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(Medium::Ethernet, &mut link, &mut now);
        let (cidr, datagram) = if v6 {
            let sender = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5];
            (
                Cidr::new(
                    Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
                    64,
                ),
                frame_v6(Medium::Ethernet, udp_packet_v6(sender, OWN6, 5000, 9999)),
            )
        } else {
            (
                Cidr::new(Address::V4([10, 99, 0, 0]), 16),
                frame_v4(
                    Medium::Ethernet,
                    udp_packet_v4([10, 99, 0, 5], OWN4, 5000, 9999),
                ),
            )
        };
        net.set_routes(&[Route {
            cidr: cidr.unwrap(),
            via_router: own(v6),
            expires_at: None,
        }])
        .unwrap();
        let socket = net.bind_udp(5000, UDP_128_8192, UdpOptions::new()).unwrap();
        link.rx.push_back(datagram);
        run(&mut net, &mut link, &mut now, 5);
        let at = Instant::from_millis(now);
        assert!(
            net.poll_at(at).is_some_and(|due| due > at),
            "v6={v6}: the error waits"
        );

        net.set_any_ip(true);
        assert!(
            net.poll_at(at).is_some_and(|due| due <= at),
            "v6={v6}: due only at {:?}, now {at:?}",
            net.poll_at(at)
        );
        net.poll(at, &mut link);
        let (kind, code) = if v6 { (1, 4) } else { (3, 3) };
        assert_eq!(
            net.udp_mut(&socket).take_error().unwrap(),
            Some(UdpError::Icmp(IcmpMessage {
                kind,
                code,
                rest: [0; 4]
            })),
            "v6={v6}"
        );
    }
}

/// The two fragments of an Echo Request with 2,000 octets of data to the host.
pub(super) fn long_echo_request(v6: bool) -> [Vec<u8>; 2] {
    let mut icmp = vec![if v6 { 128 } else { 8 }, 0, 0, 0, 0, 7, 0, 1];
    icmp.resize(2008, 0x5a);
    let pseudo = if v6 {
        sum(sum(2008 + 58, &PEER6), &OWN6)
    } else {
        0
    };
    let check = fold(sum(pseudo, &icmp));
    icmp[2..4].copy_from_slice(&check.to_be_bytes());
    [(0usize, 1448usize), (1448, 2008)].map(|(start, end)| {
        let more = usize::from(end < icmp.len());
        let mut packet = if v6 {
            let offset = ((start + more) as u16).to_be_bytes();
            let mut header = vec![0x60, 0, 0, 0];
            header.extend(((8 + end - start) as u16).to_be_bytes());
            header.extend([44, 64]);
            header.extend(PEER6);
            header.extend(OWN6);
            header.extend([58, 0, offset[0], offset[1], 0, 0, 0, 9]);
            header
        } else {
            let length = ((20 + end - start) as u16).to_be_bytes();
            let offset = ((start / 8 + more * 0x2000) as u16).to_be_bytes();
            let mut header = vec![0x45, 0, length[0], length[1], 0, 9, offset[0], offset[1]];
            header.extend([64, 1, 0, 0, 10, 99, 0, 5]);
            header.extend(OWN4);
            let check = fold(sum(0, &header));
            header[10..12].copy_from_slice(&check.to_be_bytes());
            header
        };
        packet.extend(&icmp[start..end]);
        if v6 {
            frame_v6(Medium::Ethernet, packet)
        } else {
            frame_v4(Medium::Ethernet, packet)
        }
    })
}

/// The two fragments of a UDP datagram for port 4001 of the host, whose data
/// is `id` eight times.
fn udp_in_fragments(v6: bool, id: u8) -> [Vec<u8>; 2] {
    let ports = [5000u16.to_be_bytes(), 4001u16.to_be_bytes()].concat();
    let data = [id; 8];
    if !v6 {
        let header = [&ports[..], &[0, 16, 0, 0]].concat();
        return [
            ipv4_fragment(id.into(), 0, true, &header),
            ipv4_fragment(id.into(), 1, false, &data),
        ]
        .map(|packet| frame_v4(Medium::Ethernet, packet));
    }
    let from = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    let mut header = [&ports[..], &[0, 16, 0, 0]].concat();
    let addresses = sum(sum(16 + 17, &from), &OWN6);
    let check = fold(sum(sum(addresses, &header), &data));
    header[6..8].copy_from_slice(&check.to_be_bytes());
    [(0, 1, &header[..]), (1, 0, &data)].map(|(block, more, octets)| {
        let body = [&[17, 0, 0, block * 8 + more, 0, 0, 0, id], octets].concat();
        frame_v6(Medium::Ethernet, v6_packet(from, OWN6, 44, &body, None))
    })
}

/// An Echo Reply longer than the link's MTU waits for its next hop, to leave
/// in fragments, while fragments from the link hold every reassembly slot.
/// `any_ip` then makes its destination the host's own: no fragment of it is
/// offered to the link, it takes no slot, so every datagram in reassembly
/// still completes, and nothing of it is left to do.
#[test]
fn a_long_reply_that_waits_stays_inside_once_its_destination_is_the_hosts() {
    for v6 in [false, true] {
        let mut link = Link {
            medium: Medium::Ethernet,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut net = Net::builder(
            HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
            super::secrets_of(1, 1),
        )
        .udp_capacity(1)
        .packet_bytes(4000)
        .build(&mut link, Instant::ZERO)
        .unwrap();
        net.set_ip_addrs(&[
            Cidr::new(own(false), 24).unwrap(),
            Cidr::new(own(true), 64).unwrap(),
        ])
        .unwrap();
        let cidr = if v6 {
            Cidr::new(
                Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
                64,
            )
        } else {
            Cidr::new(Address::V4([10, 99, 0, 0]), 16)
        };
        net.set_routes(&[Route {
            cidr: cidr.unwrap(),
            via_router: own(v6),
            expires_at: None,
        }])
        .unwrap();
        let socket = net.bind_udp(4001, UDP_16_4096, UdpOptions::new()).unwrap();
        // Past Duplicate Address Detection and the Router Solicitations.
        for now in 0..20_000 {
            net.poll(Instant::from_millis(now), &mut link);
        }
        let mut now = 20_000;
        assert_eq!(net.poll_at(Instant::from_millis(now)), None, "v6={v6}");
        link.rx.extend(long_echo_request(v6));
        while !link.rx.is_empty() {
            net.poll(Instant::from_millis(now), &mut link);
            now += 1;
        }
        let at = Instant::from_millis(now);
        assert!(
            net.poll_at(at)
                .is_some_and(|due| due > at && due < at + Duration::from_secs(5)),
            "v6={v6}: the reply waits, {:?} at {at:?}",
            net.poll_at(at)
        );
        let datagrams = [1, 2, 3, 4].map(|id| udp_in_fragments(v6, id));
        link.rx
            .extend(datagrams.iter().map(|[first, _]| first.clone()));
        while !link.rx.is_empty() {
            net.poll(Instant::from_millis(now), &mut link);
            now += 1;
        }
        link.sent.clear();

        net.set_any_ip(true);
        net.poll(Instant::from_millis(now), &mut link);
        link.rx.extend(datagrams.map(|[_, last]| last));
        // The link may still ask for the neighbor it began to look for.
        for later in now..now + 10_000 {
            net.poll(Instant::from_millis(later), &mut link);
        }
        assert_eq!(
            net.poll_at(Instant::from_millis(now + 10_000)),
            None,
            "v6={v6}"
        );
        let mut came = Vec::new();
        while let Ok(data) = net.udp_mut(&socket).recv_from_with(|data, _| data.to_vec()) {
            came.push(data);
        }
        came.sort();
        assert_eq!(came, [1, 2, 3, 4].map(|id| vec![id; 8]), "v6={v6}");
        assert!(
            link.sent.iter().all(|frame| frame.len() < 1000),
            "v6={v6}: {:?}",
            frames(Medium::Ethernet, &link.sent)
        );
    }
}

/// Under `any_ip`, a send from an accepted `any_ip` source to an own address
/// delivers inside the host, while a subnet directed-broadcast source is
/// refused (matching `header_for`'s `any_ip` broadcast rule).
#[test]
fn any_ip_source_to_own_destination_delivers_and_broadcast_source_is_refused() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(medium, &mut link, &mut now);
        net.set_any_ip(true);
        net.set_routes(&[
            Route {
                cidr: Cidr::new(Address::V4([10, 99, 0, 0]), 16).unwrap(),
                via_router: own(false),
                expires_at: None,
            },
            Route {
                cidr: Cidr::new(Address::V4([10, 0, 0, 255]), 32).unwrap(),
                via_router: own(false),
                expires_at: None,
            },
        ])
        .unwrap();
        run(&mut net, &mut link, &mut now, 10);
        link.sent.clear();

        let a = net.bind_udp(4000, UDP_16_4096, UdpOptions::new()).unwrap();
        let b = net.bind_udp(4001, UDP_16_4096, UdpOptions::new()).unwrap();
        let any_src = Address::V4([10, 99, 0, 5]);
        net.udp_mut(&a)
            .send_to(
                b"from-anyip",
                UdpMetadata::new(Endpoint::new(own(false), 4001), Some(any_src)),
            )
            .unwrap();
        run(&mut net, &mut link, &mut now, 10);
        let read = net
            .udp_mut(&b)
            .recv_from_with(|data, from| (data.to_vec(), from.endpoint()));
        assert_eq!(
            read,
            Ok((b"from-anyip".to_vec(), Endpoint::new(any_src, 4000))),
            "{medium:?}: any_ip source to own destination must deliver locally"
        );
        assert!(link.sent.is_empty());

        // Directed broadcast of 10.0.0.1/24 must be refused as source even with
        // a /32 route to own(false) under any_ip.
        let bcast_src = Address::V4([10, 0, 0, 255]);
        let send_res = net.udp_mut(&a).send_to(
            b"bcast-src",
            UdpMetadata::new(Endpoint::new(own(false), 4001), Some(bcast_src)),
        );
        if send_res.is_ok() {
            run(&mut net, &mut link, &mut now, 10);
            let mut buf = [0u8; 32];
            assert!(
                net.udp_mut(&b).recv_from(&mut buf).is_err(),
                "{medium:?}: directed-broadcast source must not be delivered"
            );
            assert!(
                net.udp_mut(&a).take_error().unwrap().is_some(),
                "{medium:?}: directed-broadcast source must be refused"
            );
        }
        assert!(link.sent.is_empty());
    }
}

/// "When a host sends any datagram, the IP source address MUST be one of its
/// own IP addresses" (RFC 1122 section 3.2.1.3). An address on a connected
/// network that the host does not hold is a neighbor's, though a route under
/// `any_ip` gives it to the host: a send from it to an own address is refused.
/// Delivered, it would bring the neighbor an ICMP error for a datagram it never
/// sent.
#[test]
fn a_neighbor_address_is_no_source_inside_the_host() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        for v6 in [false, true] {
            let (second, neighbor, whole) = if v6 {
                (
                    Address::from(Ipv6Addr::new(0x2001, 0xdb8, 2, 0, 0, 0, 0, 1)),
                    Address::from(Ipv6Addr::new(0x2001, 0xdb8, 2, 0, 0, 0, 0, 5)),
                    128,
                )
            } else {
                (Address::V4([10, 1, 0, 1]), Address::V4([10, 1, 0, 5]), 32)
            };
            let mut link = Link {
                medium,
                rx: VecDeque::new(),
                frame: Vec::new(),
                sent: Vec::new(),
            };
            let mut now = 0;
            let mut net = host(medium, &mut link, &mut now);
            net.set_ip_addrs(&[
                Cidr::new(own(v6), if v6 { 64 } else { 24 }).unwrap(),
                Cidr::new(second, if v6 { 64 } else { 24 }).unwrap(),
            ])
            .unwrap();
            net.set_any_ip(true);
            net.set_routes(&[Route {
                cidr: Cidr::new(neighbor, whole).unwrap(),
                via_router: own(v6),
                expires_at: None,
            }])
            .unwrap();
            run(&mut net, &mut link, &mut now, 3000);
            link.sent.clear();

            let a = net.bind_udp(4000, UDP_16_4096, UdpOptions::new()).unwrap();
            for _ in 0..30 {
                net.udp_mut(&a)
                    .send_to(
                        b"closed",
                        UdpMetadata::new(Endpoint::new(own(v6), 9999), Some(neighbor)),
                    )
                    .unwrap();
                net.poll(Instant::from_millis(now), &mut link);
                assert_eq!(
                    net.udp_mut(&a).take_error(),
                    Ok(Some(UdpError::Refused(SendRefusal::Arguments))),
                    "{medium:?} {neighbor}: the source is not the host's"
                );
            }
            assert_eq!(
                frames(medium, &link.sent),
                Vec::<String>::new(),
                "{medium:?} {neighbor}: the neighbor gets nothing"
            );
        }
    }
}

struct GatedLink {
    link: Link,
    full: bool,
}

impl Device for GatedLink {
    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.link.receive(now)
    }
    fn release(&mut self) {
        self.link.release();
    }
    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        if self.full {
            None
        } else {
            self.link.transmit(now, len)
        }
    }
    fn send(&mut self) {
        self.link.send();
    }
    fn capabilities(&self) -> DeviceCapabilities {
        self.link.capabilities()
    }
}

pub(super) fn v4_packet(src: [u8; 4], dst: [u8; 4], proto: u8, body: &[u8]) -> Vec<u8> {
    let total = (20 + body.len()) as u16;
    let mut hdr = vec![
        0x45,
        0,
        (total >> 8) as u8,
        total as u8,
        0,
        1,
        0,
        0,
        64,
        proto,
        0,
        0,
    ];
    hdr.extend_from_slice(&src);
    hdr.extend_from_slice(&dst);
    let csum = fold(sum(0, &hdr));
    hdr[10..12].copy_from_slice(&csum.to_be_bytes());
    hdr.extend_from_slice(body);
    hdr
}

pub(super) fn frame_v4(medium: Medium, ip4: Vec<u8>) -> Vec<u8> {
    match medium {
        Medium::Ip => ip4,
        Medium::Ethernet => {
            let mut f = Vec::with_capacity(14 + ip4.len());
            f.extend_from_slice(&HOST_MAC);
            f.extend_from_slice(&PEER_MAC);
            f.extend_from_slice(&[0x08, 0x00]);
            f.extend_from_slice(&ip4);
            if f.len() < 60 {
                f.resize(60, 0);
            }
            f
        }
    }
}

pub(super) fn arp_request_from(spa: [u8; 4], tpa: [u8; 4]) -> Vec<u8> {
    let mut f = Vec::with_capacity(60);
    f.extend_from_slice(&[0xff; 6]);
    f.extend_from_slice(&PEER_MAC);
    f.extend_from_slice(&[0x08, 0x06]);
    f.extend_from_slice(&[0, 1, 8, 0, 6, 4, 0, 1]);
    f.extend_from_slice(&PEER_MAC);
    f.extend_from_slice(&spa);
    f.extend_from_slice(&[0; 6]);
    f.extend_from_slice(&tpa);
    f.resize(60, 0);
    f
}

pub(super) fn ns_from(src: [u8; 16], target: [u8; 16]) -> Vec<u8> {
    let mut body = vec![135, 0, 0, 0, 0, 0, 0, 0];
    body.extend_from_slice(&target);
    body.extend_from_slice(&[1, 1]);
    body.extend_from_slice(&PEER_MAC);
    let mut pkt = v6_packet(src, target, 58, &body, Some(2));
    pkt[7] = 255;
    frame_v6(Medium::Ethernet, pkt)
}

fn echo_request_v4(src: [u8; 4], dst: [u8; 4], id: u16) -> Vec<u8> {
    let mut m = vec![8, 0, 0, 0, (id >> 8) as u8, id as u8, 0, 1, 1, 2, 3, 4];
    let csum = fold(sum(0, &m));
    m[2..4].copy_from_slice(&csum.to_be_bytes());
    v4_packet(src, dst, 1, &m)
}

fn echo_request_v6(src: [u8; 16], dst: [u8; 16], id: u16) -> Vec<u8> {
    let m = vec![128, 0, 0, 0, (id >> 8) as u8, id as u8, 0, 1, 1, 2, 3, 4];
    v6_packet(src, dst, 58, &m, Some(2))
}

pub(super) fn udp_packet_v4(src: [u8; 4], dst: [u8; 4], sport: u16, dport: u16) -> Vec<u8> {
    let payload = b"hi";
    let len = (8 + payload.len()) as u16;
    let mut udp = Vec::with_capacity(len as usize);
    udp.extend_from_slice(&sport.to_be_bytes());
    udp.extend_from_slice(&dport.to_be_bytes());
    udp.extend_from_slice(&len.to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend_from_slice(payload);
    v4_packet(src, dst, 17, &udp)
}

pub(super) fn udp_packet_v6(src: [u8; 16], dst: [u8; 16], sport: u16, dport: u16) -> Vec<u8> {
    let payload = b"hi";
    let len = (8 + payload.len()) as u16;
    let mut udp = Vec::with_capacity(len as usize);
    udp.extend_from_slice(&sport.to_be_bytes());
    udp.extend_from_slice(&dport.to_be_bytes());
    udp.extend_from_slice(&len.to_be_bytes());
    udp.extend_from_slice(&[0, 0]);
    udp.extend_from_slice(payload);
    v6_packet(src, dst, 17, &udp, Some(6))
}

/// An own-address ICMP error sitting behind a far Echo Reply in the host's
/// ICMP queue (followed by another far Echo Reply) must be delivered inside
/// the host and both far Echo Replies must leave in a single poll while the
/// device is free, for both IPv4 and IPv6 on both bare IP and Ethernet.
#[test]
fn own_address_icmp_error_behind_far_reply_drains_in_one_poll() {
    let far4 = [10, 0, 0, 2];
    let taken4 = [10, 99, 0, 3];
    let far6 = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    let taken6 = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3];
    for medium in [Medium::Ip, Medium::Ethernet] {
        for v6 in [false, true] {
            let mut gated = GatedLink {
                link: Link {
                    medium,
                    rx: VecDeque::new(),
                    frame: Vec::new(),
                    sent: Vec::new(),
                },
                full: false,
            };
            let hardware = match medium {
                Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
                Medium::Ip => HardwareAddress::Ip,
            };
            let mut net = Net::builder(hardware, super::secrets_of(1, 1))
                .tcp_capacity(2)
                .udp_capacity(2)
                .build(&mut gated, Instant::ZERO)
                .unwrap();
            net.set_ip_addrs(&[
                Cidr::new(own(false), 24).unwrap(),
                Cidr::new(own(true), 64).unwrap(),
            ])
            .unwrap();
            if !v6 {
                net.set_any_ip(true);
                net.set_routes(&[
                    Route {
                        cidr: Cidr::new(Address::V4([0, 0, 0, 0]), 0).unwrap(),
                        via_router: Address::V4([10, 0, 0, 2]),
                        expires_at: None,
                    },
                    Route {
                        cidr: Cidr::new(Address::V4([10, 99, 0, 3]), 32).unwrap(),
                        via_router: own(false),
                        expires_at: None,
                    },
                ])
                .unwrap();
            } else {
                net.set_routes(&[Route {
                    cidr: Cidr::new(Address::from(Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 0)), 0)
                        .unwrap(),
                    via_router: Address::from(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
                    expires_at: None,
                }])
                .unwrap();
            }
            let at_x = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
            let mut now = 0i64;
            for _ in 0..3000 {
                net.poll(Instant::from_millis(now), &mut gated);
                now += 1;
            }
            if medium == Medium::Ethernet {
                if v6 {
                    gated.link.rx.push_back(ns_from(far6, OWN6));
                } else {
                    gated.link.rx.push_back(arp_request_from(far4, OWN4));
                }
                for _ in 0..5 {
                    net.poll(Instant::from_millis(now), &mut gated);
                    now += 1;
                }
            }
            gated.link.sent.clear();

            if !v6 {
                // IPv4: all three packets arrive and drain in ONE poll.
                gated
                    .link
                    .rx
                    .push_back(frame_v4(medium, echo_request_v4(far4, OWN4, 1)));
                gated
                    .link
                    .rx
                    .push_back(frame_v4(medium, udp_packet_v4(taken4, OWN4, 5000, 9999)));
                gated
                    .link
                    .rx
                    .push_back(frame_v4(medium, echo_request_v4(far4, OWN4, 2)));
                net.poll(Instant::from_millis(now), &mut gated);
            } else {
                // IPv6: queue [far echo reply, error to taken6, far echo reply]
                // while full, then adopt taken6 under any_ip and drain in ONE poll.
                gated.full = true;
                gated
                    .link
                    .rx
                    .push_back(frame_v6(medium, echo_request_v6(far6, OWN6, 1)));
                gated
                    .link
                    .rx
                    .push_back(frame_v6(medium, udp_packet_v6(taken6, OWN6, 5000, 9999)));
                gated
                    .link
                    .rx
                    .push_back(frame_v6(medium, echo_request_v6(far6, OWN6, 2)));
                net.poll(Instant::from_millis(now), &mut gated);
                now += 1;
                assert!(gated.link.sent.is_empty());

                net.set_any_ip(true);
                net.set_routes(&[
                    Route {
                        cidr: Cidr::new(Address::from(Ipv6Addr::new(0, 0, 0, 0, 0, 0, 0, 0)), 0)
                            .unwrap(),
                        via_router: Address::from(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
                        expires_at: None,
                    },
                    Route {
                        cidr: Cidr::new(
                            Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 3)),
                            128,
                        )
                        .unwrap(),
                        via_router: own(true),
                        expires_at: None,
                    },
                ])
                .unwrap();
                gated.full = false;
                net.poll(Instant::from_millis(now), &mut gated);
            }

            let err = net.udp_mut(&at_x).take_error().unwrap();
            let delay = net.poll_delay(Instant::from_millis(now));
            assert_eq!(
                gated.link.sent.len(),
                2,
                "{medium:?} v6={v6}: expected both far echo replies in one poll, got {} frames",
                gated.link.sent.len()
            );
            assert!(
                err.is_some(),
                "{medium:?} v6={v6}: expected own-address Port Unreachable delivered in one poll"
            );
            assert_ne!(
                delay,
                Some(Duration::ZERO),
                "{medium:?} v6={v6}: nothing should remain queued with delay 0 after poll 1"
            );
        }
    }
}

pub(super) fn router_advertisement_eth(cur_hop_limit: u8, mtu: u32) -> Vec<u8> {
    let source: [u8; 16] = [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    let destination: [u8; 16] = [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    let mut icmp = vec![
        134,
        0,
        0,
        0,
        cur_hop_limit,
        0,
        0x07,
        0x08,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
        0,
    ];
    icmp.extend_from_slice(&[5, 1, 0, 0]);
    icmp.extend_from_slice(&mtu.to_be_bytes());
    let mut pkt = v6_packet(source, destination, 58, &icmp, Some(2));
    pkt[7] = 255;
    let mut frame = Vec::with_capacity(14 + pkt.len());
    frame.extend_from_slice(&[0x33, 0x33, 0, 0, 0, 1]);
    frame.extend_from_slice(&PEER_MAC);
    frame.extend_from_slice(&[0x86, 0xdd]);
    frame.extend_from_slice(&pkt);
    frame
}

fn ipv4_fragment_from(
    src: [u8; 4],
    dst: [u8; 4],
    id: u16,
    offset_units: u16,
    more: bool,
    payload: &[u8],
) -> Vec<u8> {
    let total_len = (20 + payload.len()) as u16;
    let flags_frag = (if more { 0x2000u16 } else { 0 }) | (offset_units & 0x1fff);
    let mut pkt = Vec::with_capacity(20 + payload.len());
    pkt.extend_from_slice(&[
        0x45,
        0,
        (total_len >> 8) as u8,
        total_len as u8,
        (id >> 8) as u8,
        id as u8,
        (flags_frag >> 8) as u8,
        flags_frag as u8,
        64,
        17,
        0,
        0,
    ]);
    pkt.extend_from_slice(&src);
    pkt.extend_from_slice(&dst);
    let csum = ipv4_checksum(&pkt[..20]);
    pkt[10] = (csum >> 8) as u8;
    pkt[11] = csum as u8;
    pkt.extend_from_slice(payload);
    pkt
}

/// A local TCP send that drains queued own-address ICMP messages must pass
/// the full socket set so a queued own-address ICMP Time Exceeded belonging
/// to a UDP socket is delivered rather than dropped.
#[test]
fn local_tcp_send_does_not_swallow_queued_udp_icmp_error() {
    let taken4 = [10, 99, 0, 3];
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(medium, &mut link, &mut now);
        // Past the last Router Solicitation (RFC 4861 section 6.3.7: at most
        // three, four seconds apart, the first within one second), so any
        // frame on the link below comes from the expiring fragment.
        run(&mut net, &mut link, &mut now, 7000);
        net.set_reassembly_timeout(Duration::from_secs(1));
        net.set_any_ip(true);
        net.set_routes(&[Route {
            cidr: Cidr::new(Address::V4([10, 99, 0, 3]), 32).unwrap(),
            via_router: own(false),
            expires_at: None,
        }])
        .unwrap();
        run(&mut net, &mut link, &mut now, 5);
        link.sent.clear();

        let udp_sock = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
        let mut listener = net.listen(9090, 1, TCP, TcpOptions::new()).unwrap();
        let client = net
            .connect(
                Endpoint::new(own(false), 9090),
                LocalPort::Any,
                TCP,
                TcpOptions::new(),
            )
            .unwrap();
        let mut server = None;
        for _ in 0..20 {
            run(&mut net, &mut link, &mut now, 1);
            if server.is_none() {
                server = net.accept(&mut listener).unwrap();
            }
            if server.is_some() && net.tcp(&client).status().unwrap().state == State::Established {
                break;
            }
        }
        let server = server.expect("local TCP listener accepts connection");
        assert_eq!(net.tcp(&client).status().unwrap().state, State::Established);
        link.sent.clear();

        // Inject an incomplete first fragment from the host's any_ip address
        // carrying a UDP header from port 5000, leaving the ICMP queue empty.
        let udp_hdr = [
            (5000u16 >> 8) as u8,
            5000u16 as u8,
            (9999u16 >> 8) as u8,
            9999u16 as u8,
            0,
            16,
            0,
            0,
        ];
        link.rx.push_back(frame_v4(
            medium,
            ipv4_fragment_from(taken4, OWN4, 77, 0, true, &udp_hdr),
        ));
        net.poll(Instant::from_millis(now), &mut link);
        link.sent.clear();

        // Queue local TCP data and advance past the reassembly timeout so the
        // fragment expires into an own-address ICMP Time Exceeded right before
        // the local TCP segment is delivered in the same poll.
        assert_eq!(net.tcp_mut(&client).send(b"hello").unwrap(), 5);
        now += 2000;
        net.poll(Instant::from_millis(now), &mut link);
        now += 1;
        net.poll(Instant::from_millis(now), &mut link);

        let err = net.udp_mut(&udp_sock).take_error().unwrap();
        assert!(
            matches!(err, Some(UdpError::Icmp(_))),
            "{medium:?}: local TCP send swallowed UDP's own-address ICMP Time Exceeded (got {err:?})"
        );
        let mut buf = [0u8; 32];
        let n = net.tcp_mut(&server).recv(&mut buf).unwrap();
        assert_eq!(
            &buf[..n],
            b"hello",
            "{medium:?}: local TCP data must arrive"
        );
        assert!(
            link.sent.is_empty(),
            "{medium:?}: unexpected frames on link: {:?}",
            frames(medium, &link.sent)
        );
    }
}

/// An incomplete IPv4 fragment whose source is one of the host's own
/// addresses (taken in under `any_ip`) expiring during egress must not hand
/// the resulting ICMP Time Exceeded to the link or trigger ARP for the host.
#[test]
fn expiring_own_source_fragment_does_not_leak_onto_the_link() {
    let taken4 = [10, 99, 0, 3];
    for medium in [Medium::Ip, Medium::Ethernet] {
        let mut link = Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(medium, &mut link, &mut now);
        // Past the last Router Solicitation (RFC 4861 section 6.3.7: at most
        // three, four seconds apart, the first within one second), so any
        // frame on the link below comes from the expiring fragment.
        run(&mut net, &mut link, &mut now, 7000);
        net.set_reassembly_timeout(Duration::from_secs(1));
        net.set_any_ip(true);
        net.set_routes(&[Route {
            cidr: Cidr::new(Address::V4([10, 99, 0, 3]), 32).unwrap(),
            via_router: own(false),
            expires_at: None,
        }])
        .unwrap();
        run(&mut net, &mut link, &mut now, 5);
        link.sent.clear();

        let udp_sock = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
        let udp_hdr = [
            (5000u16 >> 8) as u8,
            5000u16 as u8,
            (9999u16 >> 8) as u8,
            9999u16 as u8,
            0,
            16,
            0,
            0,
        ];
        link.rx.push_back(frame_v4(
            medium,
            ipv4_fragment_from(taken4, OWN4, 78, 0, true, &udp_hdr),
        ));
        net.poll(Instant::from_millis(now), &mut link);
        link.sent.clear();

        // Expire the fragment during egress with an empty ICMP queue.
        now += 2000;
        net.poll(Instant::from_millis(now), &mut link);
        assert!(
            link.sent.is_empty(),
            "{medium:?}: expiring own-source fragment leaked {} frame(s) onto link: {:?}",
            link.sent.len(),
            frames(medium, &link.sent)
        );

        // Next poll delivers the queued own-address ICMP Time Exceeded locally.
        net.poll(Instant::from_millis(now), &mut link);
        assert!(
            link.sent.is_empty(),
            "{medium:?}: draining own-address ICMP Time Exceeded leaked frames: {:?}",
            frames(medium, &link.sent)
        );
        let err = net.udp_mut(&udp_sock).take_error().unwrap();
        assert!(
            matches!(err, Some(UdpError::Icmp(_))),
            "{medium:?}: expected own-address ICMP Time Exceeded delivered locally, got {err:?}"
        );
    }
}

/// A TCP segment of the peer 10.0.0.2 to port 9090 of `to`.
fn peer_segment(to: [u8; 4], seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let peer = [10, 0, 0, 2];
    let mut tcp = Vec::new();
    tcp.extend(4444u16.to_be_bytes());
    tcp.extend(9090u16.to_be_bytes());
    tcp.extend(seq.to_be_bytes());
    tcp.extend(ack.to_be_bytes());
    tcp.extend([0x50, flags, 0x20, 0, 0, 0, 0, 0]);
    let pseudo = [&peer[..], &to[..], &[0, 6, 0, tcp.len() as u8]].concat();
    let checksum = fold(sum(sum(0, &pseudo), &tcp));
    tcp[16..18].copy_from_slice(&checksum.to_be_bytes());
    v4_packet(peer, to, 6, &tcp)
}

/// A connection has text unacknowledged when the address of its peer becomes
/// one of the host's own. A fragment quoting that text expires in the poll
/// that also delivers, or does not deliver, a UDP datagram to an own address.
/// Either way the poll tells the connection of the Time Exceeded the host
/// sends itself, and leaves nothing to do at its own time. With one
/// connection a poll may leave TCP out of its egress; with more it does not.
#[test]
fn a_poll_that_tells_tcp_of_the_hosts_own_error_leaves_nothing_due() {
    let taken = [10, 99, 0, 3];
    let peer = [10, 0, 0, 2];
    let route = |to: [u8; 4]| Route {
        cidr: Cidr::new(Address::V4([to[0], to[1], to[2], to[3]]), 32).unwrap(),
        via_router: own(false),
        expires_at: None,
    };
    let mut late = Vec::new();
    for (connections, beside) in [(1, false), (1, true), (3, false), (3, true)] {
        let mut link = Link {
            medium: Medium::Ip,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
            .tcp_capacity(connections)
            .udp_capacity(2)
            .build(&mut link, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[Cidr::new(own(false), 24).unwrap()])
            .unwrap();
        net.set_reassembly_timeout(Duration::from_secs(1));
        net.set_any_ip(true);
        net.set_routes(&[route(taken)]).unwrap();
        let sender = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
        let receiver = net.bind_udp(5001, UDP, UdpOptions::new()).unwrap();
        let mut listener = net.listen(9090, 1, TCP, TcpOptions::new()).unwrap();

        // The peer answers late, so the retransmission timer is long.
        link.rx.push_back(peer_segment(taken, 1000, 0, 0x02));
        net.poll(Instant::from_millis(10), &mut link);
        let syn_ack = link.sent.pop().expect("a SYN-ACK leaves");
        let first = u32::from_be_bytes(syn_ack[24..28].try_into().unwrap()).wrapping_add(1);
        link.rx.push_back(peer_segment(taken, 1001, first, 0x10));
        net.poll(Instant::from_millis(900), &mut link);
        let server = net.accept(&mut listener).unwrap().expect("established");
        assert_eq!(net.tcp_mut(&server).send(b"hello").unwrap(), 5);
        net.poll(Instant::from_millis(901), &mut link);
        link.sent.clear();

        // The peer's address becomes the host's own.
        net.set_routes(&[route(taken), route(peer)]).unwrap();
        let mut quoted = Vec::new();
        quoted.extend(9090u16.to_be_bytes());
        quoted.extend(4444u16.to_be_bytes());
        quoted.extend(first.to_be_bytes());
        let mut fragment = v4_packet(taken, peer, 6, &quoted);
        fragment[6] = 0x20;
        fragment[10..12].fill(0);
        let checksum = fold(sum(0, &fragment[..20]));
        fragment[10..12].copy_from_slice(&checksum.to_be_bytes());
        link.rx.push_back(fragment);
        for ms in 902..=910 {
            net.poll(Instant::from_millis(ms), &mut link);
        }

        if beside {
            net.udp_mut(&sender)
                .send_to(b"beside", Endpoint::new(own(false), 5001))
                .unwrap();
        }
        let now = Instant::from_millis(1950);
        net.poll(now, &mut link);
        let mut buf = [0; 16];
        assert_eq!(net.udp_mut(&receiver).recv_from(&mut buf).is_ok(), beside);
        let announced = net.poll_at(now);
        let told = net.tcp_mut(&server).take_error().unwrap();
        if told.is_none_or(|error| error.kind != 11) || announced == Some(now) {
            late.push((connections, beside, told, announced));
        }
        assert!(link.sent.is_empty(), "{:?}", frames(Medium::Ip, &link.sent));
    }
    assert!(late.is_empty(), "not told, or due at once: {late:?}");
}

/// A datagram from an address that `any_ip` takes in earns an error inside the
/// host, which waits behind an Echo Reply whose neighbour is not resolved. The
/// route to that address expires meanwhile, so the error has nowhere to go:
/// the link is asked for no neighbour but the one of the reply.
#[test]
fn an_error_whose_route_expires_while_it_waits_does_not_reach_the_link() {
    let far6 = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    for v6 in [false, true] {
        let mut link = Link {
            medium: Medium::Ethernet,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(Medium::Ethernet, &mut link, &mut now);
        let (taken, cidr, request) = if v6 {
            (
                Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 5)),
                Cidr::new(
                    Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
                    64,
                ),
                frame_v6(Medium::Ethernet, echo_request_v6(far6, OWN6, 1)),
            )
        } else {
            (
                Address::V4([10, 99, 0, 5]),
                Cidr::new(Address::V4([10, 99, 0, 0]), 16),
                frame_v4(Medium::Ethernet, echo_request_v4([10, 0, 0, 2], OWN4, 1)),
            )
        };
        net.set_any_ip(true);
        net.set_routes(&[Route {
            cidr: cidr.unwrap(),
            via_router: own(v6),
            expires_at: Some(Instant::from_millis(now + 100)),
        }])
        .unwrap();
        let sender = net.bind_udp(5000, UDP, UdpOptions::new()).unwrap();
        link.rx.push_back(request);
        net.udp_mut(&sender)
            .send_to(
                b"x",
                UdpMetadata::new(Endpoint::new(own(v6), 9999), Some(taken)),
            )
            .unwrap();
        run(&mut net, &mut link, &mut now, 10_000);
        // Port Unreachable came back at once.
        let (kind, code) = if v6 { (1, 4) } else { (3, 3) };
        assert_eq!(
            net.udp_mut(&sender).take_error().unwrap(),
            Some(UdpError::Icmp(IcmpMessage {
                kind,
                code,
                rest: [0; 4]
            })),
            "v6={v6}"
        );
        // The last octet of the address that each ARP request and each
        // Neighbor Solicitation asks for.
        let asked: Vec<u8> = link
            .sent
            .iter()
            .filter_map(|f| match (f[12], f[13]) {
                (0x08, 0x06) => Some(f[41]),
                (0x86, 0xdd) if f[20] == 58 && f[54] == 135 => Some(f[77]),
                _ => None,
            })
            .collect();
        assert!(!asked.is_empty(), "v6={v6}: the reply asks for its peer");
        assert!(
            asked.iter().all(|&last| last == 2),
            "v6={v6}: the link was asked for {asked:?}"
        );
    }
}

/// A datagram from the link names as its source an address the host takes in
/// under `any_ip`, and earns Port Unreachable. The error waits behind a reply
/// that waits for its neighbor, and the route expires. The host never asks
/// the link for the address.
#[test]
fn an_error_to_a_source_the_host_takes_in_does_not_reach_the_link() {
    let far6 = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    for v6 in [false, true] {
        let mut link = Link {
            medium: Medium::Ethernet,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(Medium::Ethernet, &mut link, &mut now);
        let taken6 = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5];
        let (cidr, request, closed) = if v6 {
            (
                Cidr::new(
                    Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
                    64,
                ),
                frame_v6(Medium::Ethernet, echo_request_v6(far6, OWN6, 1)),
                frame_v6(Medium::Ethernet, udp_packet_v6(taken6, OWN6, 5000, 9999)),
            )
        } else {
            (
                Cidr::new(Address::V4([10, 99, 0, 0]), 16),
                frame_v4(Medium::Ethernet, echo_request_v4([10, 0, 0, 2], OWN4, 1)),
                frame_v4(
                    Medium::Ethernet,
                    udp_packet_v4([10, 99, 0, 5], OWN4, 5000, 9999),
                ),
            )
        };
        net.set_any_ip(true);
        net.set_routes(&[Route {
            cidr: cidr.unwrap(),
            via_router: own(v6),
            expires_at: Some(Instant::from_millis(now + 100)),
        }])
        .unwrap();
        link.rx.push_back(request);
        link.rx.push_back(closed);
        run(&mut net, &mut link, &mut now, 10_000);
        let asked: Vec<u8> = link
            .sent
            .iter()
            .filter_map(|f| match (f[12], f[13]) {
                (0x08, 0x06) => Some(f[41]),
                (0x86, 0xdd) if f[20] == 58 && f[54] == 135 => Some(f[77]),
                _ => None,
            })
            .collect();
        assert!(!asked.is_empty(), "v6={v6}: the reply asks for its peer");
        assert!(
            asked.iter().all(|&last| last == 2),
            "v6={v6}: the link was asked for {asked:?}"
        );
    }
}

/// The first fragment of a datagram names as its source an address the host
/// takes in under `any_ip`, and the rest never comes. Time Exceeded is made
/// behind a reply that waits for its neighbor, one millisecond before the
/// route expires. The host never asks the link for the address.
#[test]
fn a_reassembly_that_times_out_for_a_source_the_host_takes_in_does_not_reach_the_link() {
    let far6 = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    let taken6 = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5];
    for v6 in [false, true] {
        let mut link = Link {
            medium: Medium::Ethernet,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut now = 0;
        let mut net = host(Medium::Ethernet, &mut link, &mut now);
        // RFC 8200 section 4.5 gives an IPv6 reassembly 60 seconds.
        let timeout = if v6 { 60_000 } else { 1000 };
        net.set_reassembly_timeout(Duration::from_secs(1));
        let datagram = [19, 136, 39, 15, 0, 16, 0, 0];
        let (cidr, request, fragment) = if v6 {
            let mut body = vec![17, 0, 0, 1, 0, 0, 0, 7];
            body.extend(datagram);
            (
                Cidr::new(
                    Address::from(Ipv6Addr::new(0xfd00, 0x99, 0, 0, 0, 0, 0, 0)),
                    64,
                ),
                frame_v6(Medium::Ethernet, echo_request_v6(far6, OWN6, 1)),
                frame_v6(Medium::Ethernet, v6_packet(taken6, OWN6, 44, &body, None)),
            )
        } else {
            let packet = ipv4_fragment_from([10, 99, 0, 5], OWN4, 7, 0, true, &datagram);
            (
                Cidr::new(Address::V4([10, 99, 0, 0]), 16),
                frame_v4(Medium::Ethernet, echo_request_v4([10, 0, 0, 2], OWN4, 1)),
                frame_v4(Medium::Ethernet, packet),
            )
        };
        let ends = now + timeout;
        net.set_any_ip(true);
        net.set_routes(&[Route {
            cidr: cidr.unwrap(),
            via_router: own(v6),
            expires_at: Some(Instant::from_millis(ends + 1)),
        }])
        .unwrap();
        link.rx.push_back(fragment);
        run(&mut net, &mut link, &mut now, 1);
        now = ends - 50;
        link.rx.push_back(request);
        run(&mut net, &mut link, &mut now, 10_000);
        let asked: Vec<u8> = link
            .sent
            .iter()
            .filter_map(|f| match (f[12], f[13]) {
                (0x08, 0x06) => Some(f[41]),
                (0x86, 0xdd) if f[20] == 58 && f[54] == 135 => Some(f[77]),
                _ => None,
            })
            .collect();
        assert!(!asked.is_empty(), "v6={v6}: the reply asks for its peer");
        assert!(
            asked.iter().all(|&last| last == 2),
            "v6={v6}: the link was asked for {asked:?}"
        );
    }
}

/// The 64th packet that one poll delivers inside the host is for a closed port, and more wait behind
/// it. The poll stops there, but the error the host owes itself doesn't wait with them. The next poll
/// is due at once.
#[test]
fn an_error_of_the_last_packet_inside_a_poll_is_told_in_that_poll() {
    for v6 in [false, true] {
        let mut link = Link {
            medium: Medium::Ip,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        };
        let mut net = Net::builder(HardwareAddress::Ip, super::secrets_of(1, 1))
            .tcp_capacity(1)
            .udp_capacity(2)
            .build(&mut link, Instant::ZERO)
            .unwrap();
        net.set_ip_addrs(&[
            Cidr::new(own(false), 24).unwrap(),
            Cidr::new(own(true), 64).unwrap(),
        ])
        .unwrap();
        let mut now = 0;
        run(&mut net, &mut link, &mut now, 3000);
        link.sent.clear();
        let sender = net.bind_udp(4000, UDP_128_8192, UdpOptions::new()).unwrap();
        let receiver = net.bind_udp(4001, UDP_128_8192, UdpOptions::new()).unwrap();
        for i in 0u8..70 {
            let port = if i == 63 { 9999 } else { 4001 };
            net.udp_mut(&sender)
                .send_to(&[i], Endpoint::new(own(v6), port))
                .unwrap();
        }
        let arrived = |net: &mut OwnedNet| {
            let mut buf = [0u8; 8];
            let mut count = 0;
            while net.udp_mut(&receiver).recv_from(&mut buf).is_ok() {
                count += 1;
            }
            count
        };
        let t = Instant::from_millis(now);
        net.poll(t, &mut link);
        assert_eq!(arrived(&mut net), 63);
        assert!(net.udp_mut(&sender).take_error().unwrap().is_some());
        assert_eq!(net.poll_at(t), Some(t));

        net.poll(t, &mut link);
        assert_eq!(arrived(&mut net), 6);
        assert!(link.sent.is_empty());
    }
}

/// Ten datagrams to a closed port of the host itself earn ten errors, which
/// never leave it. The next datagram for that port comes from a neighbor, and
/// is answered: errors inside the host take nothing from the ten that the
/// host may send at once.
#[test]
fn errors_inside_the_host_leave_the_rate_of_errors_to_others() {
    let mut link = Link {
        medium: Medium::Ip,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut now = 0;
    let mut net = host(Medium::Ip, &mut link, &mut now);
    let sender = net.bind_udp(5000, UDP_128_8192, UdpOptions::new()).unwrap();
    for _ in 0..10 {
        net.udp_mut(&sender)
            .send_to(b"x", Endpoint::new(own(false), 9999))
            .unwrap();
        run(&mut net, &mut link, &mut now, 1);
        assert_eq!(
            net.udp_mut(&sender).take_error().unwrap(),
            Some(UdpError::Icmp(IcmpMessage {
                kind: 3,
                code: 3,
                rest: [0; 4]
            }))
        );
    }
    let asked = udp_packet_v4([10, 0, 0, 2], OWN4, 5000, 9999);
    link.rx.push_back(frame_v4(Medium::Ip, asked));
    run(&mut net, &mut link, &mut now, 1);
    let errors = link
        .sent
        .iter()
        .filter(|f| f[9] == 1 && f[16..20] == [10, 0, 0, 2] && f[20..22] == [3, 3])
        .count();
    assert_eq!(errors, 1);
}

/// A reply owed to the host itself that a router's smaller MTU outgrows
/// before it goes writes no frame and leaves nothing due.
#[test]
fn a_reply_to_the_host_itself_that_outgrew_the_mtu_leaves_nothing_due() {
    let mut link = Link {
        medium: Medium::Ethernet,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut now = 0;
    let mut net = host(Medium::Ethernet, &mut link, &mut now);
    link.rx.push_back(router_advertisement_eth(64, 1500));
    run(&mut net, &mut link, &mut now, 5);
    link.sent.clear();

    let mut echo = vec![0u8; 1400];
    echo[0] = 128;
    let request = v6_packet(OWN6, OWN6, 58, &echo, Some(2));
    link.rx.push_back(frame_v6(Medium::Ethernet, request));
    link.rx.push_back(router_advertisement_eth(64, 1280));
    net.poll(Instant::from_millis(now), &mut link);
    assert!(
        link.sent.is_empty(),
        "{:?}",
        frames(Medium::Ethernet, &link.sent)
    );
    let due = net.poll_at(Instant::from_millis(now));
    assert!(due.is_none_or(|at| at > Instant::from_millis(now)));
}

/// A link that takes `room` more frames.
pub(super) struct Slow {
    pub(super) link: Link,
    pub(super) room: usize,
}

impl Device for Slow {
    fn receive(&mut self, now: Instant) -> Option<&[u8]> {
        self.link.receive(now)
    }
    fn release(&mut self) {
        self.link.release();
    }
    fn transmit(&mut self, now: Instant, len: usize) -> Option<&mut [u8]> {
        if self.room == 0 {
            return None;
        }
        self.link.transmit(now, len)
    }
    fn send(&mut self) {
        self.room -= 1;
        self.link.send();
    }
    fn capabilities(&self) -> DeviceCapabilities {
        self.link.capabilities()
    }
}

/// How the address of a peer becomes the host's own.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Becomes {
    /// It stays the peer's.
    Nothing,
    /// A route names the host for it, under `any_ip`.
    TakenIn,
    /// The host is given it.
    Held,
}

pub(super) const PEER6: [u8; 16] = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5];

/// The frames that a host leaves for a peer, or that ask the link for it.
/// The reply to the peer's long Echo Request has begun to leave when the
/// peer's address `becomes` the host's own, after `wait` milliseconds, and
/// the reply to a short one waits behind it.
fn left_for_the_peer(medium: Medium, v6: bool, wait: i64, becomes: Becomes) -> Vec<Vec<u8>> {
    let mut slow = Slow {
        link: Link {
            medium,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        },
        room: usize::MAX,
    };
    let mut net = Net::builder(
        match medium {
            Medium::Ip => HardwareAddress::Ip,
            Medium::Ethernet => HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
        },
        super::secrets_of(1, 1),
    )
    .udp_capacity(1)
    .packet_bytes(4000)
    .build(&mut slow, Instant::ZERO)
    .unwrap();
    let addresses = [
        Cidr::new(own(false), 24).unwrap(),
        Cidr::new(own(true), 64).unwrap(),
    ];
    net.set_ip_addrs(&addresses).unwrap();
    let (peer, router, whole) = if v6 {
        (
            Address::V6(PEER6),
            Address::from(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 2)),
            128,
        )
    } else {
        (Address::V4([10, 99, 0, 5]), Address::V4([10, 0, 0, 2]), 32)
    };
    let route = |via_router| Route {
        cidr: Cidr::new(peer, whole).unwrap(),
        via_router,
        expires_at: None,
    };
    net.set_routes(&[route(router)]).unwrap();
    // The router says where it is.
    let mut from6 = OWN6;
    from6[15] = 2;
    let hello = if v6 {
        ns_from(from6, OWN6)
    } else {
        arp_request_from([10, 0, 0, 2], OWN4)
    };
    for now in 0..20_000 {
        if now == 19_900 && medium == Medium::Ethernet {
            slow.link.rx.push_back(hello.clone());
        }
        net.poll(Instant::from_millis(now), &mut slow);
    }
    slow.link.sent.clear();
    slow.room = 1;
    let short = if v6 {
        frame_v6(Medium::Ethernet, echo_request_v6(PEER6, OWN6, 7))
    } else {
        frame_v4(Medium::Ethernet, echo_request_v4([10, 99, 0, 5], OWN4, 7))
    };
    for frame in long_echo_request(v6).into_iter().chain([short]) {
        slow.link.rx.push_back(match medium {
            Medium::Ip => frame[14..].to_vec(),
            Medium::Ethernet => frame,
        });
    }
    let change = 20_000 + wait;
    for now in 20_000..change {
        net.poll(Instant::from_millis(now), &mut slow);
    }
    assert_eq!(slow.link.sent.len(), 1, "one fragment left");
    match becomes {
        Becomes::Nothing => {}
        Becomes::TakenIn => {
            net.set_routes(&[route(own(v6))]).unwrap();
            net.set_any_ip(true);
        }
        Becomes::Held => {
            let [four, six] = addresses;
            net.set_ip_addrs(&[four, six, Cidr::new(peer, whole).unwrap()])
                .unwrap();
        }
    }
    slow.room = usize::MAX;
    for now in change..change + 5_000 {
        if now == change + 500 && medium == Medium::Ethernet {
            slow.link.rx.push_back(hello.clone());
        }
        net.poll(Instant::from_millis(now), &mut slow);
    }
    let ip = if medium == Medium::Ip { 0 } else { 14 };
    let to_peer = |frame: &Vec<u8>| {
        let packet = &frame[ip..];
        if ip != 0 && frame[12..14] == [8, 6] {
            packet[24..28] == [10, 99, 0, 5]
        } else if packet[0] >> 4 == 4 {
            packet[16..20] == [10, 99, 0, 5]
        } else {
            // A question for the peer, but not the host's own check that no
            // other host has the address (RFC 4862 section 5.4.2).
            let asks = packet[6] == 58 && packet[40] == 135 && packet[48..64] == PEER6;
            packet[24..40] == PEER6 || asks && packet[8..24] != [0; 16]
        }
    };
    slow.link.sent.into_iter().filter(to_peer).collect()
}

/// A datagram that has begun to leave on the link goes on there when its
/// destination becomes the host's own, as in Linux, where the route is chosen
/// before the datagram is cut: the receiver of the first fragment gets the
/// rest. The link is never asked for the address, and a reply that has not
/// begun to leave stays inside the host.
#[test]
fn a_datagram_that_has_begun_to_leave_goes_on_to_the_link() {
    for medium in [Medium::Ip, Medium::Ethernet] {
        for v6 in [false, true] {
            for wait in [10, 200_000] {
                let all = left_for_the_peer(medium, v6, wait, Becomes::Nothing);
                let [first, second, _] = &all[..] else {
                    panic!("{medium:?} v6={v6} wait={wait}: {}", all.len());
                };
                for becomes in [Becomes::TakenIn, Becomes::Held] {
                    let mut left = left_for_the_peer(medium, v6, wait, becomes);
                    if v6 && becomes == Becomes::Held {
                        // The address is not the host's before Duplicate
                        // Address Detection ends, so the short reply may leave.
                        left.truncate(2);
                    }
                    assert!(
                        left == [first.clone(), second.clone()],
                        "{medium:?} v6={v6} wait={wait} {becomes:?}: {:?}",
                        left.iter().map(Vec::len).collect::<Vec<_>>()
                    );
                }
            }
        }
    }
}

/// An own-address UDP datagram and TCP segment accepted by IP must still be
/// delivered inside the host even when the outside link's IPv6 MTU has been
/// lowered below the packet length by a Router Advertisement whose notice
/// did not reach IP.
#[test]
fn own_address_sends_ignore_outside_link_mtu_after_router_advertisement() {
    let mut link = Link {
        medium: Medium::Ethernet,
        rx: VecDeque::new(),
        frame: Vec::new(),
        sent: Vec::new(),
    };
    let mut now = 0;
    let mut net = host(Medium::Ethernet, &mut link, &mut now);

    // Install fe80::1 as the known default router first.
    link.rx.push_back(router_advertisement_eth(64, 1500));
    run(&mut net, &mut link, &mut now, 5);
    link.sent.clear();

    // Bind local IPv6 UDP sockets and establish a local IPv6 TCP connection.
    let udp_a = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
    let udp_b = net.bind_udp(4001, UDP, UdpOptions::new()).unwrap();
    let mut listener = net.listen(8080, 1, TCP, TcpOptions::new()).unwrap();
    let client = net
        .connect(
            Endpoint::new(own(true), 8080),
            LocalPort::Any,
            TCP,
            TcpOptions::new(),
        )
        .unwrap();
    let mut server = None;
    for _ in 0..20 {
        run(&mut net, &mut link, &mut now, 1);
        if server.is_none() {
            server = net.accept(&mut listener).unwrap();
        }
        if server.is_some() && net.tcp(&client).status().unwrap().state == State::Established {
            break;
        }
    }
    let server = server.expect("local IPv6 TCP listener accepts connection");
    assert_eq!(net.tcp(&client).status().unwrap().state, State::Established);
    link.sent.clear();

    // Fill the link's upward parameter queue with 1500-byte link notices from
    // the same router, then lower the outside link's IPv6 MTU to 1280 so the
    // link sees 1280 while IP still holds 1500.
    for i in 0..16 {
        let hop = if i % 2 == 0 { 65 } else { 64 };
        link.rx.push_back(router_advertisement_eth(hop, 1500));
    }
    link.rx.push_back(router_advertisement_eth(65, 1280));
    net.poll(Instant::from_millis(now), &mut link);
    now += 1;
    link.sent.clear();

    // Send a 1300-byte UDP datagram (1348-byte IPv6 packet) and a 1400-byte
    // TCP write (1460-byte IPv6 packet) to the host's own IPv6 address.
    let udp_payload = vec![0x5au8; 1300];
    net.udp_mut(&udp_a)
        .send_to(&udp_payload, Endpoint::new(own(true), 4001))
        .unwrap();
    let tcp_payload = vec![0xa5u8; 1400];
    assert_eq!(net.tcp_mut(&client).send(&tcp_payload).unwrap(), 1400);

    run(&mut net, &mut link, &mut now, 20);

    let mut udp_buf = vec![0u8; 1500];
    let udp_read = net.udp_mut(&udp_b).recv_from(&mut udp_buf);
    let udp_err = net.udp_mut(&udp_a).take_error().unwrap();
    assert!(
        udp_err.is_none(),
        "local IPv6 UDP send was refused by the outside link MTU: {udp_err:?}"
    );
    let (n, from) = udp_read.expect("local IPv6 UDP datagram must arrive inside the host");
    assert_eq!(&udp_buf[..n], udp_payload.as_slice());
    assert_eq!(from.endpoint(), Endpoint::new(own(true), 4000));

    let mut tcp_got = Vec::new();
    let mut tcp_buf = [0u8; 2048];
    while let Ok(n) = net.tcp_mut(&server).recv(&mut tcp_buf) {
        if n == 0 {
            break;
        }
        tcp_got.extend_from_slice(&tcp_buf[..n]);
    }
    assert_eq!(
        tcp_got, tcp_payload,
        "local IPv6 TCP stream must arrive inside the host"
    );
    assert!(
        link.sent.is_empty(),
        "local IPv6 sends must not write frames to the link: {}",
        link.sent.len()
    );
}
