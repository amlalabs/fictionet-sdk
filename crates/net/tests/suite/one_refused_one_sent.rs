//! In one poll IP refuses one unit and sends another. Each has its own answer:
//! the frame that goes out is the whole unit that was sent, the transport of
//! the refused one learns it, and no other socket does (RFC 1122 section 3.4:
//! IP's SEND returns an error to the caller; section 4.1.4). Linux answers each
//! send by itself too.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::address::{HardwareAddress, Ipv6Address};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{SendRefusal, UdpBuffers, UdpError, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpStream, UdpSocket};

const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(16384).send_bytes(16384);
const UDP: UdpBuffers = UdpBuffers::new().datagrams(4).bytes(8192);

/// A bare IP link that keeps the packets sent.
#[derive(Default)]
struct Link {
    waiting: Vec<Vec<u8>>,
    frame: Vec<u8>,
    sent: Vec<Vec<u8>>,
}

impl Device for Link {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        if self.waiting.is_empty() {
            return None;
        }
        self.frame = self.waiting.remove(0);
        Some(&self.frame)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.frame = vec![0; len];
        Some(&mut self.frame)
    }
    fn send(&mut self) {
        self.sent.push(core::mem::take(&mut self.frame));
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

fn on_link(v6: bool, last: u8) -> Address {
    if v6 {
        Address::from(Ipv6Address::new(0xfd00, 0, 0, 0, 0, 0, 0, u16::from(last)))
    } else {
        Address::V4([10, 0, 0, last])
    }
}

fn far(v6: bool) -> Address {
    if v6 {
        Address::from(Ipv6Address::new(0xfd01, 0, 0, 0, 0, 0, 0, 9))
    } else {
        Address::V4([192, 0, 2, 9])
    }
}

fn octets(address: Address) -> Vec<u8> {
    match address {
        Address::V4(a) => a.to_vec(),
        Address::V6(a) => a.to_vec(),
    }
}

/// A TCP segment or UDP datagram of a packet sent.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Unit {
    protocol: u8,
    from: Vec<u8>,
    to: Vec<u8>,
    octets: Vec<u8>,
}

impl Unit {
    fn of(packet: &[u8]) -> Self {
        if packet[0] >> 4 == 6 {
            Self {
                protocol: packet[6],
                from: packet[8..24].to_vec(),
                to: packet[24..40].to_vec(),
                octets: packet[40..].to_vec(),
            }
        } else {
            Self {
                protocol: packet[9],
                from: packet[12..16].to_vec(),
                to: packet[16..20].to_vec(),
                octets: packet[20..].to_vec(),
            }
        }
    }

    fn port(&self) -> u16 {
        u16::from_be_bytes([self.octets[2], self.octets[3]])
    }

    fn sequence(&self) -> [u8; 4] {
        self.octets[4..8].try_into().unwrap()
    }
}

/// The TCP segments and UDP datagrams sent, taken.
fn units(link: &mut Link) -> Vec<Unit> {
    let mut units: Vec<_> = link.sent.drain(..).map(|p| Unit::of(&p)).collect();
    units.retain(|u| u.protocol == 6 || u.protocol == 17);
    units
}

fn host(v6: bool, last: u8, link: &mut Link) -> OwnedNet {
    let mut net = Net::builder(
        HardwareAddress::Ip,
        super::secrets_of(u64::from(last), last),
    )
    .tcp_capacity(3)
    .udp_capacity(3)
    .build(link, Instant::ZERO)
    .unwrap();
    let prefix = if v6 { 64 } else { 24 };
    net.set_ip_addrs(&[Cidr::new(on_link(v6, last), prefix).unwrap()])
        .unwrap();
    net
}

fn gateway(v6: bool) -> Route {
    match on_link(v6, 2) {
        Address::V4(a) => Route::new_ipv4_gateway(a.into()),
        Address::V6(a) => Route::new_ipv6_gateway(a.into()),
    }
}

/// What a program has queued.
#[derive(Debug)]
enum Queued {
    Tcp(TcpStream),
    Udp(UdpSocket),
}

const NEAR_PORT: u16 = 80;
const FAR_PORT: u16 = 81;

fn queue(net: &mut OwnedNet, tcp: bool, to: Endpoint) -> Queued {
    if tcp {
        return Queued::Tcp(
            net.connect(to, LocalPort::Any, TCP, TcpOptions::new())
                .unwrap(),
        );
    }
    let socket = net
        .bind_udp(to.port + 1000, UDP, UdpOptions::new())
        .unwrap();
    net.udp_mut(&socket).send_to(b"unit", to).unwrap();
    Queued::Udp(socket)
}

fn error_of(net: &mut OwnedNet, queued: &Queued) -> Option<UdpError> {
    match queued {
        Queued::Tcp(stream) => {
            assert_eq!(net.tcp(stream).status().unwrap().state, State::SynSent);
            net.tcp_mut(stream)
                .take_error()
                .unwrap()
                .map(UdpError::Icmp)
        }
        Queued::Udp(socket) => net.udp_mut(socket).take_error().unwrap(),
    }
}

/// The unit is the SYN, or the datagram, queued to `to`.
fn is_unit(unit: &Unit, tcp: bool, v6: bool, to: Address, port: u16) {
    assert_eq!(unit.from, octets(on_link(v6, 1)));
    assert_eq!(unit.to, octets(to));
    assert_eq!(unit.port(), port);
    if tcp {
        assert_eq!(unit.protocol, 6);
        assert_eq!(unit.octets[13] & 0x3f, 2, "a SYN alone");
    } else {
        assert_eq!(unit.protocol, 17);
        assert_eq!(&unit.octets[8..], b"unit");
    }
}

#[test]
fn a_unit_without_a_route_is_refused_and_the_other_goes() {
    for v6 in [false, true] {
        for (near_tcp, far_tcp) in [(true, true), (false, true), (true, false), (false, false)] {
            for far_first in [false, true] {
                let case = format!(
                    "IPv6 {v6}, near TCP {near_tcp}, far TCP {far_tcp}, far first {far_first}"
                );
                let mut link = Link::default();
                let mut net = host(v6, 1, &mut link);
                for ms in 0..10 {
                    net.poll(Instant::from_millis(ms), &mut link);
                }
                net.set_routes(&[gateway(v6)]).unwrap();
                let near_to = Endpoint::new(on_link(v6, 2), NEAR_PORT);
                let far_to = Endpoint::new(far(v6), FAR_PORT);
                let (near, refused) = if far_first {
                    let refused = queue(&mut net, far_tcp, far_to);
                    (queue(&mut net, near_tcp, near_to), refused)
                } else {
                    let near = queue(&mut net, near_tcp, near_to);
                    (near, queue(&mut net, far_tcp, far_to))
                };
                net.set_routes(&[]).unwrap();
                units(&mut link);
                net.poll(Instant::from_millis(10), &mut link);

                let sent = units(&mut link);
                assert_eq!(sent.len(), 1, "{case}: {sent:?}");
                is_unit(&sent[0], near_tcp, v6, on_link(v6, 2), NEAR_PORT);
                assert_eq!(error_of(&mut net, &near), None, "{case}");
                let told = error_of(&mut net, &refused);
                let why = (!far_tcp).then_some(UdpError::Refused(SendRefusal::NoRoute));
                assert_eq!(told, why, "{case}");

                // The refused SYN goes once there is a route. The one that
                // went is only sent again.
                net.set_routes(&[gateway(v6)]).unwrap();
                for ms in 11..1500 {
                    net.poll(Instant::from_millis(ms), &mut link);
                }
                let later = units(&mut link);
                let (to_far, to_near): (Vec<_>, Vec<_>) =
                    later.iter().partition(|u| u.to == octets(far(v6)));
                assert_eq!(!to_far.is_empty(), far_tcp, "{case}: {later:?}");
                for unit in to_far {
                    is_unit(unit, true, v6, far(v6), FAR_PORT);
                }
                for unit in to_near {
                    assert!(near_tcp, "{case}");
                    is_unit(unit, true, v6, on_link(v6, 2), NEAR_PORT);
                    assert_eq!(unit.sequence(), sent[0].sequence(), "{case}");
                }
            }
        }
    }
}

fn sum(octets: &[u8]) -> u32 {
    octets
        .chunks(2)
        .map(|w| u32::from(w[0]) << 8 | u32::from(*w.get(1).unwrap_or(&0)))
        .sum()
}

fn checksum(mut sum: u32) -> [u8; 2] {
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    (!(sum as u16)).to_be_bytes()
}

/// The router's word that `packet` was too long for the path (RFC 1191
/// section 4, RFC 4443 section 3.2).
fn too_big(v6: bool, packet: &[u8], mtu: u16) -> Vec<u8> {
    let (from, to) = (octets(on_link(v6, 2)), octets(on_link(v6, 1)));
    let quoted = &packet[..packet.len().min(if v6 { 1232 } else { 28 })];
    let mut icmp = if v6 { vec![2, 0] } else { vec![3, 4] };
    icmp.extend_from_slice(&[0, 0, 0, 0]);
    icmp.extend_from_slice(&mtu.to_be_bytes());
    icmp.extend_from_slice(quoted);
    let length = (icmp.len() as u16).to_be_bytes();
    let mut p = if v6 {
        let pseudo = sum(&from) + sum(&to) + sum(&length) + 58;
        let c = checksum(sum(&icmp) + pseudo);
        icmp[2..4].copy_from_slice(&c);
        vec![0x60, 0, 0, 0, length[0], length[1], 58, 64]
    } else {
        let c = checksum(sum(&icmp));
        icmp[2..4].copy_from_slice(&c);
        let total = (20 + icmp.len() as u16).to_be_bytes();
        vec![0x45, 0, total[0], total[1], 0, 0, 0, 0, 64, 1, 0, 0]
    };
    p.extend_from_slice(&from);
    p.extend_from_slice(&to);
    if !v6 {
        let c = checksum(sum(&p));
        p[10..12].copy_from_slice(&c);
    }
    p.extend_from_slice(&icmp);
    p
}

/// Runs both hosts on a link that loses nothing.
fn exchange(a: &mut (OwnedNet, Link), b: &mut (OwnedNet, Link), now: &mut i64) {
    for _ in 0..100 {
        a.0.poll(Instant::from_millis(*now), &mut a.1);
        b.1.waiting.append(&mut a.1.sent);
        b.0.poll(Instant::from_millis(*now), &mut b.1);
        a.1.waiting.append(&mut b.1.sent);
        *now += 10;
    }
}

/// The error of an earlier datagram tells IP that the path is narrower than
/// the segments TCP makes for it. In that poll a datagram to another host goes.
#[test]
fn a_segment_too_long_for_its_path_is_cut_and_the_other_unit_goes() {
    const MTU: u16 = 1300;
    for v6 in [false, true] {
        let [mut a, mut b] = [1, 2].map(|last| {
            let mut link = Link::default();
            (host(v6, last, &mut link), link)
        });
        let mut now = 0;
        let mut listener = b.0.listen(NEAR_PORT, 1, TCP, TcpOptions::new()).unwrap();
        let peer = Endpoint::new(on_link(v6, 2), NEAR_PORT);
        let stream =
            a.0.connect(peer, LocalPort::Any, TCP, TcpOptions::new())
                .unwrap();
        exchange(&mut a, &mut b, &mut now);
        let server = b.0.accept(&mut listener).unwrap().expect("the connection");

        let probe = a.0.bind_udp(2000, UDP, UdpOptions::new()).unwrap();
        let to = Endpoint::new(on_link(v6, 2), 2001);
        a.0.udp_mut(&probe).send_to(&[7; 1400], to).unwrap();
        a.0.poll(Instant::from_millis(now), &mut a.1);
        let probed = a.1.sent.pop().expect("the long datagram");
        a.1.waiting.push(too_big(v6, &probed, MTU));

        let data: Vec<u8> = (0..4000u32).map(|n| (n % 251) as u8).collect();
        assert_eq!(a.0.tcp_mut(&stream).send(&data), Ok(data.len()));
        let other = Endpoint::new(on_link(v6, 3), FAR_PORT);
        let socket = queue(&mut a.0, false, other);
        a.0.poll(Instant::from_millis(now), &mut a.1);
        let packets = a.1.sent.clone();
        let sent = units(&mut a.1);
        let (datagrams, segments): (Vec<_>, Vec<_>) = sent.iter().partition(|u| u.protocol == 17);
        assert_eq!(datagrams.len(), 1, "IPv6 {v6}");
        is_unit(datagrams[0], false, v6, on_link(v6, 3), FAR_PORT);
        assert_eq!(error_of(&mut a.0, &socket), None);
        assert!(!segments.is_empty(), "IPv6 {v6}");
        assert!(packets.iter().all(|p| p.len() <= usize::from(MTU)));

        a.1.sent = packets;
        a.1.sent.retain(|p| Unit::of(p).protocol == 6);
        b.1.waiting.append(&mut a.1.sent);
        exchange(&mut a, &mut b, &mut now);
        let mut read = vec![0; 8000];
        let n = b.0.tcp_mut(&server).recv(&mut read).unwrap();
        assert_eq!(&read[..n], &data[..], "IPv6 {v6}");
    }
}
