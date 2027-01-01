//! The reset of an old connection leaves before the SYN, or the SYN,ACK, of
//! the next one on the same pair, when both go to the same next hop. After a
//! Redirect for one type of service (RFC 792) they may go by two routers.
//! Then no order holds on the way, and neither waits for the other.

use core::net::Ipv6Addr;

use core::time::Duration;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_interface_byte_stream::socket::TcpSocketFacade;
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::socket::tcp::{State, TcpOptions};
use fictionet_net::socket::udp::UdpOptions;
use fictionet_net::{Net, OwnedNet, Route, TcpStream};

use super::memory::{tcp_of, udp_of};
use super::no_neighbour_place_free::{frames, on_link, put};
use super::pair::{ipv4, ones};
use super::support::fixed_pipe::FixedPipe;

const SYN: u8 = 0x02;
const RST: u8 = 0x04;
const SYN_ACK: u8 = 0x12;
const ACK: u8 = 0x10;

/// The types of service of the old connection and of the next one.
const OLD: u8 = 0x10;
const NEXT: u8 = 0;

/// The port of host 1, and that of the peer.
const PORT: u16 = 5000;
const PEER_PORT: u16 = 80;

/// The peer, behind a router.
fn peer(v6: bool) -> Endpoint {
    let address = if v6 {
        Address::from(Ipv6Addr::new(0xfd99, 0, 0, 0, 0, 0, 0, 5))
    } else {
        Address::V4([10, 99, 0, 5])
    };
    Endpoint::new(address, PEER_PORT)
}

fn octets(address: Address) -> Vec<u8> {
    match address {
        Address::V4(a) => a.to_vec(),
        Address::V6(a) => a.to_vec(),
    }
}

/// The host `last`, whose addresses the network has tested.
fn host(last: u8, port: &mut FixedPipe) -> OwnedNet {
    let hardware = HardwareAddress::Ethernet(EthernetAddress([2, 0, 0, 0, 0, last]));
    let mut net = Net::builder(hardware, super::secrets_of(u64::from(last), last))
        .build(port, Time::ZERO)
        .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(on_link(false, last), 24).unwrap(),
        Cidr::new(on_link(true, last), 64).unwrap(),
    ])
    .unwrap();
    net
}

/// Host 1, the wire at its port, and the time.
struct Host {
    v6: bool,
    /// The last octet of the address of its own that the peer writes to.
    own: u8,
    net: OwnedNet,
    port: FixedPipe,
    wire: FixedPipe,
    now: Time,
}

impl Host {
    fn new(v6: bool) -> Self {
        let (mut port, wire) = FixedPipe::pair();
        let net = host(1, &mut port);
        let mut host = Self {
            v6,
            own: 1,
            net,
            port,
            wire,
            now: Time::ZERO,
        };
        while host.now < Time::from_millis(20_000) {
            host.net.poll(host.now, &mut host.port);
            drop(frames(&mut host.wire));
            host.now = host.now + Duration::from_millis(100);
        }
        host.route_by(2);
        host
    }

    fn route_by(&mut self, router: u8) {
        let peer = peer(self.v6).address;
        self.net
            .set_routes(&[Route {
                cidr: Cidr::new(peer, if self.v6 { 128 } else { 32 }).unwrap(),
                via_router: on_link(self.v6, router),
                expires_at: None,
            }])
            .unwrap();
    }

    /// A packet with the type of service `service` comes from the router 2. The
    /// network polls, and sends the peer segments: the router each goes to, its
    /// flags, and the frame.
    fn hears(
        &mut self,
        protocol: u8,
        service: u8,
        from: Address,
        mut body: Vec<u8>,
    ) -> Vec<(u8, u8, Vec<u8>)> {
        let to = octets(on_link(self.v6, self.own));
        let from = octets(from);
        let length = (body.len() as u16).to_be_bytes();
        let check = match protocol {
            6 => 16,
            _ => 2,
        };
        let sum = if protocol == 1 {
            ones(&[&body])
        } else {
            ones(&[&from, &to, &[0, protocol], &length, &body])
        };
        body[check..check + 2].copy_from_slice(&sum.to_be_bytes());
        let mut frame = vec![2, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 2];
        if self.v6 {
            frame.extend([0x86, 0xdd, 0x60 | service >> 4, service << 4, 0, 0]);
            frame.extend([length[0], length[1], protocol, 255]);
            frame.extend(from);
            frame.extend(to);
        } else {
            frame.extend([8, 0]);
            let (from, to) = (from.try_into().unwrap(), to.try_into().unwrap());
            let mut head = ipv4(protocol, 1, 0, from, to, 20 + body.len());
            head[1] = service;
            head[10..12].fill(0);
            let sum = ones(&[&head]);
            head[10..12].copy_from_slice(&sum.to_be_bytes());
            frame.extend(head);
        }
        frame.extend(body);
        frame.resize(frame.len().max(60), 0);
        put(&mut self.wire, &frame);
        self.sends()
    }

    fn sends(&mut self) -> Vec<(u8, u8, Vec<u8>)> {
        self.net.poll(self.now, &mut self.port);
        let to = octets(peer(self.v6).address);
        let (destination, tcp) = if self.v6 { (38, 54) } else { (30, 34) };
        frames(&mut self.wire)
            .into_iter()
            .filter(|f| f.get(destination..tcp) == Some(&to[..]))
            .map(|f| (f[5], f[tcp + 13] & 0x3f, f))
            .collect()
    }

    /// The router names its link address.
    fn router_answers(&mut self, router: u8) -> Vec<(u8, u8, Vec<u8>)> {
        let station = [2, 0, 0, 0, 1, router];
        if self.v6 {
            let mut body = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
            body.extend(octets(on_link(true, router)));
            body.extend([2, 1]);
            body.extend(station);
            return self.hears(58, 0, on_link(true, router), body);
        }
        put(&mut self.wire, &super::ninth_lookup::reply(router, station));
        self.sends()
    }

    /// The peer sends a segment without text.
    fn peer_sends(&mut self, flags: u8, seq: u32, ack: u32) -> Vec<(u8, u8, Vec<u8>)> {
        self.peer_sends_with(0, flags, seq, ack)
    }

    /// The same, with the type of service `service`.
    fn peer_sends_with(
        &mut self,
        service: u8,
        flags: u8,
        seq: u32,
        ack: u32,
    ) -> Vec<(u8, u8, Vec<u8>)> {
        let mut segment = Vec::new();
        segment.extend(PEER_PORT.to_be_bytes());
        segment.extend(PORT.to_be_bytes());
        segment.extend(seq.to_be_bytes());
        segment.extend(ack.to_be_bytes());
        segment.extend([0x50, flags, 64, 0, 0, 0, 0, 0]);
        self.hears(6, service, peer(self.v6).address, segment)
    }

    /// The router 2 sends what is like `sent` by the router 4 (RFC 792).
    fn redirected(&mut self, sent: &[u8]) {
        let mut body = vec![5, 1, 0, 0, 10, 0, 0, 4];
        body.extend(&sent[14..42]);
        assert_eq!(ways(&self.hears(1, 0, on_link(false, 2), body)), []);
    }
}

/// The router and the flags of each segment.
fn ways(sent: &[(u8, u8, Vec<u8>)]) -> Vec<(u8, u8)> {
    sent.iter()
        .map(|&(router, flags, _)| (router, flags))
        .collect()
}

/// The sequence number of the segment in `frame`.
fn number(v6: bool, frame: &[u8]) -> u32 {
    let at = if v6 { 58 } else { 38 };
    u32::from_be_bytes(frame[at..at + 4].try_into().unwrap())
}

/// Host 1 has a connection to the peer by the router 2, with the type of
/// service `OLD`. It dialled, or it listened and listens again with `next`.
/// The last is a segment it sent.
fn connected(v6: bool, dials: bool, next: u8) -> (Host, TcpStream, Vec<u8>) {
    let mut host = Host::new(v6);
    if dials {
        let old = host
            .net
            .connect(peer(v6), PORT, tcp_of(4096), TcpOptions::new().tos(OLD))
            .unwrap();
        assert_eq!(ways(&host.sends()), []);
        let syn = host.router_answers(2);
        assert_eq!(ways(&syn), [(2, SYN)]);
        let ack = number(v6, &syn[0].2) + 1;
        assert_eq!(ways(&host.peer_sends(SYN_ACK, 1, ack)), [(2, ACK)]);
        return (host, old, syn[0].2.clone());
    }
    let mut listener = host
        .net
        .listen(PORT, 1, tcp_of(4096), TcpOptions::new().tos(OLD))
        .unwrap();
    assert_eq!(ways(&host.peer_sends(SYN, 1, 0)), []);
    let answer = host.router_answers(2);
    assert_eq!(ways(&answer), [(2, SYN_ACK)]);
    let ack = number(v6, &answer[0].2) + 1;
    assert_eq!(ways(&host.peer_sends(ACK, 2, ack)), []);
    let old = host.net.accept(&mut listener).unwrap().unwrap();
    host.net.close(listener).unwrap();
    let _next = host
        .net
        .listen(PORT, 1, tcp_of(4096), TcpOptions::new().tos(next))
        .unwrap();
    (host, old, answer[0].2.clone())
}

/// The program aborts the old connection, whose reset waits for the router 4,
/// and the pair is opened again. The flags of the segment that opens it.
fn opened_again(
    host: &mut Host,
    old: &TcpStream,
    dials: bool,
    next: u8,
) -> (u8, Vec<(u8, u8, Vec<u8>)>) {
    host.net.tcp_mut(old).abort();
    assert_eq!(ways(&host.sends()), []);
    if dials {
        let options = TcpOptions::new().tos(next);
        let _new = host
            .net
            .connect(peer(host.v6), PORT, tcp_of(4096), options)
            .unwrap();
        (SYN, host.sends())
    } else {
        (SYN_ACK, host.peer_sends(SYN, 1_000_000, 0))
    }
}

/// Both go by the router 4, with one type of service or two. Neither goes
/// before the router names its link address, and then the reset is first.
#[test]
fn the_reset_leaves_first_by_one_router() {
    for (v6, dials) in [(false, true), (false, false), (true, true), (true, false)] {
        for next in [OLD, NEXT] {
            let case = format!("v6={v6} dials={dials} next={next}");
            let (mut host, old, _) = connected(v6, dials, next);
            host.route_by(4);
            let (opens, sent) = opened_again(&mut host, &old, dials, next);
            assert_eq!(ways(&sent), [], "{case}");
            assert_eq!(
                ways(&host.router_answers(4)),
                [(4, RST), (4, opens)],
                "{case}"
            );
        }
    }
}

/// A Redirect sends the type of service of the old connection by the router 4.
/// The next connection has another, whose way is still by the router 2: it
/// opens at once, though the router 4 is silent.
#[test]
fn a_silent_router_of_the_reset_stops_no_syn_by_another() {
    for dials in [true, false] {
        let (mut host, old, sent) = connected(false, dials, NEXT);
        host.redirected(&sent);
        let (opens, sent) = opened_again(&mut host, &old, dials, NEXT);
        assert_eq!(ways(&sent), [(2, opens)], "dials={dials}");
        assert_eq!(ways(&host.router_answers(4)), [(4, RST)], "dials={dials}");
    }
}

/// A reset of the old connection that comes after the SYN of the next one does
/// not end it: its number is not the one that the peer expects (RFC 5961
/// section 3.2), wherever in the handshake it comes.
#[test]
fn a_reset_that_comes_late_does_not_end_the_next_connection() {
    for late in 0..8 {
        let (mut port1, mut port2) = FixedPipe::pair();
        let (mut one, mut two) = (host(1, &mut port1), host(2, &mut port2));
        let mut listener = two
            .listen(PEER_PORT, 1, tcp_of(4096), TcpOptions::new())
            .unwrap();
        let _second = two
            .listen(PEER_PORT, 1, tcp_of(4096), TcpOptions::new())
            .unwrap();
        let server = Endpoint::new(on_link(false, 2), PEER_PORT);
        let old = one
            .connect(server, PORT, tcp_of(4096), TcpOptions::new())
            .unwrap();
        let mut now = Time::ZERO;
        for _ in 0..100 {
            one.poll(now, &mut port1);
            two.poll(now, &mut port2);
            now = now + Duration::from_millis(10);
        }
        let kept = two.accept(&mut listener).unwrap().unwrap();
        one.abort(old).unwrap();
        one.poll(now, &mut port1);
        let reset = frames(&mut port2);
        assert!(reset.len() == 1 && reset[0][47] & RST != 0);
        let new = one
            .connect(server, PORT, tcp_of(4096), TcpOptions::new())
            .unwrap();
        for step in 0..800 {
            one.poll(now, &mut port1);
            if step == late {
                put(&mut port1, &reset[0]);
            }
            two.poll(now, &mut port2);
            now = now + Duration::from_millis(10);
        }
        let state = one.tcp(&new).status().unwrap().state;
        assert_eq!(state, State::Established, "late={late}");
        drop(kept);
    }
}

/// The reset of a second connection waits behind the first one's, which waits
/// for the silent router 4. The next SYN has the second one's way.
#[test]
fn a_reset_behind_one_for_a_silent_router_leaves_before_the_syn() {
    let (mut host, old, sent) = connected(false, true, NEXT);
    host.redirected(&sent);
    let options = || TcpOptions::new().tos(NEXT);
    host.net.tcp_mut(&old).abort();
    assert_eq!(ways(&host.sends()), []);
    let second = host
        .net
        .connect(peer(false), PORT, tcp_of(4096), options())
        .unwrap();
    let syn = host.sends();
    assert_eq!(ways(&syn), [(2, SYN)]);
    let ack = number(false, &syn[0].2) + 1;
    assert_eq!(ways(&host.peer_sends(SYN_ACK, 1, ack)), [(2, ACK)]);
    host.net.tcp_mut(&second).abort();
    let mut sent = ways(&host.sends());
    let _third = host
        .net
        .connect(peer(false), PORT, tcp_of(4096), options())
        .unwrap();
    sent.extend(ways(&host.sends()));
    assert_eq!(sent, [(2, RST), (2, SYN)]);
}

/// A SYN finds no listener. Its reset waits for the router's link address, and
/// so does the answer to the repeated SYN, which finds one. The reset is first.
#[test]
fn a_repeated_syn_is_answered_after_the_reset_of_the_first() {
    for v6 in [false, true] {
        for service in [0, OLD] {
            let mut host = Host::new(v6);
            assert_eq!(ways(&host.peer_sends_with(service, SYN, 1, 0)), []);
            let _listener = host
                .net
                .listen(PORT, 1, tcp_of(4096), TcpOptions::new())
                .unwrap();
            assert_eq!(ways(&host.peer_sends_with(service, SYN, 1, 0)), []);
            assert_eq!(
                ways(&host.router_answers(2)),
                [(2, RST | ACK), (2, SYN_ACK)],
                "v6={v6} service={service}"
            );
        }
    }
}

/// Hosts that do not answer hold every neighbour place, so the reset cannot
/// even ask for the router 4. In the same moment a router comes in reach: over
/// IPv4 the route goes back to the router 2, which is known, and over IPv6 two
/// hosts answer and then the router 4. The reset still leaves before the SYN.
#[test]
fn a_reset_without_a_neighbour_place_leaves_before_the_syn() {
    for v6 in [false, true] {
        for next in [OLD, NEXT] {
            let (mut host, old, _) = connected(v6, true, next);
            host.route_by(4);
            for silent in 100..108 {
                let socket = host
                    .net
                    .bind_udp(
                        41_000 + u16::from(silent),
                        udp_of(4, 2048),
                        UdpOptions::new(),
                    )
                    .unwrap();
                let to = Endpoint::new(on_link(v6, silent), 9000);
                host.net.udp_mut(&socket).send_to(b"anyone", to).unwrap();
            }
            assert_eq!(ways(&host.sends()), []);
            let (opens, sent) = opened_again(&mut host, &old, true, next);
            assert_eq!(ways(&sent), []);
            let (router, sent) = if v6 {
                for silent in [100, 101] {
                    assert_eq!(ways(&host.router_answers(silent)), []);
                }
                (4, host.router_answers(4))
            } else {
                host.route_by(2);
                (2, host.sends())
            };
            assert_eq!(
                ways(&sent),
                [(router, RST), (router, opens)],
                "v6={v6} next={next}"
            );
        }
    }
}

/// The host has two addresses. One goes and comes back, so it is tested again
/// (RFC 4862 section 5.4), and the reset of its connection waits for that. The
/// reset of the other address to the same peer leaves before the next SYN.
#[test]
fn a_reset_from_a_tentative_address_holds_back_none_from_another() {
    let mut host = Host::new(true);
    let cidr = |last| Cidr::new(on_link(true, last), 64).unwrap();
    host.net.set_ip_addrs(&[cidr(1), cidr(7)]).unwrap();
    for _ in 0..50 {
        host.sends();
        host.now = host.now + Duration::from_millis(100);
    }
    let dial = |host: &mut Host, own| {
        let local = Endpoint::new(on_link(true, own), PORT);
        host.net
            .connect(peer(true), local, tcp_of(4096), TcpOptions::new())
            .unwrap()
    };
    let streams = [7, 1].map(|own| {
        host.own = own;
        let stream = dial(&mut host, own);
        let asked = host.sends();
        let syn = if own == 7 {
            host.router_answers(2)
        } else {
            asked
        };
        assert_eq!(ways(&syn), [(2, SYN)]);
        let ack = number(true, &syn[0].2) + 1;
        assert_eq!(ways(&host.peer_sends(SYN_ACK, 1, ack)), [(2, ACK)]);
        stream
    });
    host.net.set_ip_addrs(&[cidr(1)]).unwrap();
    host.net.set_ip_addrs(&[cidr(1), cidr(7)]).unwrap();
    host.net.tcp_mut(&streams[0]).abort();
    assert_eq!(ways(&host.sends()), []);
    host.net.tcp_mut(&streams[1]).abort();
    let _next = dial(&mut host, 1);
    assert_eq!(ways(&host.sends()), [(2, RST), (2, SYN)]);
}
