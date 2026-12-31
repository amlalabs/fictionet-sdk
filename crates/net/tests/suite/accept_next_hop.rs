//! The native run beside `StackAccept.StationsRight`: the hardware address of every IPv4 frame is that
//! of the next hop, by the addresses, the routes and the neighbours the program and the wire gave.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{Wire, sum};
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::Route;
use fictionet_net::address::{EthernetAddress, HardwareAddress, Ipv4Address};
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(8192);

const OUR_MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];

fn v4(a: [u8; 4]) -> Address {
    Address::V4([a[0], a[1], a[2], a[3]])
}

fn mac(of: [u8; 4]) -> [u8; 6] {
    [2, 7, of[0], of[1], of[2], of[3]]
}

/// 169.254/16 is on every link (RFC 3927 2.7).
fn local(a: [u8; 4]) -> bool {
    a[..2] == [169, 254]
}

/// A destination, its prefix length, the next hop, and the time in ms at which it ends.
type Path = ([u8; 4], u8, [u8; 4], Option<i64>);

struct Given {
    own: Vec<([u8; 4], u8)>,
    routes: Vec<Path>,
    /// The IPv4 frames that came, each with its time in ms.
    came: Vec<(i64, Vec<u8>)>,
}

/// The ICMP message in `f` answers the packet in `came`: `StackAccept.RepliesTo`.
fn replies_to(came: &[u8], f: &[u8]) -> bool {
    let message = 14 + usize::from(f[14] & 15) * 4;
    let sent_by = came[26..30] == f[30..34];
    if [f[20] & 31, f[21]] != [0, 0] {
        return sent_by;
    }
    let request = 14 + usize::from(came[14] & 15) * 4;
    sent_by
        && if f[message] == 0 {
            came[request + 4..request + 8] == f[message + 4..message + 8]
        } else {
            came[18..20] == f[message + 12..message + 14]
        }
}

fn shares(a: [u8; 4], b: [u8; 4], prefix: u8) -> bool {
    let bits = |a| u64::from(u32::from_be_bytes(a)) >> (32 - prefix);
    bits(a) == bits(b)
}

fn broadcast(own: &[([u8; 4], u8)], a: [u8; 4]) -> bool {
    a == [255; 4]
        || a == [169, 254, 255, 255]
        || own.iter().any(|&(c, p)| {
            p < 31 && shares(c, a, p) && u32::from_be_bytes(a) | (u32::MAX << (32 - p)) == u32::MAX
        })
}

impl Given {
    /// The next hops the RFC allows for a packet, and none when there is no way.
    fn hops(&self, from: [u8; 4], to: [u8; 4], now: i64) -> Vec<[u8; 4]> {
        if local(from) || local(to) || self.own.iter().any(|&(c, p)| c == from && shares(c, to, p))
        {
            return vec![to];
        }
        let lead = |r: &&([u8; 4], u8, [u8; 4], Option<i64>)| {
            r.3.is_none_or(|t| now <= t) && shares(r.0, to, r.1)
        };
        let most = self.routes.iter().filter(lead).map(|r| r.1).max();
        let best = self
            .routes
            .iter()
            .filter(lead)
            .filter(|r| Some(r.1) == most);
        best.map(|r| r.2).collect()
    }

    fn right(&self, frame: &[u8], now: i64) -> bool {
        let at = |i: usize| <[u8; 4]>::try_from(&frame[i..i + 4]).unwrap();
        let (from, to) = (at(26), at(30));
        if broadcast(&self.own, to) {
            return frame[..6] == [255; 6];
        }
        if to[0] >> 4 == 14 {
            return frame[..6] == [1, 0, 0x5e, to[1] & 127, to[2], to[3]];
        }
        let goes = |t| self.hops(from, to, t).iter().any(|&h| frame[..6] == mac(h));
        // An ICMP message goes to the hop it was made with, also when the route expired while it waited, but it was
        // not made before the frame that it answers came. What leads changes only where a route expires.
        let made_since = |from: i64| {
            let mut ends = self.routes.iter().filter_map(|r| r.3);
            ends.any(|t| from <= t && t <= now && goes(t))
        };
        let mut came = self.came.iter();
        goes(now) || (frame[23] == 1 && came.any(|(t, c)| replies_to(c, frame) && made_since(*t)))
    }
}

fn arp(kind: u8, from: ([u8; 4], [u8; 6]), to: ([u8; 4], [u8; 6])) -> Vec<u8> {
    let mut f = to.1.to_vec();
    f.extend(from.1);
    f.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, kind]);
    f.extend(from.1);
    f.extend(from.0);
    f.extend(to.1);
    f.extend(to.0);
    f.resize(60, 0);
    f
}

fn network(wire: &mut Wire) -> OwnedNet {
    let address = HardwareAddress::Ethernet(EthernetAddress(OUR_MAC));
    Net::builder(address, super::secrets_of(1, 1))
        .neighbors(8)
        .tcp_capacity(4)
        .udp_capacity(4)
        .build(wire, Instant::ZERO)
        .unwrap()
}

/// The program of `WrongHop.lean`: an address, a route, two neighbours, one datagram beyond the network.
#[test]
fn accept_next_hop_of_one_datagram() {
    let mut wire = Wire::new(Medium::Ethernet);
    let mut net = network(&mut wire);
    net.set_ip_addrs(&[Cidr::new(v4([192, 0, 2, 1]), 24).unwrap()])
        .unwrap();
    net.set_routes(&[Route {
        cidr: Cidr::new(v4([198, 51, 100, 0]), 24).unwrap(),
        via_router: v4([192, 0, 2, 7]),
        preferred_until: None,
        expires_at: None,
    }])
    .unwrap();
    for last in [7, 8] {
        let station = [2, 0, 0, 0, 0, last];
        net.learn_neighbor(Ipv4Address::new(192, 0, 2, last), EthernetAddress(station));
    }
    let socket = net.bind_udp(1024, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&socket)
        .send_to(b"abc", Endpoint::new(v4([198, 51, 100, 5]), 53))
        .unwrap();
    net.poll(Instant::ZERO, &mut wire);
    println!("{:?}", wire.tx);
    assert_eq!(wire.tx.len(), 1);
    assert_eq!(wire.tx[0][..6], [2, 0, 0, 0, 0, 7]);
}

/// 169.254.255.255 is "the broadcast address for the Link-Local prefix" (RFC 3927 2.6.2), also for a host with another
/// address: it is not asked for by ARP.
#[test]
fn accept_next_hop_of_the_link_local_broadcast() {
    let mut wire = Wire::new(Medium::Ethernet);
    let mut net = network(&mut wire);
    net.set_ip_addrs(&[Cidr::new(v4([10, 0, 1, 1]), 24).unwrap()])
        .unwrap();
    let socket = net.bind_udp(1000, UDP, UdpOptions::new()).unwrap();
    net.udp_mut(&socket)
        .send_to(b"four", Endpoint::new(v4([169, 254, 255, 255]), 53))
        .unwrap();
    net.poll(Instant::ZERO, &mut wire);
    println!("{:?}", wire.tx);
    assert_eq!(wire.tx.len(), 1);
    assert_eq!(wire.tx[0][..6], [255; 6]);
}

/// 40,000 steps of a host with changing addresses and routes. Its peers answer ARP, and ask.
#[test]
fn accept_next_hop_of_every_frame() {
    let mut wire = Wire::new(Medium::Ethernet);
    let mut net = network(&mut wire);
    let mut seed = 0x9e37_79b9_u32;
    let mut draw = |below: usize| {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (seed >> 8) as usize % below
    };
    let places = |n: usize, last: u8| match n {
        0 => [10, 0, 0, last],
        1 => [10, 0, 1, last],
        2 => [172, 16, 5, last],
        3 => [20, 1, 0, last],
        4 => [20, 2, 0, last],
        _ => [30, 0, 0, last],
    };
    let mut given = Given {
        own: vec![],
        routes: vec![],
        came: vec![],
    };
    let sockets = [
        net.bind_udp(1000, UDP, UdpOptions::new()).unwrap(),
        net.bind_udp(1001, UDP, UdpOptions::new()).unwrap(),
    ];
    let mut seen = [0; 6];
    let mut waited = 0;
    let mut wrong = Vec::new();
    for t in 0..40_000i64 {
        let now = Instant::from_millis(t);
        match draw(60) {
            0 => {
                let mut own = vec![(places(draw(3), 1 + draw(2) as u8), [16, 24, 30][draw(3)])];
                if draw(2) == 0 {
                    own.push((places(draw(3), 3 + draw(2) as u8), [16, 24][draw(2)]));
                }
                let list: Vec<_> = own
                    .iter()
                    .map(|&(a, p)| Cidr::new(v4(a), p).unwrap())
                    .collect();
                if net.set_ip_addrs(&list).is_ok() {
                    given.own = own;
                }
            }
            1 => {
                let routes: Vec<_> = (0..draw(6))
                    .map(|_| {
                        let (to, prefix) = [
                            ([0; 4], 0),
                            ([20, 0, 0, 0], 8),
                            ([20, 1, 0, 0], 16),
                            ([20, 1, 0, 0], 24),
                            ([30, 0, 0, 4], 30),
                        ][draw(5)];
                        let expires = (draw(3) == 0).then(|| t + draw(200) as i64);
                        (to, prefix, places(draw(3), 5 + draw(4) as u8), expires)
                    })
                    .collect();
                let list: Vec<_> = routes
                    .iter()
                    .map(|&(to, p, via, expires)| Route {
                        cidr: Cidr::new(v4(to), p).unwrap(),
                        via_router: v4(via),
                        preferred_until: None,
                        expires_at: expires.map(Instant::from_millis),
                    })
                    .collect();
                net.set_routes(&list).unwrap();
                given.routes = routes;
            }
            2 => {
                let who = places(draw(3), 5 + draw(4) as u8);
                net.learn_neighbor(
                    Ipv4Address::new(who[0], who[1], who[2], who[3]),
                    EthernetAddress(mac(who)),
                );
            }
            _ => {}
        }
        if draw(3) == 0 {
            let to = match draw(12) {
                0 => [255; 4],
                1 => [239, 129, 2, 3],
                2 => places(draw(3), 255),
                _ => places(draw(6), 4 + draw(8) as u8),
            };
            let _ = net
                .udp_mut(&sockets[draw(2)])
                .send_to(b"four", Endpoint::new(v4(to), 53));
        }
        // An Echo Request, or a datagram for a port of no socket, from a station of no address of ours: the answer
        // goes by the routes.
        if draw(10) == 0 && !given.own.is_empty() {
            let from = places(draw(6), 4 + draw(8) as u8);
            let [.., high, low] = t.to_be_bytes();
            let (protocol, rest) = if t % 4 == 1 {
                (17, [0, 53, 27, 88, 0, 8, 0, 0])
            } else {
                let mut echo = [8, 0, 0, 0, 0, 1, high, low];
                let check = sum(&[&echo]).to_be_bytes();
                echo[2..4].copy_from_slice(&check);
                (1, echo)
            };
            let mut p = vec![0x45, 0, 0, 28, high, low, 0, 0, 64, protocol, 0, 0];
            p.extend(from);
            p.extend(given.own[0].0);
            let check = sum(&[&p]);
            p[10..12].copy_from_slice(&check.to_be_bytes());
            p.extend(rest);
            let mut f = OUR_MAC.to_vec();
            f.extend([2, 9, 9, 9, 9, 9, 8, 0]);
            f.extend(p);
            f.resize(60, 0);
            given.came.push((t, f.clone()));
            wire.rx.push(f);
        }
        net.poll(now, &mut wire);
        for f in std::mem::take(&mut wire.tx) {
            if f[12..14] == [8, 6] && f[21] == 1 {
                let hop = <[u8; 4]>::try_from(&f[38..42]).unwrap();
                let us = <[u8; 4]>::try_from(&f[28..32]).unwrap();
                if draw(8) != 0 {
                    wire.rx.push(arp(2, (hop, mac(hop)), (us, OUR_MAC)));
                }
            }
            if f[12..14] != [8, 0] {
                continue;
            }
            let to = <[u8; 4]>::try_from(&f[30..34]).unwrap();
            let kind = if f[..6] == [255; 6] {
                0
            } else if to[0] >> 4 == 14 {
                1
            } else if f[..6] == mac(to) {
                2
            } else if f[23] == 1 {
                3
            } else {
                4
            };
            seen[kind] += 1;
            let hops = given.hops(f[26..30].try_into().unwrap(), to, t);
            if kind == 3 && hops.iter().all(|&h| f[..6] != mac(h)) {
                waited += 1;
            }
            if !given.right(&f, t) {
                wrong.push((t, given.own.clone(), given.routes.clone(), f));
            }
        }
    }
    println!("to all, group, on the network, reply by a router, datagram by a router: {seen:?}");
    println!(
        "{waited} replies by a route that had ended, {} wrong",
        wrong.len()
    );
    for w in wrong.iter().take(4) {
        println!("{w:?}");
    }
    assert!(wrong.is_empty());
    assert!(seen[..5].iter().all(|&n| n > 50));
    assert!(waited > 0);
}

/// An IPv4 packet of a peer in a frame, with the header's `options`, at `offset` octets of the datagram `id`.
fn piece(id: u16, protocol: u8, options: &[u8], offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    let head = 20 + options.len();
    let mut p = vec![0x40 | (head / 4) as u8, 0];
    p.extend(((head + data.len()) as u16).to_be_bytes());
    p.extend(id.to_be_bytes());
    p.extend(((u16::from(more) << 13) | (offset / 8)).to_be_bytes());
    p.extend([64, protocol, 0, 0, 10, 0, 1, 9, 10, 0, 1, 1]);
    p.extend(options);
    let check = sum(&[&p]).to_be_bytes();
    p[10..12].copy_from_slice(&check);
    p.extend(data);
    let mut f = OUR_MAC.to_vec();
    f.extend(mac([10, 0, 1, 9]));
    f.extend([8, 0]);
    f.extend(p);
    f.resize(f.len().max(60), 0);
    f
}

/// An Echo Request of 24 octets.
fn echo_request(identifier: u16, sequence: u16) -> Vec<u8> {
    let mut m = vec![8, 0, 0, 0];
    m.extend(identifier.to_be_bytes());
    m.extend(sequence.to_be_bytes());
    m.extend([7; 16]);
    let check = sum(&[&m]).to_be_bytes();
    m[2..4].copy_from_slice(&check);
    m
}

fn beside_a_peer() -> (Wire, OwnedNet) {
    let mut wire = Wire::new(Medium::Ethernet);
    let mut net = network(&mut wire);
    net.set_ip_addrs(&[Cidr::new(v4([10, 0, 1, 1]), 24).unwrap()])
        .unwrap();
    learn_the_peer(&mut net);
    (wire, net)
}

fn learn_the_peer(net: &mut OwnedNet) {
    let peer = [10, 0, 1, 9];
    net.learn_neighbor(Ipv4Address::from(peer), EthernetAddress(mac(peer)));
}

/// Every answer goes to the peer about the packet that caused it: a whole one, or of a datagram in fragments the one
/// that brought offset 0, in any order. Of a fragment that came twice the first one counts.
#[test]
fn accept_next_hop_answers_the_packet_that_came() {
    let echo = echo_request(0x1234, 0x5678);
    let other = echo_request(0x4321, 0x8765);
    let datagram = [&[0, 53, 27, 88, 0, 24, 0, 0][..], &[3; 16]].concat();
    let options = [1, 1, 1, 0];
    // The packets, the one that is answered, and whether the answer comes when the reassembly ends by its timeout.
    let cases: [(Vec<Vec<u8>>, usize, bool); 11] = [
        (vec![piece(1, 1, &[], 0, false, &echo)], 0, false),
        (vec![piece(2, 17, &[], 0, false, &datagram)], 0, false),
        (vec![piece(3, 1, &options, 0, false, &echo)], 0, false),
        (vec![piece(4, 17, &options, 0, false, &datagram)], 0, false),
        (
            vec![
                piece(5, 1, &[], 16, false, &echo[16..]),
                piece(5, 1, &options, 0, true, &echo[..16]),
            ],
            1,
            false,
        ),
        (
            vec![
                piece(6, 17, &[], 16, false, &datagram[16..]),
                piece(6, 17, &options, 0, true, &datagram[..16]),
            ],
            1,
            false,
        ),
        (
            vec![
                piece(7, 1, &[], 0, true, &echo[..16]),
                piece(7, 1, &[], 0, true, &other[..16]),
                piece(7, 1, &[], 16, false, &echo[16..]),
            ],
            0,
            false,
        ),
        (
            vec![
                piece(8, 1, &[], 0, true, &[]),
                piece(8, 1, &[], 0, true, &echo[..16]),
                piece(8, 1, &[], 16, false, &echo[16..]),
            ],
            1,
            false,
        ),
        (
            vec![
                piece(9, 17, &options, 0, true, &datagram[..16]),
                piece(9, 17, &[], 24, false, &datagram[..8]),
            ],
            0,
            true,
        ),
        (
            vec![
                piece(10, 17, &[], 24, false, &datagram[..8]),
                piece(10, 17, &[], 0, true, &datagram[..16]),
            ],
            1,
            true,
        ),
        (
            vec![
                piece(7, 1, &[], 0, true, &echo[..16]),
                piece(7, 1, &[], 16, false, &echo[16..]),
                piece(7, 1, &[], 0, true, &other[..16]),
            ],
            0,
            false,
        ),
    ];
    for (n, (came, cause, late)) in cases.iter().enumerate() {
        let (mut wire, mut net) = beside_a_peer();
        wire.rx.extend(came.iter().cloned());
        net.poll(Instant::ZERO, &mut wire);
        if *late {
            let ends = net.reassembly_timeout().total_millis() as i64;
            net.poll(Instant::from_millis(ends - 1), &mut wire);
            assert!(wire.tx.is_empty(), "case {n}: {:?}", wire.tx);
            learn_the_peer(&mut net);
            net.poll(Instant::from_millis(ends), &mut wire);
        }
        println!("case {n}: {:?}", wire.tx);
        assert_eq!(wire.tx.len(), 1, "case {n}");
        let answer = &wire.tx[0];
        assert_eq!((&answer[12..14], answer[23]), (&[8, 0][..], 1), "case {n}");
        assert!(replies_to(&came[*cause], answer), "case {n}");
        // Wrong ones: another station, another request or datagram, and the packets of the other cases.
        for at in [33, 34 + 4, 34 + 7, 34 + 12, 34 + 13] {
            if (answer[34] == 0) != (at < 34 + 8) && at != 33 {
                continue;
            }
            let mut wrong = answer.clone();
            wrong[at] ^= 1;
            assert!(!replies_to(&came[*cause], &wrong), "case {n}, octet {at}");
        }
        if [6, 10].contains(&n) {
            let copy = if n == 6 { 1 } else { 2 };
            assert!(!replies_to(&came[copy], answer), "the second copy");
        }
    }

    // A fragment over octets of which some are held and some are not ends the reassembly without an answer.
    let (mut wire, mut net) = beside_a_peer();
    wire.rx.extend([
        piece(11, 1, &[], 0, true, &echo[..8]),
        piece(11, 1, &[], 0, true, &other[..16]),
        piece(11, 1, &[], 16, false, &echo[16..]),
    ]);
    net.poll(Instant::ZERO, &mut wire);
    assert!(wire.tx.is_empty(), "{:?}", wire.tx);
}
