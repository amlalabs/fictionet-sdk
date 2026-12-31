//! The native run beside the next hop of an IPv6 packet of UDP or TCP: the hardware address of its frame is that of the
//! next hop, by the addresses and the routes the program gave and what came on the wire.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::Wire;
use super::v6::eth_icmpv6;
use fictionet_core::{Address, Cidr, Endpoint};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, Route};

const UDP: UdpBuffers = UdpBuffers::new().datagrams(8).bytes(16384);
const TCP: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];

type Six = [u8; 16];

/// `net` 0 is fe80::/64, the others are fd00:net::/32.
fn at(net: u8, last: u8) -> Six {
    let mut a = [0; 16];
    [a[0], a[1], a[3]] = if net == 0 {
        [0xfe, 0x80, 0]
    } else {
        [0xfd, 0, net]
    };
    a[15] = last;
    a
}

fn mac(of: Six) -> [u8; 6] {
    [2, 7, of[0], of[1], of[3], of[15]]
}

fn number(a: Six) -> u128 {
    u128::from_be_bytes(a)
}

fn shares(a: Six, b: Six, prefix: u8) -> bool {
    prefix == 0 || (number(a) ^ number(b)) >> (128 - prefix) == 0
}

#[derive(Debug, Clone, Copy)]
struct Way {
    net: Six,
    prefix: u8,
    router: Six,
    expires: Option<i64>,
}

#[derive(Default)]
struct Given {
    own: Vec<(Six, u8)>,
    routes: Vec<Way>,
    /// Router Advertisements that came: when, from whom, the lifetime in seconds.
    adverts: Vec<(i64, Six, i64)>,
    /// Redirects that came: the destination and the hop they name.
    redirects: Vec<(Six, Six)>,
    /// Whom the host asked for.
    asked: Vec<Six>,
    /// Whom it asked for since the last answer, once for each frame.
    open: Vec<Six>,
    /// Who once did not answer three times in a row.
    failed: Vec<Six>,
}

impl Given {
    fn hops(&self, to: Six, now: i64) -> Vec<Six> {
        if number(to) >> 118 == 0x3fa || self.own.iter().any(|&(c, p)| shares(c, to, p)) {
            return vec![to];
        }
        let leads = |r: &&Way| r.expires.is_none_or(|t| now <= t) && shares(r.net, to, r.prefix);
        let leading: Vec<_> = self.routes.iter().filter(leads).collect();
        let most = leading.iter().map(|r| r.prefix).max();
        let best: Vec<_> = leading
            .iter()
            .filter(|r| Some(r.prefix) == most)
            .map(|r| r.router)
            .collect();
        match most {
            Some(0) => {
                let failed = |r: &&Six| self.failed.contains(r);
                best[..best.len().min(best.iter().take_while(failed).count() + 1)].to_vec()
            }
            Some(_) => best[..1].to_vec(),
            None => {
                let last = |s: Six| self.adverts.iter().rev().find(|a| a.1 == s);
                let live = |s: &Six| last(*s).is_some_and(|a| now < a.0 + a.2 * 1000);
                self.adverts.iter().map(|a| a.1).filter(live).collect()
            }
        }
    }
}

fn icmp(from: Six, to: Six, station: [u8; 6], message: Vec<u8>) -> Vec<u8> {
    eth_icmpv6(station, mac(from), number(from), number(to), message)
}

#[test]
fn accept_next_hop6_of_every_frame() {
    let mut wire = Wire::new(Medium::Ethernet);
    let mut seed = 0x9e37_79b9_u32;
    let mut draw = |below: usize| {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (seed >> 8) as usize % below
    };
    let mut seen = [0; 6];
    let (mut wrong, mut not_first, mut waited, mut redirected) = (Vec::new(), 0, 0, 0);
    let (mut duplicates, mut groups, mut came_back) = (0, 0, 0);
    for round in 0..600 {
        let mut net = Net::builder(
            HardwareAddress::Ethernet(EthernetAddress(OURS)),
            super::secrets_of(1, 1),
        )
        .neighbors(8)
        .tcp_capacity(8)
        .udp_capacity(4)
        .build(&mut wire, Instant::ZERO)
        .unwrap();
        let mut given = Given::default();
        let sockets = [1000, 1001].map(|p| net.bind_udp(p, UDP, UdpOptions::new()).unwrap());
        let mut streams = Vec::new();
        let mut silent: Vec<Six> = Vec::new();
        for step in 0..3_000i64 {
            let t = step * 10;
            let change = match (step, round % 4) {
                (0 | 1, _) => step as usize,
                (_, 3) => draw(3000),
                (_, 0 | 2) => draw(400),
                _ => draw(80),
            };
            match change {
                0 => {
                    let mut own = vec![(at(0, 1), 64)];
                    for net in 1..3 {
                        if draw(4) != 0 {
                            own.push((at(net, 1 + draw(2) as u8), [32, 64][draw(2)]));
                        }
                    }
                    let list: Vec<_> = own
                        .iter()
                        .map(|&(a, p)| Cidr::new(Address::V6(a), p).unwrap())
                        .collect();
                    net.set_ip_addrs(&list).unwrap();
                    given.own = own;
                }
                1..3 => {
                    let mut routes = Vec::new();
                    for _ in 0..draw(6) {
                        let (net, prefix) = [
                            (at(0, 0), 0),
                            (at(3, 0), 0),
                            (at(3, 0), 32),
                            (at(3, 0), 64),
                            (at(4, 0), 24),
                        ][draw(5)];
                        let router = match draw(8) {
                            0 if !given.own.is_empty() => given.own[draw(given.own.len())].0,
                            n => at((n % 3) as u8, 5 + draw(4) as u8),
                        };
                        let expires = (draw(3) == 0).then(|| t + draw(3000) as i64);
                        routes.push(Way {
                            net,
                            prefix,
                            router,
                            expires,
                        });
                    }
                    let list: Vec<_> = routes
                        .iter()
                        .map(|r| Route {
                            cidr: Cidr::new(Address::V6(r.net), r.prefix).unwrap(),
                            via_router: Address::V6(r.router),
                            expires_at: r.expires.map(Instant::from_millis),
                        })
                        .collect();
                    net.set_routes(&list).unwrap();
                    given.routes = routes;
                }
                3..6 => {
                    let from = at(0, 5 + draw(4) as u8);
                    let life = [0, 1, 3, 1800][draw(4)];
                    let mut m = vec![134, 0, 0, 0, 64, 0, 0, life as u8];
                    m[6..8].copy_from_slice(&(life as u16).to_be_bytes());
                    m.extend([0; 8]);
                    if draw(2) == 0 {
                        m.extend([1, 1]);
                        m.extend(mac(from));
                        given.open.retain(|&a| a != from);
                    }
                    let mut all = [0; 16];
                    [all[0], all[1], all[15]] = [0xff, 2, 1];
                    wire.rx.push(icmp(from, all, [0x33, 0x33, 0, 0, 0, 1], m));
                    given.adverts.push((t, from, life));
                }
                6 => {
                    let to = at(3 + draw(2) as u8, 5 + draw(6) as u8);
                    let hop = at(0, 5 + draw(4) as u8);
                    let by = given.hops(to, t).first().copied();
                    if let (Some(by), Some(own)) = (by, given.own.last()) {
                        let mut m = vec![137, 0, 0, 0, 0, 0, 0, 0];
                        m.extend(hop);
                        m.extend(to);
                        m.extend([2, 1]);
                        m.extend(mac(hop));
                        wire.rx.push(icmp(by, own.0, OURS, m));
                        given.redirects.push((to, hop));
                    }
                }
                7..10 => {
                    silent = (0..draw(6))
                        .map(|_| at(draw(3) as u8, 5 + draw(4) as u8))
                        .collect()
                }
                _ => {}
            }
            if draw(6) == 0 {
                let mut to = at(draw(5) as u8, 5 + draw(6) as u8);
                if draw(12) == 0 {
                    [to[0], to[1], to[13]] = [0xff, 2, 9];
                }
                let to = Address::V6(to);
                match draw(8) {
                    0 => {
                        if streams.len() < 8 {
                            streams.extend(net.connect(
                                Endpoint::new(to, 80),
                                LocalPort::Any,
                                TCP,
                                TcpOptions::new(),
                            ));
                        }
                    }
                    n => {
                        let data = vec![7; if n == 1 { 1200 } else { 40 }];
                        let _ = net
                            .udp_mut(&sockets[draw(2)])
                            .send_to(&data, Endpoint::new(to, 53));
                    }
                }
            }
            wire.room = if round % 5 == 1 && step % 1000 < 700 {
                0
            } else if round % 3 == 0 && draw(3) == 0 {
                draw(2)
            } else {
                usize::MAX
            };
            net.poll(Instant::from_millis(t), &mut wire);
            for f in std::mem::take(&mut wire.tx) {
                if f[12..14] != [0x86, 0xdd] {
                    continue;
                }
                let six = |i: usize| Six::try_from(&f[i..i + 16]).unwrap();
                let (from, to) = (six(22), six(38));
                if f[20] == 58 && f[54] == 135 {
                    let target = six(62);
                    given.asked.push(target);
                    if from != [0; 16] {
                        given.open.push(target);
                    }
                    if given.open.iter().filter(|&&a| a == target).count() == 3 {
                        given.failed.push(target);
                    }
                    if from == [0; 16] {
                        if draw(6) == 0 {
                            let mut all = [0; 16];
                            [all[0], all[1], all[15]] = [0xff, 2, 1];
                            let mut m = vec![136, 0, 0, 0, 0x20, 0, 0, 0];
                            m.extend(target);
                            m.extend([2, 1]);
                            m.extend(mac(target));
                            wire.rx.push(icmp(target, all, [0x33, 0x33, 0, 0, 0, 1], m));
                            duplicates += 1;
                        }
                    } else if !silent.contains(&target) && target[15] > 4 {
                        let mut m = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
                        m.extend(target);
                        m.extend([2, 1]);
                        m.extend(mac(target));
                        wire.rx.push(icmp(target, from, OURS, m));
                        given.open.retain(|&a| a != target);
                    }
                }
                let upper = if f[20] == 44 { f[54] } else { f[20] };
                if !matches!(upper, 6 | 17) {
                    continue;
                }
                if to[0] == 0xff {
                    groups += 1;
                    if f[..6] != [0x33, 0x33, to[12], to[13], to[14], to[15]] {
                        wrong.push((round, t, vec![], vec![], vec![], f[..62].to_vec()));
                    }
                    continue;
                }
                let hops = given.hops(to, t);
                if !hops.iter().any(|&h| f[..6] == mac(h)) {
                    wrong.push((
                        round,
                        t,
                        given.own.clone(),
                        given.routes.clone(),
                        hops.clone(),
                        f[..62].to_vec(),
                    ));
                    continue;
                }
                let leads = given
                    .routes
                    .iter()
                    .any(|r| r.expires.is_none_or(|e| t <= e) && shares(r.net, to, r.prefix));
                let default = !given
                    .routes
                    .iter()
                    .any(|r| r.prefix != 0 && shares(r.net, to, r.prefix));
                let kind = if f[..6] == mac(to) {
                    0
                } else if !leads {
                    1
                } else if default {
                    2
                } else {
                    3
                };
                seen[kind] += 1;
                seen[4] += usize::from(upper == 6);
                seen[5] += usize::from(kind > 0 && (f[2], f[3]) == (0xfe, 0x80));
                if kind == 2 && f[..6] != mac(hops[0]) {
                    not_first += 1;
                    came_back += usize::from(!given.open.contains(&hops[0]));
                }
                redirected += usize::from(
                    given
                        .redirects
                        .iter()
                        .any(|&(d, h)| d == to && f[..6] != mac(h)),
                );
                waited += usize::from(given.asked.last().is_some_and(|&h| f[..6] == mac(h)));
            }
        }
    }
    println!("on the network, advertised, default, longer, TCP, by a link-local router: {seen:?}");
    println!(
        "not the first default route {not_first} (the first answered since {came_back}), just resolved {waited}, after a Redirect elsewhere {redirected}, duplicates {duplicates}, to groups {groups}, wrong {}",
        wrong.len()
    );
    for w in wrong.iter().take(4) {
        println!("{w:?}");
    }
    assert!(wrong.is_empty());
    assert!(seen.iter().all(|&n| n > 50) && not_first > 10 && came_back > 0 && redirected > 0);
}
