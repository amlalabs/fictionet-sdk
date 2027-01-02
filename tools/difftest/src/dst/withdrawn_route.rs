//! A route that goes while datagrams wait.
//!
//! The host, alone, sends datagrams to an address behind a router, and its
//! device takes only a frame or two in a poll. Now and then the host loses
//! the route and gets it back, and a socket closes and another opens in its
//! place. A datagram that no route takes any more is refused, and its socket
//! is told, as Fictionet's `take_error` promises. No other socket is (RFC 1122
//! 4.1.4 and 3.4: the result of a SEND is that SEND's). And none goes by a
//! route that the host no longer has.

use std::collections::{BTreeMap, BTreeSet};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::ops::RangeBounds;

use super::judge::{Finding, Level, Who, finding};
use super::neighbors::{PORT, asked_for, link_address, meet, neighbor};
use super::plan::{Rng, Scenario};
use crate::stack::{Stack, Way};
use crate::wire::{self, Packet, Transport};

/// The polls after the last of the senders, in which what waits is settled,
/// beside those that two answers of a neighbor take.
const SETTLE: u32 = 400;

/// A socket that sends behind the router, in a place of its own or in that
/// of the one before.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Visitor {
    /// The poll it opens before, and its first datagram goes.
    pub from: u32,
    /// It closes after so many polls; `None`: never.
    pub stays: Option<u32>,
    /// How many datagrams it sends, one before each poll.
    pub datagrams: u32,
}

/// The neighbors, the device, the route and who sends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WithdrawnRoute {
    /// IPv6 or IPv4.
    pub v6: bool,
    /// How many neighbors tell the host their link address first. The first
    /// is the router.
    pub known: u8,
    /// How many sockets always have a datagram for a neighbor.
    pub busy: u8,
    /// A socket that sends one as each visitor comes, each time to a neighbor
    /// the host never heard of: how many of the busy ones open before it.
    pub asks: Option<u8>,
    /// The frames the device takes in a poll.
    pub room: usize,
    /// The time between two polls (µs).
    pub gap_us: i64,
    /// How long an answer takes (µs).
    pub answer_us: i64,
    /// Whether these sockets ask for their error just before they close, and
    /// not after each poll.
    pub asks_late: bool,
    /// The sockets that send behind the router.
    pub visitors: Vec<Visitor>,
    /// The polls before which the route goes, comes back, and so on.
    pub turns: Vec<u32>,
}

/// `s` with such a route in one scenario of five, from a draw of its own.
pub(super) fn draw(mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0f20_2027_0101_0020);
    if !r.chance(20) {
        return s;
    }
    let known = if r.chance(30) {
        r.range(2, 63)
    } else {
        // Fictionet has 64 places.
        r.range(64, 80)
    };
    let mut visitors = Vec::new();
    let mut turns = Vec::new();
    let mut from = 0;
    for _ in 0..r.range(4, 12) {
        let visitor = Visitor {
            from,
            stays: r.chance(80).then(|| r.pick(&[1, 1, 1, 2, 4])),
            datagrams: r.pick(&[0, 1, 1, 1, 2, 3]),
        };
        // The route mostly goes as one comes, and comes back for another.
        if r.chance(60) {
            turns.push(from + r.pick(&[0, 0, 0, 1]));
        }
        from += visitor.stays.unwrap_or(1) + r.pick(&[0, 0, 0, 1, 5]);
        visitors.push(visitor);
    }
    let busy = r.pick(&[0, 1, 2, 2, 3]);
    s.withdrawn_route = Some(WithdrawnRoute {
        v6: r.chance(50),
        known: known as u8,
        busy,
        asks: r.chance(85).then(|| r.range(0, u64::from(busy)) as u8),
        room: r.pick(&[1, 1, 1, 2]),
        gap_us: r.log(100, 30_000) as i64,
        answer_us: r.log(20, 30_000) as i64,
        asks_late: r.chance(30),
        visitors,
        turns,
    });
    s
}

/// The route to everything, by `router`.
fn everywhere(router: IpAddr) -> Way {
    let to = match router {
        IpAddr::V4(_) => Ipv4Addr::UNSPECIFIED.into(),
        IpAddr::V6(_) => Ipv6Addr::UNSPECIFIED.into(),
    };
    Way {
        to,
        prefix: 0,
        via: router,
    }
}

/// The address behind the router.
fn far(v6: bool) -> IpAddr {
    if v6 {
        IpAddr::from([0x2001, 0xdb8, 0, 0, 0, 0, 0, 1])
    } else {
        IpAddr::from([192, 0, 2, 1])
    }
}

/// The source port and the octets of the datagram in `frame`.
fn datagram(frame: &[u8]) -> Option<(u16, Vec<u8>)> {
    let Packet::Ip(ip) = wire::parse(frame)?.packet else {
        return None;
    };
    match ip.transport {
        Transport::Udp { sport, payload, .. } => Some((sport, payload)),
        _ => None,
    }
}

/// A socket and what became of its datagrams.
struct Sender {
    socket: usize,
    open: bool,
    /// The datagrams the stack took and has not sent, and the first poll that
    /// had no route for each and room left in the device: it refused it.
    waiting: BTreeMap<u32, Option<u32>>,
    /// Those that it may have been told of.
    settled: BTreeSet<u32>,
    /// How many errors it was told.
    told: u64,
}

impl Sender {
    /// Asks what it is told. An error is the last news: it stands for all that
    /// was refused before, and for nothing that is refused later.
    fn ask(&mut self, host: &mut dyn Stack) {
        let told = host.udp_errors(self.socket).unwrap_or(0);
        if told > 0 {
            self.told += told;
            self.settled
                .extend(std::mem::take(&mut self.waiting).into_keys());
        }
    }
}

/// The sockets, by port: the busy ones from 1000, the one that asks for new
/// neighbors, and the visitors from 2000.
#[derive(Default)]
struct Senders {
    by_port: BTreeMap<u16, Sender>,
    /// The datagrams so far.
    number: u32,
}

/// The port of the socket that asks for new neighbors.
const ASKS: u16 = 1100;
/// The first visitor's port.
const VISITORS: u16 = 2000;

impl Senders {
    /// The busy sockets and the one that asks.
    fn new(route: &WithdrawnRoute, host: &mut dyn Stack) -> Self {
        let mut senders = Self::default();
        for k in 0..=route.busy {
            if route.asks == Some(k) {
                senders.open(ASKS, host);
            }
            if k < route.busy {
                senders.open(1000 + u16::from(k), host);
            }
        }
        senders
    }

    fn open(&mut self, port: u16, host: &mut dyn Stack) {
        let sender = Sender {
            socket: host.udp_socket(port),
            open: true,
            waiting: BTreeMap::new(),
            settled: BTreeSet::new(),
            told: 0,
        };
        self.by_port.insert(port, sender);
    }

    /// Whether the stack took a datagram of the socket of `port`.
    fn send(&mut self, port: u16, to: IpAddr, host: &mut dyn Stack) -> bool {
        let Some(s) = self.by_port.get_mut(&port).filter(|s| s.open) else {
            return false;
        };
        self.number += 1;
        let to = SocketAddr::new(to, PORT);
        let taken = host.udp_send(s.socket, &self.number.to_be_bytes(), to);
        if taken.is_ok() {
            s.waiting.insert(self.number, None);
        }
        taken.is_ok()
    }

    /// What the busy sockets and the one that asks send before `poll`.
    fn keep_busy(&mut self, route: &WithdrawnRoute, poll: u32, host: &mut dyn Stack) {
        for k in 0..route.busy {
            let to = neighbor(route.v6, (k + 1) % route.known);
            while self.send(1000 + u16::from(k), to, host) {}
        }
        let mut visits = (route.known..).zip(&route.visitors);
        if let Some((new, _)) = visits.find(|(_, v)| v.from == poll) {
            self.send(ASKS, neighbor(route.v6, new), host);
        }
    }

    /// What the visitors do before `poll`.
    fn visit(&mut self, route: &WithdrawnRoute, poll: u32, host: &mut dyn Stack) {
        for (port, v) in (VISITORS..).zip(&route.visitors) {
            if v.from == poll {
                self.open(port, host);
            }
            if v.stays.is_some_and(|stays| v.from + stays == poll) {
                if let Some(s) = self.by_port.get_mut(&port) {
                    if route.asks_late {
                        s.ask(host);
                    }
                    host.udp_close(s.socket);
                    s.open = false;
                }
            } else if (v.from..v.from + v.datagrams).contains(&poll) {
                self.send(port, far(route.v6), host);
            }
        }
    }

    /// `frame` went.
    fn went(&mut self, frame: &[u8]) {
        if let Some((port, octets)) = datagram(frame)
            && let Some(s) = self.by_port.get_mut(&port)
            && let Ok(number) = octets.try_into().map(u32::from_be_bytes)
        {
            s.waiting.remove(&number);
            s.settled.remove(&number);
        }
    }

    /// A poll without a route left room in the device, and so refused what
    /// the visitors had waiting.
    fn refused(&mut self, poll: u32) {
        for (_, s) in (self.by_port.range_mut(VISITORS..)).filter(|(_, s)| s.open) {
            for first in s.waiting.values_mut() {
                first.get_or_insert(poll);
            }
        }
    }

    /// Asks the open sockets of `ports` what they are told.
    fn ask(&mut self, ports: impl RangeBounds<u16>, host: &mut dyn Stack) {
        for (_, s) in self.by_port.range_mut(ports).filter(|(_, s)| s.open) {
            s.ask(host);
        }
    }

    /// A socket that was told more errors than it has datagrams that did not
    /// go.
    fn astray(&self) -> Option<String> {
        let lost = |s: &Sender| (s.waiting.len() + s.settled.len()) as u64;
        let (port, s) = (self.by_port.iter()).find(|(_, s)| s.told > lost(s))?;
        Some(format!(
            "the socket of port {port} was told {} errors, and {} of its datagrams had not gone",
            s.told,
            lost(s)
        ))
    }

    /// A datagram that never went and that its socket was not told of: one
    /// refused before the socket closed, or any of an open one. What waits at
    /// the close has no socket to tell.
    fn untold(&self) -> Option<String> {
        self.by_port.iter().find_map(|(port, s)| {
            let (_, first) = (s.waiting.iter()).find(|(_, first)| s.open || first.is_some())?;
            let when = first.map_or(String::new(), |poll| format!(" (refused at poll {poll})"));
            Some(format!(
                "a datagram of the socket of port {port} never went{when}, and it was not told"
            ))
        })
    }
}

/// A datagram to the address behind the router that the host gave to its
/// device while no route led there, be it by the old router or as if the
/// address were on the link.
fn sent_without_a_route(poll: u32) -> Finding {
    finding(
        "withdrawn-route-used",
        "no RFC: fictionet-net's `set_routes`, \"The routes count at once, also for what already waits to be sent\"; the nearest is RFC 4861 6.3.5, of routers that advertise themselves (\"rather than continue sending traffic to the (deleted) router\")",
        Level::Docs,
        Who::Subject,
        "withdrawn route".into(),
        format!("a datagram went to an address that no route led to, at poll {poll}"),
    )
}

/// What is wrong with what the sockets of `host` are told and with what it
/// sends.
#[must_use]
pub fn judge(route: &WithdrawnRoute, host: &mut dyn Stack) -> Option<Finding> {
    let mut now = meet(route.v6, route.known, host);
    let way = [everywhere(neighbor(route.v6, 0))];
    if !host.device_room(route.room) || !host.set_routes(&way) {
        return None;
    }
    let mut senders = Senders::new(route, host);
    let mut answers: Vec<(i64, IpAddr)> = Vec::new();
    let mut is_up = true;
    let last = (route.visitors.iter())
        .map(|v| v.from + v.stays.unwrap_or(0))
        .chain(route.turns.iter().copied())
        .max()?;
    let end = last + SETTLE + (2 * route.answer_us / route.gap_us) as u32;
    for poll in 0..end {
        if poll < last {
            senders.keep_busy(route, poll, host);
        }
        senders.visit(route, poll, host);
        for _ in route.turns.iter().filter(|turn| **turn == poll) {
            is_up = !is_up;
            host.set_routes(if is_up { &way } else { &[] });
        }
        for (_, from) in answers.extract_if(.., |(at, _)| *at <= now) {
            host.receive(link_address(from, false));
        }
        let mut sent = Vec::new();
        host.poll(now, &mut sent);
        for frame in &sent {
            if let Some(to) = asked_for(frame) {
                answers.push((now + route.answer_us, to));
            }
            // The visitors alone send behind the router, and the device kept
            // nothing of the poll before.
            if !is_up && datagram(frame).is_some_and(|(port, _)| port >= VISITORS) {
                return Some(sent_without_a_route(poll));
            }
            senders.went(frame);
        }
        if !is_up && sent.len() < route.room {
            senders.refused(poll);
        }
        senders.ask(..VISITORS, host);
        if !route.asks_late || poll + 1 == end {
            senders.ask(VISITORS.., host);
        }
        // At the end too: what a socket was told of may have gone since.
        if let Some(why) = senders.astray() {
            return Some(finding(
                "send-error-astray",
                "RFC 1122 4.1.4 (\"The application interface to UDP MUST provide the full services of the IP/transport interface described in Section 3.4\") and 3.4 (\"SEND(...) => result\")",
                Level::Must,
                Who::Subject,
                "withdrawn route".into(),
                format!("{why}, at poll {poll}"),
            ));
        }
        now += route.gap_us;
    }
    Some(finding(
        "send-error-untold",
        "no RFC: fictionet-net's UDP `take_error`, \"Why a datagram of yours did not arrive, if the network has learned of it\"",
        Level::Docs,
        Who::Subject,
        "withdrawn route".into(),
        senders.untold()?,
    ))
}

#[cfg(test)]
mod tests {
    use super::super::plan::{DrawSettings, generate};

    #[test]
    fn the_draw_adds_a_withdrawn_route_and_changes_nothing_else() {
        // By family: all, and those with more neighbors than places.
        let mut n = [[0; 2]; 2];
        let before = DrawSettings {
            round20: true,
            ..DrawSettings::default()
        };
        let after = DrawSettings {
            round21: true,
            ..DrawSettings::default()
        };
        for seed in 20_000_001..20_001_001 {
            let mut s = generate(seed, 300, &after);
            if let Some(route) = s.withdrawn_route.take() {
                let of = &mut n[usize::from(route.v6)];
                of[0] += 1;
                of[1] += usize::from(route.known > 64 && !route.turns.is_empty());
            }
            assert_eq!(
                format!("{:?}", generate(seed, 300, &before)),
                format!("{s:?}")
            );
        }
        assert!(n.iter().flatten().all(|n| *n >= 30), "{n:?}");
    }
}
