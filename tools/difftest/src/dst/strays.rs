//! Packets the network aims at a connection that are not part of it.
//!
//! An ICMP error of the other IP family names the connection's ports, and an
//! `IPv6` segment from an IPv4-mapped address (`::ffff:0:0/96`) names them
//! and its peer's IPv4 address. A stack that holds connections of both
//! families in one table can take either for the connection's own.
//!
//! No stack may change a connection for them, so the judge's record of the
//! wire leaves them out and no rule excuses a run by them, but for a listener
//! that a mapped SYN took, which is a finding of its own. The trace shows them.

use std::net::{IpAddr, Ipv4Addr};

use super::frames::{self, Ip4, Seg};
use super::judge::{Finding, Level, TENTATIVE_US, Who, finding};
use super::plan::{Conn, Forge, Icmp, Open, Rng, Scenario, icmp, opened_at};
use super::world::{Outcome, WireSide, forged, icmp_code, ip_frame_for, router_ip, tcp_ports};
use crate::link::Direction;
use crate::scenarios::{peer_ip, subject_ip};
use crate::stack::TcpState;
use crate::wire::flag;

/// The addresses of the packet that an error of the other family quotes. An
/// `ICMPv6` error that quotes mapped addresses comes from one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Quoted {
    /// Those the two hosts have in the error's family.
    Hosts,
    /// 127.0.0.6 at both ends, IPv4-mapped in `IPv6`.
    Loopback,
    /// The connection's own, as the error's family can write them: IPv4
    /// addresses mapped, `IPv6` addresses by their last 32 bits.
    Converted,
}

/// What a stray is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// An ICMP error of the other family about the last segment sent.
    OtherFamily(Icmp, Quoted),
    /// A segment from the sender's IPv4 address, mapped; a SYN also before
    /// the connection's first segment.
    MappedSegment(Forge),
}

/// A packet that is not the connection's.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stray {
    /// When (µs).
    pub at: i64,
    /// The connection it is aimed at.
    pub conn: usize,
    /// Toward the stack under test (`In`) or the peer (`Out`).
    pub toward: Direction,
    /// What it is.
    pub kind: Kind,
}

/// `s` with one to six strays in one scenario of five, from a draw of its
/// own: half of them come while their connection opens.
pub(super) fn draw(mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0f16_2026_1230_0016);
    if s.conns.is_empty() || !r.chance(20) {
        return s;
    }
    for _ in 0..r.range(1, 6) {
        let conn = r.range(0, s.conns.len() as u64 - 1) as usize;
        let c = &s.conns[conn];
        // Half of the errors are one that ends a connection that opens.
        let icmp = if r.chance(50) {
            Icmp::Unreachable(3)
        } else {
            icmp(&mut r)
        };
        let kind = if r.chance(50) {
            Kind::OtherFamily(
                icmp,
                r.pick(&[Quoted::Hosts, Quoted::Loopback, Quoted::Converted]),
            )
        } else {
            Kind::MappedSegment(r.pick(&[
                Forge::RstExact,
                Forge::RstInWindow(1),
                Forge::Syn,
                Forge::AckUnsent,
            ]))
        };
        // No link under 1280 octets carries IPv6 (RFC 8200 5).
        if s.mtu < 1280 && (!c.v6 || !matches!(kind, Kind::OtherFamily(..))) {
            continue;
        }
        let at = if r.chance(50) {
            // A host takes IPv6 only once its address is tested.
            let tested = if matches!(kind, Kind::OtherFamily(..)) && c.v6 {
                0
            } else {
                TENTATIVE_US
            };
            opened_at(c).max(tested) + r.log(1, 4 * s.chaos.delay_us.max(1) as u64) as i64
        } else {
            r.log(1, s.finish_at.max(2) as u64) as i64
        };
        s.strays.push(Stray {
            at,
            conn,
            toward: r.pick(&[Direction::In, Direction::Out]),
            kind,
        });
    }
    s.strays.sort_by_key(|x| x.at);
    s
}

const fn mapped(address: IpAddr) -> IpAddr {
    match address {
        IpAddr::V4(a) => IpAddr::V6(a.to_ipv6_mapped()),
        IpAddr::V6(_) => address,
    }
}

/// `address` in the other family, as [`Quoted::Converted`] says.
fn converted(address: IpAddr) -> IpAddr {
    match address {
        IpAddr::V4(_) => mapped(address),
        IpAddr::V6(a) => {
            let last = u128::from(a) as u32;
            IpAddr::from(last.to_be_bytes())
        }
    }
}

impl Stray {
    /// Its frame, when the wire has shown what it needs of its connection:
    /// `receiver` what the host it goes to sent there, `sender` the other.
    pub(super) fn frame(
        &self,
        c: &Conn,
        receiver: &WireSide,
        sender: &WireSide,
    ) -> Option<Vec<u8>> {
        let to_subject = self.toward == Direction::In;
        let host: fn(bool) -> IpAddr = if to_subject { subject_ip } else { peer_ip };
        let other: fn(bool) -> IpAddr = if to_subject { peer_ip } else { subject_ip };
        let error = |icmp: Icmp, src: IpAddr, quoted: &[u8]| {
            let v6 = src.is_ipv6();
            if v6 && icmp == Icmp::SourceQuench {
                return None;
            }
            let (kind, rest) = icmp_code(icmp, v6);
            Some(frames::icmp_error(src, host(v6), kind, rest, quoted))
        };
        let packet = match self.kind {
            Kind::OtherFamily(icmp, quoted) => {
                let last = frames::ip_of(receiver.frames.last()?);
                let view = frames::view(last)?;
                let v6 = !c.v6;
                let loopback = IpAddr::V4(Ipv4Addr::new(127, 0, 0, 6));
                let (from, to) = match quoted {
                    Quoted::Hosts => (host(v6), other(v6)),
                    Quoted::Loopback if v6 => (mapped(loopback), mapped(loopback)),
                    Quoted::Loopback => (loopback, loopback),
                    Quoted::Converted => (converted(view.src), converted(view.dst)),
                };
                let segment = &last[view.header..];
                let packet = frames::ip_packet(from, to, 6, segment, Ip4::default());
                let router = if v6 && quoted != Quoted::Hosts {
                    mapped(router_ip(false))
                } else {
                    router_ip(v6)
                };
                error(icmp, router, &packet)?
            }
            Kind::MappedSegment(forge) => {
                let ports = if to_subject {
                    (c.peer_port, c.subject_port)
                } else {
                    (c.subject_port, c.peer_port)
                };
                let segment = if forge == Forge::Syn && receiver.frames.is_empty() {
                    Seg {
                        sport: ports.0,
                        dport: ports.1,
                        flags: flag::SYN,
                        window: 1024,
                        ..Seg::default()
                    }
                } else {
                    forged(forge, ports, sender, receiver)?.0
                };
                let (src, dst) = (mapped(other(false)), host(true));
                let segment = frames::tcp(src, dst, &segment);
                frames::ip_packet(src, dst, 6, &segment, Ip4::default())
            }
        };
        Some(ip_frame_for(to_subject, &packet))
    }
}

/// Why a listener passes over a SYN from a mapped address.
pub(super) const MAPPED_SYN: &str =
    "RFC 6890 table 20 (::ffff:0:0/96: Source False); Linux tcp_v6_conn_request drops the SYN";

/// When the SYNs of connection `c` that go `way` were sent, or came.
fn syns(out: &Outcome, c: &Conn, way: Direction, sent: bool) -> impl Iterator<Item = i64> {
    let ports = if way == Direction::In {
        (c.peer_port, c.subject_port)
    } else {
        (c.subject_port, c.peer_port)
    };
    let events = out.events.iter();
    events
        .filter(move |e| e.direction == way && e.sent == sent)
        .filter(move |e| {
            tcp_ports(&e.frame)
                .is_some_and(|(from, to, flags)| (from, to) == ports && flags & flag::SYN != 0)
        })
        .map(|e| e.time_us)
}

/// Whether a SYN from a mapped address took the listener of connection `i`:
/// the stack under test's, which entered SYN-RECEIVED before any other SYN
/// came, or the peer's, which answered none that came after it.
pub(super) fn listener_taken(s: &Scenario, out: &Outcome, i: usize) -> Option<(Who, String)> {
    let c = &s.conns[i];
    let (listener, who) = match c.open {
        // A flood of SYNs takes it as well.
        _ if c.extra.syn_flood.is_some() => return None,
        Open::SubjectListens => (Direction::In, Who::Subject),
        Open::SubjectConnects => (Direction::Out, Who::Peer),
        Open::ClosedPort | Open::Simultaneous => return None,
    };
    let stray = s.strays.iter().find(|x| {
        (x.conn, x.toward) == (i, listener) && x.kind == Kind::MappedSegment(Forge::Syn)
    })?;
    let detail = if who == Who::Subject {
        let states = &out.subject[i].states;
        let (at, _) = states
            .iter()
            .find(|(at, state)| *at >= stray.at && *state == TcpState::SynReceived)?;
        if syns(out, c, Direction::In, false).any(|t| t <= *at) {
            return None;
        }
        format!("in SYN-RECEIVED at {at} us, before any other SYN")
    } else {
        if syns(out, c, Direction::In, true).next().is_some() {
            return None;
        }
        let at = syns(out, c, Direction::Out, false).find(|t| *t > stray.at)?;
        format!("no SYN,ACK for the SYN that came at {at} us")
    };
    Some((
        who,
        format!(
            "{detail}; one from a mapped address came at {} us",
            stray.at
        ),
    ))
}

/// The listeners a SYN from a mapped address took.
pub(super) fn checks(s: &Scenario, out: &Outcome) -> Vec<Finding> {
    let taken = |i| listener_taken(s, out, i).map(|(who, detail)| (i, who, detail));
    let found = (0..s.conns.len()).filter_map(taken);
    found
        .map(|(i, who, detail)| {
            let item = format!("conn {i}");
            finding(
                "mapped-syn-taken",
                MAPPED_SYN,
                Level::Should,
                who,
                item,
                detail,
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::plan::{DrawSettings, Extra, generate};
    use super::super::world::SubjectSide;
    use super::*;
    use crate::monitor::Event;

    #[test]
    fn the_draw_adds_strays_of_every_kind_and_changes_nothing_else() {
        // Per family of the connection: errors of the other family by what
        // they quote, and segments from a mapped address.
        let mut n = [[0; 4]; 2];
        let before = DrawSettings {
            round16: true,
            ..DrawSettings::default()
        };
        let after = DrawSettings {
            round17: true,
            ..DrawSettings::default()
        };
        for seed in 16_000_001..16_003_001 {
            let mut s = generate(seed, 300, &after);
            for x in std::mem::take(&mut s.strays) {
                let v6 = s.conns[x.conn].v6;
                n[usize::from(v6)][match x.kind {
                    Kind::OtherFamily(_, Quoted::Hosts) => 0,
                    Kind::OtherFamily(_, Quoted::Loopback) => 1,
                    Kind::OtherFamily(_, Quoted::Converted) => 2,
                    Kind::MappedSegment(_) => 3,
                }] += 1;
            }
            assert_eq!(
                format!("{:?}", generate(seed, 300, &before)),
                format!("{s:?}")
            );
        }
        assert!(n.iter().flatten().all(|n| *n >= 30), "{n:?}");
    }

    #[test]
    fn a_listener_that_opens_for_a_mapped_source_is_found() {
        let mut s = generate(1, 0, &DrawSettings::default());
        s.conns.truncate(1);
        s.conns[0].extra = Extra::default();
        let run = |s: &mut Scenario,
                   open,
                   toward,
                   states: &[(i64, TcpState)],
                   syns: &[(i64, Direction, bool)]| {
            s.conns[0].open = open;
            s.strays = vec![Stray {
                at: 10,
                conn: 0,
                toward,
                kind: Kind::MappedSegment(Forge::Syn),
            }];
            let c = &s.conns[0];
            let event = |&(time_us, direction, sent)| {
                let (sport, dport) = if direction == Direction::In {
                    (c.peer_port, c.subject_port)
                } else {
                    (c.subject_port, c.peer_port)
                };
                let segment = Seg {
                    sport,
                    dport,
                    flags: flag::SYN,
                    ..Seg::default()
                };
                let (src, dst) = (peer_ip(true), subject_ip(true));
                let segment = frames::tcp(src, dst, &segment);
                Event {
                    time_us,
                    direction,
                    sent,
                    frame: ip_frame_for(
                        true,
                        &frames::ip_packet(src, dst, 6, &segment, Ip4::default()),
                    ),
                    dropped: false,
                }
            };
            let mut side = SubjectSide::default();
            side.states = states.to_vec();
            let out = Outcome {
                events: syns.iter().map(event).collect(),
                subject: vec![side],
                ..Outcome::default()
            };
            let found = checks(s, &out);
            found.iter().map(|f| f.who).collect::<Vec<_>>()
        };
        let opened = [(0, TcpState::Listen), (10, TcpState::SynReceived)];
        let later = [(0, TcpState::Listen), (20, TcpState::SynReceived)];
        let (listens, connects) = (Open::SubjectListens, Open::SubjectConnects);
        let (to_us, to_peer) = (Direction::In, Direction::Out);
        assert_eq!(run(&mut s, listens, to_us, &opened, &[]), [Who::Subject]);
        // The peer's own SYN opened it, or nothing did.
        assert_eq!(
            run(&mut s, listens, to_us, &later, &[(20, to_us, false)]),
            []
        );
        assert_eq!(run(&mut s, listens, to_us, &opened[..1], &[]), []);
        // The peer's listener leaves our SYN without an answer, or answers it.
        let came = (20, to_peer, false);
        assert_eq!(run(&mut s, connects, to_peer, &[], &[came]), [Who::Peer]);
        assert_eq!(
            run(&mut s, connects, to_peer, &[], &[came, (21, to_us, true)]),
            []
        );
    }
}
