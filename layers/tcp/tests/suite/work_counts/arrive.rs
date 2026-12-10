//! Work counts: `Takes::arrive` and `Tcp::arrive_with_mtu`, against
//! `arriveBound` and `arriveWithMtuBound` in
//! `stack/verification/work/StackWork/Tcp/Bounds.lean`.
//!
//! Hosts of 4 and 32 rows, every row but the last a listener on a port no
//! segment here names and the last a listener on port 80, so every scan of
//! the rows reads them all. Each case hands one IP packet up and counts the
//! storage callbacks it makes: a segment for no row (short and long), the
//! same with the owed ring full, a SYN the listener takes, a SYN the full
//! binding answers with a cookie, an ICMP error quoting a segment the
//! connection sent, and in-order text on the connection (short and long).
//! The counting rows hold no flight table (`Conn::closed`), so `F` is 0, and
//! the row step's work `K` is a stand-in until the arrive-row lane's
//! `arriveRowBound` lands: the row's run tables and the segment's octets.
#![allow(clippy::pedantic, clippy::nursery)]

use fictionet_core::CookieKey;
use fictionet_core::layer::Takes;
use fictionet_interface_datagrams::{
    Datagram, Errored, IcmpMessage, LinkCast, Specific, Up, Upward,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

use super::counting::{Host, Sizes, check, counted, host};
use crate::common::{F_ACK, F_SYN, Opens, pull, text_at};
use crate::{Bound, PROTOCOL, State};

const H: u32 = 0x0a00_0002;
const P: u32 = 0x0a00_0001;
const TO_H: Network = Network::V4 {
    source: P,
    destination: H,
};

/// `arriveBound n F L K` of Bounds.lean.
fn arrive_bound(n: usize, f: usize, l: usize, k: usize) -> usize {
    20 * n + 12 * l + 4 * k + 18 * f + 4000
}

/// `arriveWithMtuBound n F L K` of Bounds.lean.
fn arrive_with_mtu_bound(n: usize, f: usize, l: usize, k: usize) -> usize {
    20 * n + 12 * l + 4 * k + 18 * f + 4000
}

/// The stand-in for the row step's work: its run tables and the segment.
fn row_step(sizes: Sizes, l: usize) -> usize {
    4 * (sizes.runs + sizes.early) + 2 * l + 400
}

/// A segment from the peer's `from` port to the host's `to` port.
fn seg(from: u16, to: u16, seq: u32, ack: u32, flags: u8, text: &[u8]) -> Vec<u8> {
    let out = Outgoing {
        source_port: from,
        destination_port: to,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&TO_H, &out, &[]).expect("fits");
    text_at(&TO_H, &header.bytes[..header.len as usize], seq, text)
}

/// `seg` behind an IPv4 header from the peer to the host.
fn packet(seg: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + seg.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = PROTOCOL;
    p[12..16].copy_from_slice(&P.to_be_bytes());
    p[16..20].copy_from_slice(&H.to_be_bytes());
    p.extend_from_slice(seg);
    p
}

/// The packet handed up, through `Takes::arrive` (`mtu` none) or
/// `arrive_with_mtu`; its callbacks.
fn up(h: &mut Host, now: u64, p: &[u8], mtu: Option<u32>) -> usize {
    let d = Datagram {
        packet: p,
        start: 20,
        end: p.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    };
    let below = Up::Upward(Upward::Transport {
        protocol: PROTOCOL,
        d,
    });
    let (c, _) = counted(|| match mtu {
        None => {
            let _ = Takes::arrive(h, now, below);
        }
        Some(m) => {
            let _ = h.arrive_with_mtu(now, below, m);
        }
    });
    c
}

/// An ICMPv4 Fragmentation Needed quoting the host's segment from port 80 to
/// the peer's `port` with sequence number `seq`, handed up; its callbacks.
fn icmp(h: &mut Host, now: u64, port: u16, seq: u32, mtu: Option<u32>) -> usize {
    let message = IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, 0x02, 0x40],
    };
    let mut p = vec![message.kind, message.code, 0, 0];
    p.extend_from_slice(&message.rest);
    let mut header = [0u8; 20];
    header[0] = 0x45;
    header[2..4].copy_from_slice(&40u16.to_be_bytes());
    header[9] = PROTOCOL;
    header[12..16].copy_from_slice(&H.to_be_bytes());
    header[16..20].copy_from_slice(&P.to_be_bytes());
    p.extend_from_slice(&header);
    let upper = p.len() as u32;
    p.extend_from_slice(&80u16.to_be_bytes());
    p.extend_from_slice(&port.to_be_bytes());
    p.extend_from_slice(&seq.to_be_bytes());
    let e = Errored {
        packet: &p[..],
        start: 0,
        upper,
        end: p.len() as u32,
        protocol: PROTOCOL,
        hop_limit: 64,
        fragment_header: false,
        specific: Specific::Destination,
    };
    let below = Up::Upward(Upward::Error {
        protocol: PROTOCOL,
        e,
    });
    let (c, _) = counted(|| match mtu {
        None => {
            let _ = Takes::arrive(h, now, below);
        }
        Some(m) => {
            let _ = h.arrive_with_mtu(now, below, m);
        }
    });
    c
}

/// Everything the host owes at `now`, sent and dropped.
fn drain(h: &mut Host, now: u64) {
    let mut out = [0u8; 2048];
    while pull(h, &mut out, now).is_some() {}
}

/// The counts of each case on `rows` rows, with the packet length of each.
fn run(rows: usize, mtu: Option<u32>) -> (Sizes, Vec<(&'static str, usize, usize)>) {
    let sizes = Sizes::rows(rows);
    let mut h = host(sizes, 1);
    h.set_cookie_key(CookieKey::new([11; 32]));
    for at in 0..rows - 1 {
        h.listen(at, 2000 + at as u16, Bound::Any).unwrap();
    }
    h.listen(rows - 1, 80, Bound::Any).unwrap();
    let mut out = Vec::new();
    let mut case = |name, len, c| out.push((name, len, c));

    let p = packet(&seg(40000, 81, 1000, 1, F_ACK, &[]));
    case("for no row, short", p.len(), up(&mut h, 1, &p, mtu));
    let p = packet(&seg(40000, 81, 1000, 1, F_ACK, &[7; 1200]));
    case("for no row, long", p.len(), up(&mut h, 1, &p, mtu));

    let p = packet(&seg(40001, 80, 5000, 0, F_SYN, &[]));
    case("SYN the listener takes", p.len(), up(&mut h, 2, &p, mtu));
    drain(&mut h, 2);
    let row = h.rows.0[rows - 1].as_ref().unwrap();
    assert_eq!(row.incarnation.state, State::SynReceived);
    let iss = crate::wire(row.incarnation.send.iss);

    let p = packet(&seg(40002, 80, 9000, 0, F_SYN, &[]));
    case("SYN answered with a cookie", p.len(), up(&mut h, 3, &p, mtu));
    drain(&mut h, 3);

    case("ICMP error quoting a segment", 0, icmp(&mut h, 4, 40001, iss, mtu));

    let p = packet(&seg(40001, 80, 5001, iss.wrapping_add(1), F_ACK, &[]));
    drain(&mut h, 4);
    case("ACK completing the handshake", p.len(), up(&mut h, 5, &p, mtu));
    let row = h.rows.0[rows - 1].as_ref().unwrap();
    assert_eq!(row.incarnation.state, State::Established);
    let p = packet(&seg(40001, 80, 5001, iss.wrapping_add(1), F_ACK, &[3; 100]));
    case("text in order, short", p.len(), up(&mut h, 6, &p, mtu));
    drain(&mut h, 6);
    let p = packet(&seg(40001, 80, 5101, iss.wrapping_add(1), F_ACK, &[3; 1200]));
    case("text in order, long", p.len(), up(&mut h, 7, &p, mtu));
    drain(&mut h, 7);

    let mut port = 41000;
    while h.owed_len < h.owed.0.len() {
        let p = packet(&seg(port, 81, 1, 1, F_ACK, &[]));
        let _ = up(&mut h, 8, &p, mtu);
        port += 1;
    }
    let p = packet(&seg(port, 81, 1, 1, F_ACK, &[]));
    case("for no row, owed ring full", p.len(), up(&mut h, 9, &p, mtu));
    (sizes, out)
}

fn compare(name: &str, mtu: Option<u32>, bound: fn(usize, usize, usize, usize) -> usize) {
    let (s0, small) = run(4, mtu);
    let (s1, large) = run(32, mtu);
    for ((case, l, c0), (_, l1, c1)) in small.iter().zip(large.iter()) {
        assert_eq!(l, l1);
        let b0 = bound(s0.rows, 0, *l, row_step(s0, *l));
        let b1 = bound(s1.rows, 0, *l, row_step(s1, *l));
        check(&format!("{name}: {case} ({l} octets)"), (*c0, b0), (*c1, b1));
    }
}

#[test]
fn arrive_counts_within_arrive_bound() {
    compare("arrive", None, arrive_bound);
}

#[test]
fn arrive_with_mtu_counts_within_its_bound() {
    compare("arrive_with_mtu", Some(1500), arrive_with_mtu_bound);
}
