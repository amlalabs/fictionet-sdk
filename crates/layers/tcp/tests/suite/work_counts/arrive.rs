//! Work counts: `Takes::arrive`, with no device MTU and on a device of IP
//! MTU 1500, against `arriveBound` in
//! `crates/stack/verification/work/StackWork/Tcp/Bounds.lean`.
//!
//! Hosts of 4 rows with 8 flight places a row and of 32 rows with 24, every
//! row but the last two a listener on a port no segment here names, the
//! last a listener on port 80 and the one before it CLOSED, so every scan of
//! the rows reads them all. Each case hands one IP packet up and counts the
//! storage callbacks it makes: a segment for no row (short and long), the
//! same with the owed ring full (every place of the ring), a SYN the
//! listener takes, a SYN the full binding answers with a cookie, the ACK
//! confirming that cookie on a listener opened on port 80 since (the
//! cookie's accept and ISS seat), an ICMP error quoting a segment the
//! connection sent, the ACK completing the handshake, in-order text on the
//! connection (short and long), and an ICMP Fragmentation Needed for the
//! connection with every flight place holding a group larger than the new
//! path MTU allows (the walk over the `F` flight groups).
#![allow(clippy::pedantic, clippy::nursery)]

use fictionet_core::CookieKey;
use fictionet_core::layer::Takes;
use fictionet_interface_datagrams::{Datagram, IcmpMessage, Specific, Up, Upward};
use fictionet_interface_packets::LinkCast;
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

use super::counting::{
    Bytes, CountRows, Host, OwedRing, Runs, Sizes, Tally, check, counted, tally_of,
};
use crate::common::{F_ACK, F_SYN, Opens, pull, row_send, text_at};
use crate::flight::{Flight, SMALLEST_MSS};
use crate::{Arenas, Bound, Conn, NO_RESET, PROTOCOL, Run, State, Tcp, layout, wire};

const H: u32 = 0x0a00_0002;
const P: u32 = 0x0a00_0001;
const TO_H: Network = Network::V4 {
    source: P,
    destination: H,
};

/// `arriveRowBound R E F S V L` of Bounds.lean.
fn arrive_row_bound(r: usize, e: usize, f: usize, _s: usize, _v: usize, l: usize) -> usize {
    54733 + 3112 * r + 1353 * e + 144 * f + 303 * l + 82 * e * l
}

/// `advanceUnaBound R F` of Bounds.lean.
fn advance_una_bound(r: usize, f: usize) -> usize {
    323 + 29 * r + 3 * f
}

/// `arriveRowStepsBound R E F S V L` of Bounds.lean.
fn arrive_row_steps_bound(r: usize, e: usize, f: usize, s: usize, v: usize, l: usize) -> usize {
    arrive_row_bound(r, e, f, s, v, l) + advance_una_bound(r, f) + 200
}

/// `arriveBound n R E F S V L` of Bounds.lean.
fn arrive_bound(n: usize, r: usize, e: usize, f: usize, s: usize, v: usize, l: usize) -> usize {
    20 * n + 12 * l + 4 * arrive_row_steps_bound(r, e, f, s, v, l) + 18 * f + 5000
}

/// The sizes of a case's host: its rows, run tables and buffers, and the
/// places of each row's flight table.
#[derive(Clone, Copy, Debug)]
struct Shape {
    sizes: Sizes,
    flights: usize,
}

impl Shape {
    /// `rows` rows of 32 KiB buffers each way and `flights` flight places.
    fn new(rows: usize, flights: usize) -> Self {
        let bytes = 1 << 15;
        Self {
            sizes: Sizes {
                bytes,
                runs: crate::runs_for(bytes),
                ..Sizes::rows(rows)
            },
            flights,
        }
    }
}

/// A host of the shape, every row CLOSED with its flight table, its key from
/// `seed`, its storage counting into `tally`.
fn host(shape: Shape, seed: u32, tally: &Tally) -> Host {
    let need = layout(&shape.sizes.config());
    let rows = (0..need.rows)
        .map(|_| {
            Some(Conn::closed_with_flight(
                Bytes(vec![0; need.receive_bytes], tally.clone()),
                Bytes(vec![0; need.send_bytes], tally.clone()),
                Runs(vec![Run::EMPTY; need.early], tally.clone()),
                Runs(vec![Run::EMPTY; need.runs], tally.clone()),
                Runs(vec![Run::EMPTY; 2 * shape.flights], tally.clone()),
            ))
        })
        .collect();
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &shape.sizes.config(),
        Arenas {
            rows: CountRows(rows, tally.clone()),
            owed: OwedRing(vec![NO_RESET; need.owed], tally.clone()),
        },
        key,
    )
    .expect("the arenas fit the layout")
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

/// The packet handed up through `Takes::arrive`, on a device of IP MTU
/// `mtu` when there is one; its callbacks.
fn up(h: &mut Host, now: u64, p: &[u8], mtu: Option<u32>) -> usize {
    let endpoints = crate::common::endpoints(p);
    let d = Datagram {
        endpoints,
        traffic_class: p[1],
        delivery: endpoints.delivery(LinkCast::Unicast, false),
        source_class: endpoints.source_class(false, false),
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
    let tally = tally_of(h);
    let (c, _) = counted(&tally, || match mtu {
        None => {
            let _ = Takes::arrive(h, now, below);
        }
        Some(m) => {
            let _ = crate::common::on_device(h, m, |h| Takes::arrive(h, now, below));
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
    let e = crate::common::quoted_error(&p[..], 0, upper, p.len() as u32, PROTOCOL);
    let below = Up::Upward(Upward::Error {
        protocol: PROTOCOL,
        e,
    });
    let tally = tally_of(h);
    let (c, _) = counted(&tally, || match mtu {
        None => {
            let _ = Takes::arrive(h, now, below);
        }
        Some(m) => {
            let _ = crate::common::on_device(h, m, |h| Takes::arrive(h, now, below));
        }
    });
    c
}

/// Everything the host owes at `now`, sent and dropped; the sequence number
/// of the last SYN,ACK to the peer's `port`.
fn syn_ack_to(h: &mut Host, now: u64, port: u16) -> Option<u32> {
    let mut out = [0u8; 2048];
    let mut seq = None;
    while let Some((n, _)) = pull(h, &mut out, now) {
        let s = &out[..n];
        if u16::from_be_bytes([s[2], s[3]]) == port && s[13] & (F_SYN | F_ACK) == (F_SYN | F_ACK) {
            seq = Some(u32::from_be_bytes([s[4], s[5], s[6], s[7]]));
        }
    }
    seq
}

/// Everything the host owes at `now`, sent and dropped.
fn drain(h: &mut Host, now: u64) {
    let mut out = [0u8; 2048];
    while pull(h, &mut out, now).is_some() {}
}

/// The counts of each case on the shape's host, with the packet length of
/// each.
fn run(shape: Shape, mtu: Option<u32>) -> Vec<(&'static str, usize, usize)> {
    let rows = shape.sizes.rows;
    let tally = Tally::default();
    let mut h = host(shape, 1, &tally);
    h.set_cookie_key(CookieKey::new([11; 32]));
    for at in 0..rows - 2 {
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
    let iss = wire(row.incarnation.send.iss);

    let p = packet(&seg(40002, 80, 9000, 0, F_SYN, &[]));
    case(
        "SYN answered with a cookie",
        p.len(),
        up(&mut h, 3, &p, mtu),
    );
    let cookie = syn_ack_to(&mut h, 3, 40002).expect("the cookie SYN,ACK");
    h.listen(rows - 2, 80, Bound::Any).unwrap();
    let p = packet(&seg(40002, 80, 9001, cookie.wrapping_add(1), F_ACK, &[]));
    case("ACK confirming the cookie", p.len(), up(&mut h, 3, &p, mtu));
    let row = h.rows.0[rows - 2].as_ref().unwrap();
    assert_ne!(
        row.incarnation.state,
        State::Listen,
        "the cookie seated the listener"
    );
    drain(&mut h, 3);

    case(
        "ICMP error quoting a segment",
        0,
        icmp(&mut h, 4, 40001, iss, mtu),
    );

    let p = packet(&seg(40001, 80, 5001, iss.wrapping_add(1), F_ACK, &[]));
    drain(&mut h, 4);
    case(
        "ACK completing the handshake",
        p.len(),
        up(&mut h, 5, &p, mtu),
    );
    let row = h.rows.0[rows - 1].as_ref().unwrap();
    assert_eq!(row.incarnation.state, State::Established);
    let p = packet(&seg(40001, 80, 5001, iss.wrapping_add(1), F_ACK, &[3; 100]));
    case("text in order, short", p.len(), up(&mut h, 6, &p, mtu));
    drain(&mut h, 6);
    let p = packet(&seg(
        40001,
        80,
        5101,
        iss.wrapping_add(1),
        F_ACK,
        &[3; 1200],
    ));
    case("text in order, long", p.len(), up(&mut h, 7, &p, mtu));
    drain(&mut h, 7);

    // Every flight place holding a group of one packet larger than the
    // smallest MSS, of alternating lengths so no two join; the data sent.
    let packet_len = SMALLEST_MSS + 1;
    let total = (shape.flights as u64) * (packet_len + 1);
    let data = vec![0x5a; total as usize];
    assert_eq!(row_send(&mut h, rows - 1, &data).unwrap(), data.len());
    drain(&mut h, 7);
    let row = h.rows.0[rows - 1].as_mut().unwrap();
    let una = row.incarnation.send.una;
    assert!(row.incarnation.send.max >= una + total, "the data went out");
    let mut f = Flight::new(Some(Runs(
        vec![Run::EMPTY; 2 * shape.flights],
        tally.clone(),
    )));
    let mut at = una;
    for k in 0..shape.flights as u64 {
        let len = packet_len + (k % 2);
        f.record(at, at + len, una, 0);
        at += len;
    }
    row.flight = f;
    case(
        "ICMP Fragmentation Needed over the flight",
        0,
        icmp(&mut h, 8, 40001, wire(una), mtu),
    );
    drain(&mut h, 8);

    let mut port = 41000;
    while h.owed_len < h.owed.0.len() {
        let p = packet(&seg(port, 81, 1, 1, F_ACK, &[]));
        let _ = up(&mut h, 9, &p, mtu);
        port += 1;
    }
    let p = packet(&seg(port, 81, 1, 1, F_ACK, &[]));
    case(
        "for no row, owed ring full",
        p.len(),
        up(&mut h, 10, &p, mtu),
    );
    out
}

type BoundOf = fn(usize, usize, usize, usize, usize, usize, usize) -> usize;

fn compare(name: &str, mtu: Option<u32>, bound: BoundOf) {
    let (s0, s1) = (Shape::new(4, 8), Shape::new(32, 24));
    let small = run(s0, mtu);
    let large = run(s1, mtu);
    let b = |s: Shape, l: usize| {
        let z = s.sizes;
        bound(z.rows, z.runs, z.early, s.flights, z.bytes, z.bytes, l)
    };
    for ((case, l, c0), (_, l1, c1)) in small.iter().zip(large.iter()) {
        assert_eq!(l, l1);
        check(
            &format!("{name}: {case} ({l} octets)"),
            (*c0, b(s0, *l)),
            (*c1, b(s1, *l)),
        );
    }
}
#[test]
fn arrive_counts_within_arrive_bound() {
    compare("arrive", None, arrive_bound);
}

#[test]
fn arrive_on_a_device_counts_within_arrive_bound() {
    compare("arrive (device MTU 1500)", Some(1500), arrive_bound);
}
