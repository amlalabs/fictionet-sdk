//! Work counts: the row step of an arrival (`arrive_row_with`), on two sizes
//! of each table it walks and of the segment, against `arriveRowBound` of
//! `crates/stack/verification/work/StackWork/Tcp/Bounds.lean`.
//!
//! Each case sets up a row on the counting host (`counting.rs`), then runs
//! the row step itself on one segment and counts its storage callbacks:
//! text of many octets in order, text over many held early runs, a FIN
//! past them, an ACK with SACK blocks into a full scoreboard, an ACK
//! acknowledging many flight groups of a path retry, and a SYN on a
//! listener.
#![allow(clippy::pedantic, clippy::nursery)]

use super::counting::{
    Bytes, CountRows, Counting, OwedRing, Row, Runs, Tally, check, counted, tally_of,
};
use crate::common::Opens;
use crate::flight::{Flight, SMALLEST_MSS};
use crate::{ACK, Arenas, Bound, Config, Conn, Ends, FIN, NO_RESET, RESETS, Run, SYN, State, Syns};
use crate::{Tcp, layout, wire};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, SackBlock, Summary};

type Host = Tcp<Counting>;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const AB: Network = Network::V4 {
    source: A,
    destination: B,
};
const BA: Network = Network::V4 {
    source: B,
    destination: A,
};

/// `arriveRowBound R E F S V L` of `StackWork/Tcp/Bounds.lean`.
fn arrive_row_bound(r: usize, e: usize, f: usize, s: usize, v: usize, l: usize) -> usize {
    let _ = (s, v);
    let (c, ce, cr, cf, cl, cel) = ARRIVE_ROW_BOUND;
    c + ce * e + cr * r + cf * f + cl * l + cel * e * l
}

/// The coefficients of `arriveRowBound`: the constant, `E`, `R`, `F`, `L`,
/// `E * L`.
const ARRIVE_ROW_BOUND: (usize, usize, usize, usize, usize, usize) =
    (54_733, 1353, 3112, 144, 303, 82);

/// The sizes of one host's rows.
#[derive(Clone, Copy, Debug)]
struct Sizes {
    bytes: usize,
    runs: usize,
    early: usize,
    flights: usize,
}

impl Sizes {
    const fn config(&self) -> Config {
        Config {
            connections: 1,
            receive_bytes: self.bytes,
            send_bytes: self.bytes,
            runs: self.runs,
            early_runs: self.early,
            resets: RESETS,
        }
    }
}

/// A host of one row of the sizes, every callback counted (in `counted`)
/// into `tally`.
fn host(sizes: Sizes, seed: u32, tally: &Tally) -> Host {
    let need = layout(&sizes.config());
    let rows = (0..need.rows)
        .map(|_| {
            let rx = Bytes(vec![0; need.receive_bytes], tally.clone());
            let tx = Bytes(vec![0; need.send_bytes], tally.clone());
            let early = Runs(vec![Run::EMPTY; need.early], tally.clone());
            let sacked = Runs(vec![Run::EMPTY; need.runs], tally.clone());
            Some(if sizes.flights > 0 {
                Conn::closed_with_flight(
                    rx,
                    tx,
                    early,
                    sacked,
                    Runs(vec![Run::EMPTY; 2 * sizes.flights], tally.clone()),
                )
            } else {
                Conn::closed(rx, tx, early, sacked)
            })
        })
        .collect();
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &sizes.config(),
        Arenas {
            rows: CountRows(rows, tally.clone()),
            owed: OwedRing(vec![NO_RESET; need.owed], tally.clone()),
        },
        key,
    )
    .expect("the arenas fit the layout")
}

fn row(h: &mut Host) -> &mut Row {
    h.rows.0[0].as_mut().expect("a row")
}

fn row_ref(h: &Host) -> &Row {
    h.rows.0[0].as_ref().expect("a row")
}

/// A (of the sizes `a`) connected to B; neither uses timestamps. Both count
/// into `tally`.
fn established(a: Sizes, seed: u32, tally: &Tally) -> (Host, Host, u64) {
    let mut ha = host(a, seed, tally);
    let mut hb = host(
        Sizes {
            bytes: 1 << 16,
            runs: 64,
            early: 64,
            flights: 0,
        },
        seed + 1,
        tally,
    );
    hb.listen(0, 80, Bound::Any).expect("listen");
    row(&mut hb).set_timestamps(false);
    let ends = Ends {
        network: AB,
        local_port: 10000,
        remote_port: 80,
    };
    ha.connect(0, ends, 1).expect("connect");
    row(&mut ha).set_timestamps(false);
    let mut out = vec![0u8; 70000];
    let mut now = 1;
    while row_ref(&ha).incarnation.state != State::Established
        || row_ref(&hb).incarnation.state != State::Established
    {
        while let Some((n, _)) = crate::common::pull(&mut ha, &mut out, now) {
            hb.take(&AB, &out[..n], Syns::Taken, now);
        }
        while let Some((n, _)) = crate::common::pull(&mut hb, &mut out, now) {
            ha.take(&BA, &out[..n], Syns::Taken, now);
        }
        now += 1;
        assert!(now < 100, "handshake");
    }
    (ha, hb, now)
}

/// A segment from B to A.
fn from_b(seq: u64, ack: u64, flags: u8, text: &[u8], options: Summary) -> Vec<u8> {
    let seg = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags,
        window: u16::MAX,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&BA, &seg, 0, text.len()).expect("header");
    let mut out = vec![0u8; n + text.len()];
    out[n..].copy_from_slice(text);
    assert!(segment::write(&BA, &seg, &[], n, &mut out));
    out
}

/// The callbacks of the row step on `bytes` (from `network`).
fn row_step(h: &mut Host, network: &Network, bytes: &[u8], now: u64) -> usize {
    let decoded = segment::decode(network, bytes).expect("the segment decodes");
    let seg = crate::arrive::seg_of(&decoded, bytes.len());
    let key = h.key;
    let tally = tally_of(h);
    let r = row(h);
    let (calls, _) = counted(&tally, || {
        crate::arrive_row_with(
            r,
            &key,
            0,
            &decoded,
            seg,
            bytes,
            network,
            decoded.fields.source_port,
            decoded.fields.destination_port,
            false,
            false,
            now,
        )
    });
    calls
}

fn drain(h: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    while crate::common::pull(h, &mut out, now).is_some() {}
}

/// A receiver of `early` places holding `early` one-octet runs ahead of
/// RCV.NXT, a gap before each.
fn holding(early: usize, tally: &Tally) -> (Host, u64, u64, Sizes) {
    let sizes = Sizes {
        bytes: 1 << 16,
        runs: 4,
        early,
        flights: 0,
    };
    let (mut a, _, now) = established(sizes, 3, tally);
    let next = row_ref(&a).incarnation.recv.next;
    let ack = row_ref(&a).incarnation.send.next;
    for k in 0..early as u64 {
        let seg = from_b(next + 1 + 2 * k, ack, ACK, &[9], Summary::absent());
        a.take(&BA, &seg, Syns::Taken, now);
        drain(&mut a, now);
    }
    assert_eq!(row_ref(&a).early.len, early);
    (a, next, ack, sizes)
}

/// The bound at a host's sizes and a segment of `l` octets.
fn bound(s: Sizes, l: usize) -> usize {
    arrive_row_bound(s.runs, s.early, s.flights, s.bytes, s.bytes, l)
}

#[test]
fn text_over_held_runs() {
    let tally = Tally::default();
    let mut seen = Vec::new();
    for n in [4usize, 32] {
        let (mut a, next, ack, sizes) = holding(n, &tally);
        let text = vec![5u8; 2 * n + 1];
        let seg = from_b(next, ack, ACK, &text, Summary::absent());
        let calls = row_step(&mut a, &BA, &seg, 10);
        assert_eq!(row_ref(&a).early.len, 0, "every held run joined");
        println!(
            "arrive_row text over {n} held runs ({} octets): {calls} callbacks (bound {})",
            seg.len(),
            bound(sizes, seg.len())
        );
        seen.push((calls, bound(sizes, seg.len())));
    }
    check("arrive_row text over held runs", seen[0], seen[1]);
}

#[test]
fn text_in_order() {
    let tally = Tally::default();
    let mut seen = Vec::new();
    for n in [100usize, 1400] {
        let sizes = Sizes {
            bytes: 1 << 16,
            runs: 4,
            early: 4,
            flights: 0,
        };
        let (mut a, _, _) = established(sizes, 5, &tally);
        let next = row_ref(&a).incarnation.recv.next;
        let ack = row_ref(&a).incarnation.send.next;
        let text = vec![5u8; n];
        let seg = from_b(next, ack, ACK, &text, Summary::absent());
        let calls = row_step(&mut a, &BA, &seg, 10);
        assert_eq!(
            row_ref(&a).incarnation.recv.next,
            next + n as u64,
            "the text taken"
        );
        println!(
            "arrive_row text of {n} octets in order ({} octets): {calls} callbacks (bound {})",
            seg.len(),
            bound(sizes, seg.len())
        );
        seen.push((calls, bound(sizes, seg.len())));
    }
    check("arrive_row text in order", seen[0], seen[1]);
}

#[test]
fn fin_past_held_runs() {
    let tally = Tally::default();
    let mut seen = Vec::new();
    for n in [4usize, 32] {
        let (mut a, next, ack, sizes) = holding(n, &tally);
        let seg = from_b(
            next + 2 * n as u64 + 10,
            ack,
            ACK | FIN,
            &[],
            Summary::absent(),
        );
        let calls = row_step(&mut a, &BA, &seg, 10);
        println!(
            "arrive_row FIN past {n} held runs: {calls} callbacks (bound {})",
            bound(sizes, seg.len())
        );
        seen.push((calls, bound(sizes, seg.len())));
    }
    check("arrive_row FIN past held runs", seen[0], seen[1]);
}

/// A sender with a scoreboard of `runs` places, data in flight, and the
/// board full: `runs` SACKed runs of five octets, a gap before each.
fn full_board(runs: usize, tally: &Tally) -> (Host, u64, Sizes) {
    let sizes = Sizes {
        bytes: 1 << 16,
        runs,
        early: 4,
        flights: 0,
    };
    let (mut a, _, now) = established(sizes, 7, tally);
    let data = vec![0x5a; 12 * runs + 64];
    assert_eq!(
        crate::common::row_send(&mut a, 0, &data).unwrap(),
        data.len()
    );
    drain(&mut a, now);
    let una = row_ref(&a).incarnation.send.una;
    let max = row_ref(&a).incarnation.send.max;
    assert!(max >= una + 10 * runs as u64 + 20, "the data went out");
    let peer = row_ref(&a).incarnation.recv.next;
    let mut at = 0;
    while at < runs {
        let mut options = Summary::absent();
        let mut k = 0;
        while k < 4 && at < runs {
            let left = una + 2 + 10 * at as u64;
            options.sack[k] = SackBlock {
                left: wire(left),
                right: wire(left + 5),
            };
            k += 1;
            at += 1;
        }
        options.sack_len = k as u8;
        let seg = from_b(peer, una, ACK, &[], options);
        a.take(&BA, &seg, Syns::Taken, now);
    }
    assert_eq!(row_ref(&a).sacked.len, runs, "the board is full");
    (a, una, sizes)
}

#[test]
fn sack_blocks_into_a_full_board() {
    let tally = Tally::default();
    let mut seen = Vec::new();
    for n in [4usize, 32] {
        let (mut a, una, sizes) = full_board(n, &tally);
        let peer = row_ref(&a).incarnation.recv.next;
        // Four new blocks past the board's runs: each is looked for and
        // added, walking the full board.
        let mut options = Summary::absent();
        for k in 0..4 {
            let left = una + 2 + 10 * (n + k) as u64;
            options.sack[k] = SackBlock {
                left: wire(left),
                right: wire(left + 5),
            };
        }
        options.sack_len = 4;
        let seg = from_b(peer, una, ACK, &[], options);
        let calls = row_step(&mut a, &BA, &seg, 20);
        println!(
            "arrive_row 4 SACK blocks into a full board of {n}: {calls} callbacks (bound {})",
            bound(sizes, seg.len())
        );
        seen.push((calls, bound(sizes, seg.len())));
    }
    check("arrive_row SACK into a full board", seen[0], seen[1]);
}

/// A sender with a flight table of `groups` places, every place holding a
/// group of one packet under a path retry, and the data sent.
fn flights(groups: usize, tally: &Tally) -> (Host, u64, Sizes) {
    let sizes = Sizes {
        bytes: 1 << 16,
        runs: 4,
        early: 4,
        flights: groups,
    };
    let (mut a, _, now) = established(sizes, 11, tally);
    let packet = SMALLEST_MSS + 1;
    let total = (groups as u64) * (packet + 1);
    let data = vec![0x5a; total as usize];
    assert_eq!(
        crate::common::row_send(&mut a, 0, &data).unwrap(),
        data.len()
    );
    drain(&mut a, now);
    let r = row(&mut a);
    let una = r.incarnation.send.una;
    let max = r.incarnation.send.max;
    assert!(max >= una + total, "the data went out");
    // Groups of packets of alternating lengths, so no two join.
    let mut f = Flight::new(Some(Runs(vec![Run::EMPTY; 2 * groups], tally.clone())));
    let mut at = una;
    for k in 0..groups as u64 {
        let len = packet + (k % 2);
        f.record(at, at + len, una, 0);
        at += len;
    }
    f.begin_retry(una, at, SMALLEST_MSS, false);
    r.flight = f;
    assert!(r.flight.has_retry(), "a path retry runs");
    (a, at, sizes)
}

#[test]
fn ack_of_many_flight_groups() {
    let tally = Tally::default();
    let mut seen = Vec::new();
    for n in [8usize, 24] {
        let (mut a, end, sizes) = flights(n, &tally);
        let peer = row_ref(&a).incarnation.recv.next;
        let seg = from_b(peer, end, ACK, &[], Summary::absent());
        let calls = row_step(&mut a, &BA, &seg, 20);
        println!(
            "arrive_row ACK of {n} flight groups: {calls} callbacks (bound {})",
            bound(sizes, seg.len())
        );
        seen.push((calls, bound(sizes, seg.len())));
    }
    check("arrive_row ACK of flight groups", seen[0], seen[1]);
}

#[test]
fn syn_on_a_listener() {
    let tally = Tally::default();
    let mut seen = Vec::new();
    for text in [0usize, 512] {
        let sizes = Sizes {
            bytes: 1 << 16,
            runs: 4,
            early: 4,
            flights: 0,
        };
        let mut a = host(sizes, 13, &tally);
        a.listen(0, 10000, Bound::Any).expect("listen");
        let data = vec![1u8; text];
        let seg = from_b(77_000, 0, SYN, &data, Summary::absent());
        let calls = row_step(&mut a, &BA, &seg, 5);
        assert_eq!(row_ref(&a).incarnation.state, State::SynReceived);
        println!(
            "arrive_row SYN on a listener ({} octets): {calls} callbacks (bound {})",
            seg.len(),
            bound(sizes, seg.len())
        );
        seen.push((calls, bound(sizes, seg.len())));
    }
    check("arrive_row SYN on a listener", seen[0], seen[1]);
}
