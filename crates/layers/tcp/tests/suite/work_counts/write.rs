//! Work counts of the calls that write: the layer's `emit` and `unsent`,
//! and `Tcp::too_large_chosen`, each on two sizes, their storage callbacks
//! against Rust copies of `emitBound`, `unsentBound` and
//! `tooLargeChosenBound` in `crates/stack/verification/work/StackWork/Tcp/Bounds.lean`.
//!
//! A counting host's row 0 is connected to a peer, sends more text than one
//! segment holds, and every segment it sends is lost: its flight table
//! records them, and after the retransmission timer the host chooses a
//! retransmission. The calls are counted on that segment, and `emit` also on
//! an owed reset.
#![allow(clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Layer;
use fictionet_interface_datagrams::SendRefusal;
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

use super::counting::{Bytes, CountRows, Host, OwedRing, Runs, Sizes, Tally, check, counted};
use crate::common::{A_TO_B, B_TO_A, F_ACK, Opens, made, prepare, pull, row_send};
use crate::{Arenas, Bound, Conn, Ends, NO_RESET, Run, State, Syns, Tcp};

/// `emitBound O F R E L`.
fn emit_bound(o: usize, f: usize, r: usize, e: usize, l: usize) -> usize {
    EMIT + 6 * o + 49 * f + 5 * r + 8 * e + 100 * l
}

/// `unsentBound O F R`.
fn unsent_bound(o: usize, f: usize, r: usize) -> usize {
    UNSENT + 6 * o + 49 * f + 5 * r
}

/// `tooLargeChosenBound O F R`.
fn too_large_chosen_bound(o: usize, f: usize, r: usize) -> usize {
    TOO_LARGE + 6 * o + 44 * f + 5 * r
}

const EMIT: usize = 21000;
const UNSENT: usize = 10000;
const TOO_LARGE: usize = 10000;

/// The sizes a case is made with: the host's, and its rows' flight places.
#[derive(Clone, Copy)]
struct Case {
    sizes: Sizes,
    flight: usize,
}

fn small() -> Case {
    Case {
        sizes: Sizes::rows(4),
        flight: 8,
    }
}

fn large() -> Case {
    let mut sizes = Sizes::rows(32);
    sizes.bytes = 65536;
    sizes.runs = crate::runs_for(65536);
    Case { sizes, flight: 64 }
}

/// The places the bounds name: `O` of the owed ring, `F` flight groups, `R`
/// scoreboard runs, `E` early runs.
fn places(case: Case) -> (usize, usize, usize, usize) {
    (
        case.sizes.owed,
        case.flight,
        case.sizes.runs,
        case.sizes.early,
    )
}

/// A counting host of the case's sizes whose rows each have a flight table,
/// its storage counting into `tally`.
fn counting_host(case: Case, tally: &Tally) -> Host {
    let config = case.sizes.config();
    let rows = (0..case.sizes.rows)
        .map(|_| {
            Some(Conn::closed_with_flight(
                Bytes(vec![0; case.sizes.bytes], tally.clone()),
                Bytes(vec![0; case.sizes.bytes], tally.clone()),
                Runs(vec![Run::EMPTY; case.sizes.early], tally.clone()),
                Runs(vec![Run::EMPTY; case.sizes.runs], tally.clone()),
                Runs(vec![Run::EMPTY; case.flight], tally.clone()),
            ))
        })
        .collect();
    let arenas = Arenas {
        rows: CountRows(rows, tally.clone()),
        owed: OwedRing(vec![NO_RESET; case.sizes.owed], tally.clone()),
    };
    Tcp::new(&config, arenas, [3; 32]).expect("the arenas fit")
}

/// Row 0 of a counting host connected to a peer's listener on port 80, both
/// ESTABLISHED at time 1; the counting host's storage counts into `tally`.
fn connected(case: Case, tally: &Tally) -> (Host, crate::common::Host) {
    let mut a = counting_host(case, tally);
    let mut b = made(case.sizes.bytes, 2);
    b.listen(0, 80, Bound::Any).expect("a free row");
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).expect("a free row");
    let mut out = vec![0u8; 70000];
    for _ in 0..100 {
        let mut moved = false;
        while let Some((n, _)) = pull(&mut a, &mut out, 1) {
            let _ = b.take(&A_TO_B, &out[..n], Syns::Taken, 0, 1, 0);
            moved = true;
        }
        while let Some((n, _)) = pull(&mut b, &mut out, 1) {
            let _ = a.take(&B_TO_A, &out[..n], Syns::Taken, 0, 1, 0);
            moved = true;
        }
        if !moved {
            break;
        }
    }
    let row = a.rows.0[0].as_ref().expect("row 0");
    assert_eq!(row.incarnation.state, State::Established);
    (a, b)
}

/// The host's text sent and lost: as much as its send buffer holds, every
/// segment it sends at time 2 dropped. Then, past the retransmission timer,
/// the segment it chooses (a retransmission): its length.
fn retransmission(a: &mut Host) -> usize {
    let text = vec![7u8; 1 << 20];
    let sent = row_send(a, 0, &text).expect("a SEND");
    assert!(sent > 0);
    let mut out = vec![0u8; 70000];
    let mut lost = 0;
    while pull(a, &mut out, 2).is_some() {
        lost += 1;
    }
    assert!(lost > 0, "text sent");
    std::println!("write: {lost} segments lost");
    let (len, _) = prepare(a, 5_000).expect("a retransmission");
    len
}

/// An ACK from the peer to a port of the host no row has.
fn stray() -> Vec<u8> {
    let out = Outgoing {
        source_port: 999,
        destination_port: 4444,
        sequence: 5,
        acknowledgment: 77,
        flags: F_ACK,
        window: 1000,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

#[test]
fn emit_writes_a_retransmission_and_a_reset() {
    let tally = Tally::default();
    let one = |case: Case| {
        let (mut a, _b) = connected(case, &tally);
        let len = retransmission(&mut a);
        let mut out = vec![0u8; len];
        let (c, ()) = counted(&tally, || Layer::emit(&mut a, 5_000, &mut out[..]));
        // A segment for a port no row has: the host owes a reset and writes it.
        let _ = a.take(&B_TO_A, &stray(), Syns::Taken, 0, 5_000, 0);
        let (reset_len, _) = prepare(&mut a, 5_000).expect("a reset");
        let mut reset = vec![0u8; reset_len];
        let (c1, ()) = counted(&tally, || Layer::emit(&mut a, 5_000, &mut reset[..]));
        let (o, f, r, e) = places(case);
        std::println!(
            "emit: {len} octets: {c} callbacks, reset {reset_len} octets: {c1} callbacks"
        );
        assert!(c1 <= emit_bound(o, f, r, e, reset_len));
        (c, emit_bound(o, f, r, e, len))
    };
    check("emit", one(small()), one(large()));
}

#[test]
fn unsent_drops_a_retransmission() {
    let tally = Tally::default();
    let one = |case: Case| {
        let (mut a, _b) = connected(case, &tally);
        retransmission(&mut a);
        let (c, ()) = counted(&tally, || {
            Layer::unsent(&mut a, 5_000, SendRefusal::NoRoute)
        });
        let (o, f, r, _) = places(case);
        (c, unsent_bound(o, f, r))
    };
    check("unsent", one(small()), one(large()));
}

#[test]
fn too_large_chosen_lowers_the_segment_size() {
    let tally = Tally::default();
    let one = |case: Case| {
        let (mut a, _b) = connected(case, &tally);
        retransmission(&mut a);
        let (c, ()) = counted(&tally, || {
            a.too_large_chosen(5_000, crate::icmp::Limit::PathMtu(600))
        });
        let (o, f, r, _) = places(case);
        (c, too_large_chosen_bound(o, f, r))
    };
    check("too_large_chosen", one(small()), one(large()));
}

#[test]
fn local_send_refusal_advances_clock() {
    let tally = Tally::default();
    let (mut a, _peer) = connected(small(), &tally);
    let payload = [7; 1024];
    assert_eq!(row_send(&mut a, 0, &payload).expect("send"), payload.len());

    let (len, _) = prepare(&mut a, 2).expect("prepared send");
    assert!(len > 600);
    let refusal_time = 3;
    assert!(a.clock < refusal_time);
    a.too_large_chosen(refusal_time, crate::icmp::Limit::PathMtu(600));

    assert_eq!(a.clock, refusal_time);
}
