//! Work counts of `prepare` (`crates/stack/verification/work/StackWork/Tcp/Prepare`),
//! on two sizes, its storage callbacks against a Rust copy of `prepareBound`
//! in `Bounds.lean`, in the states where it does its most work: every row
//! owing a segment and due for a tick; the head of the owed ring a reset
//! deferred at this time and every row owing a reset, so the walk moves each
//! row's reset onto the ring and offers the row again; and a walk over rows
//! with nothing to send to a row whose first SYN is still to go (its ISS
//! chosen and seated). `prepare` does not check the flights
//! (`assert_flights`), so nothing is taken off its callbacks.
#![allow(clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Layer;

use super::counting::{Bytes, CountRows, Host, OwedRing, Runs, Sizes, Tally, check, counted};
use super::plan::plan_bound;
use crate::common::Opens;
use crate::{Arenas, Bound, Conn, DEFERRED_OWED, Ends, NO_RESET, Owed, Reset, Run, Tcp, layout};
use fictionet_proto_tcp::segment::Network;

/// `planRowBound`.
fn plan_row_bound(r: usize, e: usize, f: usize, s: usize) -> usize {
    452 + plan_bound(r, f, s) + 8 * e
}

/// `offerBound`.
fn offer_bound(r: usize, e: usize, f: usize, s: usize) -> usize {
    166 + 2 * plan_row_bound(r, e, f, s)
}

/// `nextOwedBound`.
fn next_owed_bound(o: usize) -> usize {
    2 + 2 * o * (11 + 10 * o)
}

/// `chooseLenBound`.
fn choose_len_bound(n: usize, o: usize, r: usize, e: usize, f: usize, s: usize) -> usize {
    12 + 23 * n + n * (1 + 2 * offer_bound(r, e, f, s)) + 2 * next_owed_bound(o)
}

/// `prepareBound`.
fn prepare_bound(n: usize, o: usize, r: usize, e: usize, f: usize, s: usize) -> usize {
    11 + choose_len_bound(n, o, r, e, f, s)
}

/// A host of `sizes` whose rows each have a flight table of `flight` places,
/// its storage counting into `tally`.
fn host_with_flight(sizes: Sizes, flight: usize, tally: &Tally) -> Host {
    let config = sizes.config();
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Some(Conn::closed_with_flight(
                Bytes(vec![0; need.receive_bytes], tally.clone()),
                Bytes(vec![0; need.send_bytes], tally.clone()),
                Runs(vec![Run::EMPTY; need.early], tally.clone()),
                Runs(vec![Run::EMPTY; need.runs], tally.clone()),
                Runs(vec![Run::EMPTY; flight], tally.clone()),
            ))
        })
        .collect();
    let arenas = Arenas {
        rows: CountRows(rows, tally.clone()),
        owed: OwedRing(vec![NO_RESET; need.owed], tally.clone()),
    };
    Tcp::new(&config, arenas, [7; 32]).expect("the arenas fit the layout")
}

/// The sizes `prepareBound` names: `n` rows, `O` places of the owed ring, `R`
/// scoreboard places, `E` early places, `F` flight places, `S` send octets.
fn named(sizes: Sizes, flight: usize) -> (usize, usize, usize, usize, usize, usize) {
    let need = layout(&sizes.config());
    (
        need.rows,
        need.owed,
        need.runs,
        need.early,
        flight,
        need.send_bytes,
    )
}

fn small() -> (Sizes, usize) {
    (Sizes::rows(4), 8)
}

fn large() -> (Sizes, usize) {
    let mut s = Sizes::rows(32);
    s.bytes = 65536;
    s.runs = crate::runs_for(65536);
    (s, 64)
}

/// Every row listening on its own port, owing a segment, and due for a tick.
fn listening_owing_due(h: &mut Host) {
    let n = h.rows.0.len();
    for at in 0..n {
        h.listen(at, 1000 + at as u16, Bound::Any)
            .expect("a free row");
        let row = h.rows.0[at].as_mut().expect("a row");
        row.owes = true;
        row.incarnation.timers.wake = 0;
    }
}

/// A reset owed to a peer of the row at `at`.
fn owed_reset(at: usize) -> Owed {
    let mut o = NO_RESET;
    o.ends = Ends {
        network: Network::V4 {
            source: 0x0a00_0002,
            destination: 0x0a00_0063,
        },
        local_port: 1000 + at as u16,
        remote_port: 40000,
    };
    o.seq = 7;
    o.flags = crate::RST;
    o
}

/// A reset a row owes for `ends` (an ABORT's), not yet moved to the ring.
pub const fn row_reset(ends: Ends) -> Reset {
    Reset::Owed {
        ends,
        seq: 7,
        tos: 0,
        hop_limit: None,
        ts_present: false,
        ts_val: 0,
        ts_ecr: 0,
    }
}

/// Every row listening, owing, due, and owing a reset of its own; the head of
/// the owed ring a reset deferred at `NOW`, the ring's other places free.
fn deferred_resets(h: &mut Host) {
    listening_owing_due(h);
    let n = h.rows.0.len();
    for (at, row) in h.rows.0.iter_mut().enumerate() {
        row.as_mut().expect("a row").reset = row_reset(owed_reset(at).ends);
    }
    h.owed.0[0] = owed_reset(n);
    h.owed_start = 0;
    h.owed_len = 1;
    h.deferred_mask = DEFERRED_OWED;
    h.deferred_at = NOW;
}

/// Every row but the last listening, owing and due (each plans nothing); the
/// last with an active OPEN, its first SYN still to go.
fn walk_to_first_syn(h: &mut Host) {
    let n = h.rows.0.len();
    for at in 0..n - 1 {
        h.listen(at, 1000 + at as u16, Bound::Any)
            .expect("a free row");
        let row = h.rows.0[at].as_mut().expect("a row");
        row.owes = true;
        row.incarnation.timers.wake = 0;
    }
    let ends = Ends {
        network: Network::V4 {
            source: 0x0a00_0002,
            destination: 0x0a00_0063,
        },
        local_port: 2000,
        remote_port: 80,
    };
    h.connect(n - 1, ends, 5).expect("a free row");
    assert!(h.rows.0[n - 1].as_ref().expect("a row").syn_unsent());
}

/// The time `prepare` is called at; the host's clock is already there.
const NOW: u64 = 20;

/// The sizes with an owed ring of a place per row and one more.
fn ring_per_row((mut sizes, flight): (Sizes, usize)) -> (Sizes, usize) {
    sizes.owed = sizes.rows + 1;
    (sizes, flight)
}

fn one(state: impl Fn(&mut Host), sizes: (Sizes, usize), name: &str, sent: bool) -> (usize, usize) {
    one_then(state, sizes, name, sent, |_| true)
}

/// `prepare` at `NOW` on a host of the sizes in `state`: its callbacks and
/// `prepareBound`; whether it chose a segment is `sent`, and `after` holds of
/// the host it leaves.
fn one_then(
    state: impl Fn(&mut Host),
    (sizes, flight): (Sizes, usize),
    name: &str,
    sent: bool,
    after: impl Fn(&Host) -> bool,
) -> (usize, usize) {
    let tally = Tally::default();
    let mut h = host_with_flight(sizes, flight, &tally);
    h.clock = NOW;
    state(&mut h);
    let (c, header) = counted(&tally, || Layer::prepare(&mut h, NOW));
    assert_eq!(header.is_some(), sent, "prepare ({name}): a segment chosen");
    assert!(after(&h), "prepare ({name}): the host it leaves");
    let (n, o, r, e, f, s) = named(sizes, flight);
    std::println!("prepare ({name}): rows {n}: {c} callbacks");
    (c, prepare_bound(n, o, r, e, f, s))
}

#[test]
fn prepare_ticks_and_offers_every_owing_row() {
    check(
        "prepare, rows owing and due",
        one(listening_owing_due, small(), "rows owing and due", false),
        one(listening_owing_due, large(), "rows owing and due", false),
    );
}

#[test]
fn prepare_offers_every_row_twice_behind_deferred_resets() {
    let moved = |h: &Host| h.owed_len == h.rows.0.len() + 1;
    check(
        "prepare, deferred resets",
        one_then(
            deferred_resets,
            ring_per_row(small()),
            "deferred resets",
            false,
            moved,
        ),
        one_then(
            deferred_resets,
            ring_per_row(large()),
            "deferred resets",
            false,
            moved,
        ),
    );
}

#[test]
fn prepare_walks_to_a_first_syn() {
    check(
        "prepare, first SYN",
        one(walk_to_first_syn, small(), "first SYN", true),
        one(walk_to_first_syn, large(), "first SYN", true),
    );
}
