//! Work counts of `prepare` (`stack/verification/work/StackWork/Tcp/Prepare`),
//! on two sizes, its storage callbacks against a Rust copy of `prepareBound`
//! in `Bounds.lean`, in the states where it does its most work: every row
//! owing a segment and due for a tick, the owed ring holding resets marked
//! deferred (each row offered twice a round), and every row with a first SYN
//! to send (its ISS chosen and seated).
#![allow(dead_code, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::Layer;

use super::counting::{Bytes, CountRows, Host, OwedRing, Runs, Sizes, check, counted};
use crate::common::Opens;
use crate::{
    Arenas, Bound, Conn, DEFERRED_OWED, Ends, NO_RESET, Owed, Run, Tcp, layout,
};
use fictionet_proto_tcp::segment::Network;

/// `planBound`.
fn plan_bound(r: usize, f: usize, s: usize) -> usize {
    110 + 3 * r + (s + 3) * (13 + 15 * f + 2 * r)
}

/// `planRowBound`.
fn plan_row_bound(r: usize, e: usize, f: usize, s: usize) -> usize {
    436 + plan_bound(r, f, s) + 8 * e
}

/// `offerBound`.
fn offer_bound(r: usize, e: usize, f: usize, s: usize) -> usize {
    137 + 2 * plan_row_bound(r, e, f, s)
}

/// `chooseLenBound`.
fn choose_len_bound(n: usize, r: usize, e: usize, f: usize, s: usize) -> usize {
    12 + 2 * n + n * (1 + 2 * offer_bound(r, e, f, s))
}

/// `prepareBound`.
fn prepare_bound(n: usize, r: usize, e: usize, f: usize, s: usize) -> usize {
    9 + choose_len_bound(n, r, e, f, s)
}

/// A host of `sizes` whose rows each have a flight table of `flight` places.
fn host_with_flight(sizes: Sizes, flight: usize) -> Host {
    let config = sizes.config();
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Some(Conn::closed_with_flight(
                Bytes(vec![0; need.receive_bytes]),
                Bytes(vec![0; need.send_bytes]),
                Runs(vec![Run::EMPTY; need.early]),
                Runs(vec![Run::EMPTY; need.runs]),
                Runs(vec![Run::EMPTY; flight]),
            ))
        })
        .collect();
    let arenas = Arenas {
        rows: CountRows(rows),
        owed: OwedRing(vec![NO_RESET; need.owed]),
    };
    Tcp::new(&config, arenas, [7; 32]).expect("the arenas fit the layout")
}

/// The sizes `prepareBound` names: `n` rows, `R` scoreboard places, `E` early
/// places, `F` flight places, `S` send octets.
fn named(sizes: Sizes, flight: usize) -> (usize, usize, usize, usize, usize) {
    let need = layout(&sizes.config());
    (need.rows, need.runs, need.early, flight, need.send_bytes)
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
        h.listen(at, 1000 + at as u16, Bound::Any).expect("a free row");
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

/// The owed ring full of resets, marked as deferred at the clock.
fn owed_deferred(h: &mut Host) {
    let places = h.owed.0.len();
    for at in 0..places {
        h.owed.0[at] = owed_reset(at);
    }
    h.owed_start = 0;
    h.owed_len = places;
    h.deferred_mask = DEFERRED_OWED;
    h.deferred_at = h.clock;
}

/// Every row with an active OPEN, its first SYN still to go.
fn connecting(h: &mut Host) {
    let n = h.rows.0.len();
    for at in 0..n {
        let ends = Ends {
            network: Network::V4 {
                source: 0x0a00_0002,
                destination: 0x0a00_0063,
            },
            local_port: 2000 + at as u16,
            remote_port: 80,
        };
        h.connect(at, ends, 5).expect("a free row");
    }
}

fn one(state: fn(&mut Host), (sizes, flight): (Sizes, usize), name: &str) -> (usize, usize) {
    let mut h = host_with_flight(sizes, flight);
    h.clock = 10;
    state(&mut h);
    let (fc, ()) = counted(|| h.assert_flights());
    let (c, _) = counted(|| Layer::prepare(&mut h, 20));
    let c = c.saturating_sub(fc);
    let (n, r, e, f, s) = named(sizes, flight);
    std::println!("prepare ({name}): rows {n}: {c} callbacks");
    (c, prepare_bound(n, r, e, f, s))
}

#[test]
fn prepare_ticks_and_offers_every_owing_row() {
    check(
        "prepare, rows owing and due",
        one(listening_owing_due, small(), "rows owing and due"),
        one(listening_owing_due, large(), "rows owing and due"),
    );
}

#[test]
fn prepare_offers_every_row_twice_behind_deferred_resets() {
    let both = |h: &mut Host| {
        listening_owing_due(h);
        owed_deferred(h);
    };
    check(
        "prepare, deferred resets",
        one(both, small(), "deferred resets"),
        one(both, large(), "deferred resets"),
    );
}

#[test]
fn prepare_seats_a_first_syn() {
    check(
        "prepare, first SYNs",
        one(connecting, small(), "first SYNs"),
        one(connecting, large(), "first SYNs"),
    );
}
