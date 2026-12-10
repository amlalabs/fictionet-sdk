//! Work counts of the plan lane's calls (`stack/verification/work/StackWork/Tcp`):
//! `unblocked`, `pull`, `wake`, `prepare` and the calls that take a fixed
//! number of steps, each on two sizes, its storage callbacks against a Rust
//! copy of its bound in `Bounds.lean`. A test build checks the flights
//! before some calls (`assert_flights`, not in the translation): its
//! callbacks are taken off, as in `hosts.rs`.
#![allow(dead_code, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Holds, Layer, Takes};

use super::counting::{
    Bytes, CountRows, Host, OwedRing, Runs, Sizes, check, counted, host,
};
use crate::common::Opens;
use crate::{Arenas, Bound, Conn, DEFERRED_ROWS, FAR, NO_RESET, Run, Tcp, layout};

/// `unblockedBound`.
fn unblocked_bound(n: usize) -> usize {
    2 * n + 4
}

/// `pullBound`.
fn pull_bound(n: usize) -> usize {
    5 * n + 6
}

/// `planBound`.
fn plan_bound(r: usize, f: usize, s: usize) -> usize {
    110 + 3 * r + (s + 3) * (13 + 15 * f + 2 * r)
}

/// `wakeBound`.
fn wake_bound(n: usize, r: usize, f: usize, s: usize) -> usize {
    12 + n * (2 + plan_bound(r, f, s)) + 3 * n
}

/// `deferredBound`, `singleRowIdleWakeBound`, `answerBound`.
const DEFERRED_BOUND: usize = 15;
const SINGLE_ROW_IDLE_WAKE_BOUND: usize = 3;
const ANSWER_BOUND: usize = 1;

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

/// Every row listening, on its own port, and marked as owing a segment: a
/// walk over the rows plans each one (its plan is an ACK it does not owe).
fn listening_owing(h: &mut Host) {
    let n = h.rows.0.len();
    for at in 0..n {
        h.listen(at, 1000 + at as u16, Bound::Any).expect("a free row");
        h.rows.0[at].as_mut().expect("a row").owes = true;
    }
}

/// The sizes the bounds name, for `sizes` and `flight` places: `n` rows, `R`
/// scoreboard places, `F` flight places, `S` send octets.
fn named(sizes: Sizes, flight: usize) -> (usize, usize, usize, usize) {
    let need = layout(&sizes.config());
    (need.rows, need.runs, flight, need.send_bytes)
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

#[test]
fn unblocked_walks_the_rows_once() {
    let one = |sizes: Sizes| {
        let mut h = host(sizes, 1);
        h.deferred_mask = DEFERRED_ROWS;
        let (c, ()) = counted(|| Layer::unblocked(&mut h));
        (c, unblocked_bound(layout(&sizes.config()).rows))
    };
    check("unblocked", one(small().0), one(large().0));
}

#[test]
fn pull_walks_the_rows_once() {
    let one = |sizes: Sizes| {
        let mut h = host(sizes, 1);
        h.reports_owed = true;
        let (fc, ()) = counted(|| h.assert_flights());
        let (c, _) = counted(|| Takes::pull(&mut h, 1));
        let c = c - fc;
        (c, pull_bound(layout(&sizes.config()).rows))
    };
    check("pull", one(small().0), one(large().0));
}

#[test]
fn wake_plans_every_owing_row() {
    let one = |(sizes, flight): (Sizes, usize)| {
        let mut h = host_with_flight(sizes, flight);
        listening_owing(&mut h);
        h.clock = FAR / 2;
        let (fc, ()) = counted(|| h.assert_flights());
        let (c, _) = counted(|| Layer::wake(&h));
        let c = c - fc;
        let (n, r, f, s) = named(sizes, flight);
        (c, wake_bound(n, r, f, s))
    };
    check("wake", one(small()), one(large()));
}

#[test]
fn prepare_offers_every_owing_row() {
    let one = |(sizes, flight): (Sizes, usize)| {
        let mut h = host_with_flight(sizes, flight);
        listening_owing(&mut h);
        let (fc, ()) = counted(|| h.assert_flights());
        let (c, header) = counted(|| Layer::prepare(&mut h, 1));
        let c = c - fc;
        assert!(header.is_none());
        let n = layout(&sizes.config()).rows;
        std::println!("prepare: rows {n}: {c} callbacks");
        (c, n)
    };
    let (s, l) = (one(small()), one(large()));
    // The callbacks per row of a walk that offers every row once.
    std::println!("prepare: small {} on {} rows, large {} on {} rows", s.0, s.1, l.0, l.1);
}

#[test]
fn fixed_calls_take_a_fixed_number_of_steps() {
    let one = |sizes: Sizes| {
        let mut h = host(sizes, 1);
        let (fc, ()) = counted(|| h.assert_flights());
        let (c, ()) = counted(|| Layer::deferred(&mut h, 1));
        std::println!("deferred: {c} callbacks, {fc} of them the flights' check");
        let c = c.saturating_sub(fc);
        assert!(c <= DEFERRED_BOUND);
        let (c1, _) = counted(|| h.single_row_idle_wake());
        assert!(c1 <= SINGLE_ROW_IDLE_WAKE_BOUND);
        let (c2, _) = counted(|| {
            Holds::release(&mut h, 1, None);
            let _ = Takes::held(&h);
            Takes::held_refused(&h, crate::TcpError::ConnectionDoesNotExist);
            Takes::refused(&mut h, 1, crate::TcpError::ConnectionDoesNotExist);
        });
        // `header`, `want` and `wrap` take a `NoUnit`, which has no value: no
        // caller can make them.
        assert!(c2 <= 4 * ANSWER_BOUND);
        (c + c1 + c2, DEFERRED_BOUND + SINGLE_ROW_IDLE_WAKE_BOUND + 4 * ANSWER_BOUND)
    };
    check("deferred, single_row_idle_wake, answers", one(small().0), one(large().0));
}
