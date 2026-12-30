//! Work counts of the plan lane's calls (`crates/stack/verification/work/StackWork/Tcp`):
//! `unblocked`, `pull`, `wake` and the calls that take a fixed number of
//! steps (`prepare` is in `prepare.rs`), each on two sizes, its storage
//! callbacks against a Rust copy of its bound in `Bounds.lean`. A test build checks the flights
//! before some calls (`assert_flights`, not in the translation): its
//! callbacks are taken off, as in `hosts.rs`.
#![allow(clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Holds, Layer, Takes};

use super::counting::{Bytes, CountRows, Host, OwedRing, Runs, Sizes, Tally, check, counted, host};
use crate::common::Opens;
use crate::{Arenas, Bound, Conn, DEFERRED_ROWS, FAR, NO_RESET, Run, Tcp};

/// `unblockedBound`.
fn unblocked_bound(n: usize) -> usize {
    23 * n + 4
}

/// `pullBound`.
fn pull_bound(n: usize) -> usize {
    5 * n + 8
}

/// `planBound`.
pub(super) fn plan_bound(r: usize, f: usize, s: usize) -> usize {
    155 + 12 * r + (s + 3) * (13 + 15 * f + 2 * r)
}

/// `wakeBound`.
fn wake_bound(n: usize, r: usize, f: usize, s: usize) -> usize {
    13 + n * (2 + plan_bound(r, f, s)) + 3 * n
}

/// `deferredBound`.
fn deferred_bound(o: usize) -> usize {
    64 + 6 * o
}

/// `idleWakeBound`.
fn idle_wake_bound(n: usize) -> usize {
    2 * n + 2
}

/// `answerBound`.
const ANSWER_BOUND: usize = 1;

/// A host of `sizes` whose rows each have a flight table of `flight` places,
/// its storage counting into `tally`.
fn host_with_flight(sizes: Sizes, flight: usize, tally: &Tally) -> Host {
    let config = sizes.config();
    let rows = (0..sizes.rows)
        .map(|_| {
            Some(Conn::closed_with_flight(
                Bytes(vec![0; sizes.bytes], tally.clone()),
                Bytes(vec![0; sizes.bytes], tally.clone()),
                Runs(vec![Run::EMPTY; sizes.early], tally.clone()),
                Runs(vec![Run::EMPTY; sizes.runs], tally.clone()),
                Runs(vec![Run::EMPTY; flight], tally.clone()),
            ))
        })
        .collect();
    let arenas = Arenas {
        rows: CountRows(rows, tally.clone()),
        owed: OwedRing(vec![NO_RESET; sizes.owed], tally.clone()),
    };
    Tcp::new(&config, arenas, [7; 32]).expect("the arenas fit")
}

/// Every row listening, on its own port, and marked as owing a segment: a
/// walk over the rows plans each one (its plan is an ACK it does not owe).
fn listening_owing(h: &mut Host) {
    let n = h.rows.0.len();
    for at in 0..n {
        h.listen(at, 1000 + at as u16, Bound::Any)
            .expect("a free row");
        h.rows.0[at].as_mut().expect("a row").owes = true;
    }
}

/// The sizes the bounds name, for `sizes` and `flight` places: `n` rows, `R`
/// scoreboard places, `F` flight places, `S` send octets.
fn named(sizes: Sizes, flight: usize) -> (usize, usize, usize, usize) {
    (sizes.rows, sizes.runs, flight, sizes.bytes)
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
    let tally = Tally::default();
    let one = |sizes: Sizes| {
        let mut h = host(sizes, 1, &tally);
        h.deferred_mask = DEFERRED_ROWS;
        let (c, ()) = counted(&tally, || Layer::unblocked(&mut h));
        (c, unblocked_bound(sizes.rows))
    };
    check("unblocked", one(small().0), one(large().0));
}

#[test]
fn pull_walks_the_rows_once() {
    let tally = Tally::default();
    let one = |sizes: Sizes| {
        let mut h = host(sizes, 1, &tally);
        h.reports_owed = true;
        let (fc, ()) = counted(&tally, || h.assert_flights());
        let (c, _) = counted(&tally, || Takes::pull(&mut h, 1));
        let c = c - fc;
        (c, pull_bound(sizes.rows))
    };
    check("pull", one(small().0), one(large().0));
}

#[test]
fn wake_plans_every_owing_row() {
    let tally = Tally::default();
    let one = |(sizes, flight): (Sizes, usize)| {
        let mut h = host_with_flight(sizes, flight, &tally);
        listening_owing(&mut h);
        h.clock = FAR / 2;
        let (fc, ()) = counted(&tally, || h.assert_flights());
        let (c, _) = counted(&tally, || Layer::wake(&h));
        let c = c - fc;
        let (n, r, f, s) = named(sizes, flight);
        (c, wake_bound(n, r, f, s))
    };
    check("wake", one(small()), one(large()));
}

#[test]
fn idle_wake_walks_the_rows_once() {
    let tally = Tally::default();
    let one = |sizes: Sizes| {
        let h = host(sizes, 1, &tally);
        let (c, _) = counted(&tally, || h.idle_wake());
        (c, idle_wake_bound(sizes.rows))
    };
    check("idle_wake", one(small().0), one(large().0));
}

/// The last row sent and owes more: the walk reads it first.
#[test]
fn idle_wake_reads_the_row_that_sent_first() {
    let tally = Tally::default();
    let sizes = large().0;
    let mut h = host(sizes, 1, &tally);
    h.turn = 0;
    h.rows.0[sizes.rows - 1].as_mut().expect("a row").owes = true;
    let (steps, wake) = counted(&tally, || h.idle_wake());
    assert_eq!((steps, wake), (2, 0));
}

#[test]
fn fixed_calls_take_a_fixed_number_of_steps() {
    let tally = Tally::default();
    let one = |sizes: Sizes| {
        let mut h = host(sizes, 1, &tally);
        let deferred = deferred_bound(sizes.owed);
        let (fc, ()) = counted(&tally, || h.assert_flights());
        let (c, ()) = counted(&tally, || Layer::deferred(&mut h, 1));
        std::println!("deferred: {c} callbacks, {fc} of them the flights' check");
        let c = c.saturating_sub(fc);
        assert!(c <= deferred);
        let (c1, _) = counted(&tally, || {
            Holds::release(&mut h, 1, None);
            let _ = Takes::held(&h);
            Takes::held_refused(&h, crate::TcpError::ConnectionDoesNotExist);
            Takes::refused(&mut h, 1, crate::TcpError::ConnectionDoesNotExist);
        });
        // `header`, `want` and `wrap` take a `NoUnit`, which has no value: no
        // caller can make them.
        assert!(c1 <= 4 * ANSWER_BOUND);
        (c + c1, deferred + 4 * ANSWER_BOUND)
    };
    check("deferred, answers", one(small().0), one(large().0));
}
