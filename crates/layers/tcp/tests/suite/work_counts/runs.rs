//! Work counts: the assemble and output run-table loops.
//!
//! Each loop here walks a slice of runs that it reads without a callback,
//! so the check is a witness run: the loop's worst input on a table of 4
//! runs and on a table of 64, with what it answers showing that it walked
//! every run of the table and no more (the loop bounds of
//! `TcpWork/Loops/Assemble*.lean` count `len` rounds). Each table call reads
//! its rows with one callback, the `storage` step of `Runs.first_hole` and
//! `Runs.add_at`.
#![allow(clippy::pedantic, clippy::nursery)]

use std::cell::Cell;
use std::rc::Rc;

use crate::assemble::{Run, Runs};
use crate::flight::Flight;

/// One test's callback count, shared by every table the test makes.
type Tally = Rc<Cell<usize>>;

fn hit(c: &Cell<usize>) {
    c.set(c.get() + 1);
}

/// Rows that count the callbacks reading them into their tally.
struct Rows(Vec<Run>, Tally);

impl AsRef<[Run]> for Rows {
    fn as_ref(&self) -> &[Run] {
        hit(&self.1);
        &self.0
    }
}

impl AsMut<[Run]> for Rows {
    fn as_mut(&mut self) -> &mut [Run] {
        hit(&self.1);
        &mut self.0
    }
}

/// A table of `capacity` rows holding `n` runs `[10k + 10, 10k + 15)`,
/// apart from each other, so no two merge; its rows count into `tally`.
fn table(capacity: usize, n: usize, tally: &Tally) -> Runs<Rows> {
    let mut runs = Runs::new(Rows(vec![Run::EMPTY; capacity], tally.clone()));
    for k in 0..n as u64 {
        assert!(runs.add(10 * k + 10, 10 * k + 15));
    }
    assert_eq!(runs.len, n);
    runs
}

const SIZES: [usize; 2] = [4, 64];

#[test]
fn first_hole_walks_the_table_once() {
    let tally = Tally::default();
    for n in SIZES {
        let runs = table(n, n, &tally);
        // Past every run: each is skipped, `len` rounds, then the end.
        let from = 10 * n as u64 + 20;
        let before = tally.get();
        assert_eq!(runs.first_hole(from, from + 100), (from, from + 100));
        assert_eq!(tally.get() - before, 1);
        // Inside the first run: the walk runs to the first gap.
        assert_eq!(runs.first_hole(10, 1000), (15, 20));
        println!("first_hole: {n} runs, past all: walked {n} runs");
    }
}

#[test]
fn add_shifts_and_merges_at_most_the_table() {
    let tally = Tally::default();
    for n in SIZES {
        // Before every run of a table with one place left: `len` shifts up.
        let mut runs = table(n + 1, n, &tally);
        let before = tally.get();
        assert!(runs.add(0, 5));
        assert_eq!(tally.get() - before, 1);
        assert_eq!(runs.len, n + 1);
        assert_eq!(
            (runs.rows.0[0].start, runs.rows.0[n].start),
            (0, 10 * n as u64)
        );
        // Over every run: `len` merged, the rest shifted down.
        let mut runs = table(n, n, &tally);
        assert!(runs.add(9, 10 * n as u64 + 20));
        assert_eq!(runs.len, 1);
        // A full table: the new run past the last place is not kept.
        let mut runs = table(n, n, &tally);
        assert!(!runs.add(10 * n as u64 + 100, 10 * n as u64 + 105));
        assert_eq!(runs.len, n);
        println!("add: {n} runs: shifted {n} up, merged {n} into 1");
    }
}

#[test]
fn reached_and_prune_below_walk_the_table_once() {
    let tally = Tally::default();
    for n in SIZES {
        let top = 10 * n as u64 + 5;
        // Every run starts at or below `top`: all reached, all removed.
        let mut runs = table(n, n, &tally);
        assert_eq!(runs.reached(top), top);
        assert_eq!(runs.len, 0);
        // From the first run's start: it stops at the first gap.
        let mut runs = table(n, n, &tally);
        assert_eq!(runs.reached(10), 15);
        assert_eq!(runs.len, n - 1);
        let mut runs = table(n, n, &tally);
        runs.prune_below(top);
        assert_eq!(runs.len, 0);
        assert_eq!(runs.dropped, 0);
        println!("reached, prune_below: {n} runs, all below: removed {n}");
    }
}

#[test]
fn lost_edge_and_pipe_walk_the_table_once() {
    let tally = Tally::default();
    for n in SIZES {
        let mut runs = table(n, n, &tally);
        // No run counts (all below `dropped`) and no octet limit: all walked.
        runs.dropped = u64::MAX;
        assert_eq!(runs.lost_edge(0), 0);
        let runs = table(n, n, &tally);
        let max = 10 * n as u64 + 10;
        // Every gap below `max`, none of it past the edge or below `rxt`.
        assert_eq!(runs.pipe(0, max, u64::MAX, 0), 0);
        // Each gap counted once below the edge at 0: 10 before the first
        // run, then 5 after each.
        assert_eq!(runs.pipe(0, max, 0, 0), 10 + 5 * n as u64);
        println!("lost_edge, pipe: {n} runs walked");
    }
}

#[test]
fn shift_for_stops_at_fourteen() {
    // One round a shift: the answer is the rounds the loop ran.
    for (capacity, rounds) in [
        (0, 0),
        (65535, 0),
        (65536, 1),
        (65535 << 4, 4),
        (usize::MAX, 14),
    ] {
        assert_eq!(crate::output::shift_for(capacity), rounds);
        println!("shift_for({capacity}): {rounds} rounds");
    }
}

/// The loop of `output::next_path_retry_hole` (a private function), with
/// its own callees, counting its rounds.
fn retry_hole_rounds(
    flights: &Flight<Vec<Run>>,
    sacked: &Runs<Rows>,
    una: u64,
    edge: u64,
    mss: u64,
) -> (Option<(u64, u64)>, usize) {
    let mut cursor = flights.retry_at();
    let mut scanning = true;
    let mut found = None;
    let mut rounds = 0;
    while scanning {
        rounds += 1;
        if let Some(packet) = flights.oversized(cursor, una, mss) {
            let (start, end) = sacked.first_hole(packet.start, packet.end.min(edge));
            if start < end {
                found = Some((start, end));
                scanning = false;
            } else {
                scanning = packet.end < edge;
                cursor = packet.end;
            }
        } else {
            scanning = false;
        }
    }
    (found, rounds)
}

#[test]
fn retry_hole_walks_one_round_a_packet() {
    let tally = Tally::default();
    // One flight group of `packets` packets of 1000 octets, each over the
    // MSS of 512, every one of them SACKed by one run: the loop takes one
    // round a packet, with one group and one SACKed run in the tables.
    for packets in [4u64, 64] {
        let una = 100;
        let edge = una + 1000 * packets;
        let mut flights = Flight::new(Some(vec![Run::EMPTY; 8]));
        for k in 0..packets {
            flights.record(una + 1000 * k, una + 1000 * (k + 1), una, 0);
        }
        flights.begin_retry(una, edge, 512, false);
        let mut sacked = Runs::new(Rows(vec![Run::EMPTY; 4], tally.clone()));
        assert!(sacked.add(una, edge));
        let before = tally.get();
        let (found, rounds) = retry_hole_rounds(&flights, &sacked, una, edge, 512);
        assert_eq!(found, None);
        assert_eq!(rounds as u64, packets);
        // One `first_hole` a round, each reading the SACKed runs once.
        assert_eq!(tally.get() - before, rounds);
        assert!(rounds as u64 <= edge - flights.retry_at() + 1);
        println!(
            "next_path_retry_hole: {packets} packets, 1 group, 1 SACKed run: {rounds} rounds \
             (bound edge - cursor + 1 = {})",
            edge - flights.retry_at() + 1
        );
    }
}
