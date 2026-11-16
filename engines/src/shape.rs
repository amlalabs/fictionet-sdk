//! The shape every engine has, written once.
//!
//! An engine says what one item does to it (`Takes`), what one row of its
//! table does with one signal (`Row`), and what one row gives (`Gives`).
//! The loops over inputs and over rows are here. Each is proved once, for
//! every engine.

use fictionet_core::{Source, Time};

/// What time does to a machine, whatever it is given.
pub(crate) trait Timed {
    /// Brings the machine to `now`. True if a neighbor has something new to
    /// pull because of it.
    fn tick(&mut self, now: Time) -> bool;
    /// When the machine next wants a step.
    fn wake(&self) -> Option<Time>;
}

/// What a machine does with one item from one neighbor. This is what the
/// machine means; `drive` is every engine's `step`.
pub(crate) trait Takes<T>: Timed {
    /// Whether the machine can take one more item now.
    fn room(&self) -> bool;
    /// One item, one change of state.
    fn take(&mut self, now: Time, item: T);
}

/// Brings the machine to `now`, then gives it items one at a time while it
/// has room and the input has more.
pub(crate) fn drive<T, M: Takes<T>, I: Source<T>>(
    machine: &mut M,
    now: Time,
    inputs: &mut I,
) -> Option<Time> {
    let mut did = machine.tick(now);
    let mut going = machine.room();
    while going {
        match inputs.next() {
            Some(item) => {
                machine.take(now, item);
                did = true;
                going = machine.room();
            }
            None => going = false,
        }
    }
    if did { Some(now) } else { machine.wake() }
}

/// One row of an engine's table: a small machine that takes a signal by
/// value and gives the row after it, and whether the signal changed it.
pub(crate) trait Row<S>: Sized {
    fn on(self, signal: S) -> (Self, bool);
}

/// Gives the signal to every row. Counts the rows it changed.
pub(crate) fn each<S: Copy, R: Row<S> + Copy>(rows: &mut [R], signal: S) -> usize {
    let mut changed = 0usize;
    let mut i = 0usize;
    while i < rows.len() {
        if turn(rows, i, signal) {
            changed = changed.saturating_add(1);
        }
        i = i.saturating_add(1);
    }
    changed
}

/// Gives the signal to the rows in order until one is changed by it.
pub(crate) fn offer<S: Copy, R: Row<S> + Copy>(rows: &mut [R], signal: S) -> bool {
    let mut taken = false;
    let mut i = 0usize;
    while i < rows.len() && !taken {
        taken = turn(rows, i, signal);
        i = i.saturating_add(1);
    }
    taken
}

fn turn<S, R: Row<S> + Copy>(rows: &mut [R], i: usize, signal: S) -> bool {
    match rows.get_mut(i) {
        Some(place) => {
            let (next, did) = (*place).on(signal);
            *place = next;
            did
        }
        None => false,
    }
}

/// A row that may be waiting for a time.
pub(crate) trait Due {
    fn due(&self) -> Option<Time>;
}

/// The earliest time any row waits for.
pub(crate) fn earliest<R: Due>(rows: &[R]) -> Option<Time> {
    let mut first: Option<Time> = None;
    let mut i = 0usize;
    while i < rows.len() {
        first = sooner(first, due_at(rows, i));
        i = i.saturating_add(1);
    }
    first
}

fn due_at<R: Due>(rows: &[R], i: usize) -> Option<Time> {
    match rows.get(i) {
        Some(row) => row.due(),
        None => None,
    }
}

fn sooner(a: Option<Time>, b: Option<Time>) -> Option<Time> {
    match (a, b) {
        (Some(x), Some(y)) => {
            if x.0 <= y.0 {
                Some(x)
            } else {
                Some(y)
            }
        }
        (Some(x), None) => Some(x),
        (None, y) => y,
    }
}

/// A machine whose rows each may hold an output for one neighbor.
pub(crate) trait Gives<O> {
    /// How many rows there are.
    fn rows(&self) -> usize;
    /// The next output of one row, if it has one.
    fn give(&mut self, row: usize) -> Option<O>;
}

/// Asks the rows in turn, starting at `from` and going round once, until
/// one gives. Returns that row and what it gave.
pub(crate) fn sweep<O, M: Gives<O>>(machine: &mut M, from: usize) -> Option<(usize, O)> {
    let rows = machine.rows();
    let mut found = None;
    let mut asked = 0usize;
    let mut row = if from < rows { from } else { 0 };
    while asked < rows && found.is_none() {
        if let Some(output) = machine.give(row) {
            found = Some((row, output));
        }
        asked = asked.saturating_add(1);
        row = row.saturating_add(1);
        if row >= rows {
            row = 0;
        }
    }
    found
}
