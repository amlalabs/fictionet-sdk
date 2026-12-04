//! The no-hangs clause (`NoHangs` in base/core/verification/LayerNoHangs.lean)
//! checked on a run, in the terms a driver sees.
//!
//! A move is one step of the driver: it polls the stack under test at `now`
//! and asks `poll_at` when to come back. A move is silent when it sent
//! nothing and the stack asks to run again at once (its wake has come):
//! `Silent` in the clause. The clause's `silent` allows no more than
//! [`TICKS`] silent moves in a row at one time; the time is the stack's
//! clock, which counts milliseconds. A wake is useless when the stack's
//! wake had come, the driver polled for it and nothing was sent; the
//! clause's `wakes` allows only finitely many in a row, and the checker
//! flags more than [`WAKES`].

/// Silent moves in a row allowed at one millisecond.
pub const TICKS: u32 = 1_000_000;

/// Useless wakes in a row allowed.
pub const WAKES: u32 = 2000;

/// What the checker saw.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Counts {
    /// Moves made.
    pub moves: u64,
    /// Silent moves.
    pub silent: u64,
    /// The most silent moves in a row at one millisecond.
    pub max_silent: u32,
    /// Useless wakes.
    pub useless: u64,
    /// The most useless wakes in a row.
    pub max_useless: u32,
    /// When the first run of more than [`TICKS`] silent moves started (µs).
    pub silent_over_at: Option<i64>,
    /// When the first run of more than [`WAKES`] useless wakes started (µs).
    pub useless_over_at: Option<i64>,
}

impl Counts {
    /// Whether the run broke the clause.
    #[must_use]
    pub const fn hung(&self) -> bool {
        self.silent_over_at.is_some() || self.useless_over_at.is_some()
    }

    /// When the run first broke it (µs).
    #[must_use]
    pub fn hung_at(&self) -> Option<i64> {
        match (self.silent_over_at, self.useless_over_at) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        }
    }
}

/// The checker's state over a run.
#[derive(Debug, Default)]
pub struct Checker {
    /// What it saw.
    pub counts: Counts,
    /// The millisecond of the current run of silent moves.
    instant: i64,
    /// Silent moves in a row at `instant`, and when the run started.
    silent_run: u32,
    silent_from: i64,
    /// Useless wakes in a row, and when the run started.
    useless_run: u32,
    useless_from: i64,
    /// The wake the stack asked for after the last move.
    wake: Option<i64>,
}

impl Checker {
    /// Records one move at `now` (µs): whether it sent anything, and the
    /// wake the stack asked for after it.
    pub fn moved(&mut self, now: i64, sent: bool, wake: Option<i64>) {
        let c = &mut self.counts;
        c.moves += 1;
        let due = self.wake.is_some_and(|w| w <= now);
        self.wake = wake;
        let instant = now.div_euclid(1000);
        if instant != self.instant {
            self.instant = instant;
            self.silent_run = 0;
        }
        if !sent && wake.is_some_and(|w| w <= now) {
            c.silent += 1;
            if self.silent_run == 0 {
                self.silent_from = now;
            }
            self.silent_run += 1;
            c.max_silent = c.max_silent.max(self.silent_run);
            if self.silent_run > TICKS && c.silent_over_at.is_none() {
                c.silent_over_at = Some(self.silent_from);
            }
        } else {
            self.silent_run = 0;
        }
        if sent {
            self.useless_run = 0;
        } else if due {
            c.useless += 1;
            if self.useless_run == 0 {
                self.useless_from = now;
            }
            self.useless_run += 1;
            c.max_useless = c.max_useless.max(self.useless_run);
            if self.useless_run > WAKES && c.useless_over_at.is_none() {
                c.useless_over_at = Some(self.useless_from);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Checker, TICKS, WAKES};

    #[test]
    fn a_stack_that_asks_for_the_same_millisecond_again_breaks_silent() {
        let mut k = Checker::default();
        for t in 0..=i64::from(TICKS) {
            k.moved(5_000 + t, false, Some(5_000 + t));
        }
        assert_eq!(k.counts.silent_over_at, Some(5_000));
        assert!(k.counts.hung());
    }

    #[test]
    fn a_stack_that_rests_until_a_later_wake_is_quiet() {
        let mut k = Checker::default();
        for t in 0..10_000 {
            k.moved(t, false, Some(t + 1));
        }
        assert_eq!(k.counts.silent, 0);
        assert!(k.counts.useless_over_at.is_some_and(|t| t > 0));
        let mut k = Checker::default();
        for t in 0..=i64::from(WAKES) {
            k.moved(t * 1000, t % 2 == 0, Some(t * 1000 + 1000));
        }
        assert!(!k.counts.hung());
    }
}
