//! The types for time: [`Instant`], [`Duration`] and the [`ms`] shorthand.
//!
//! Read this page when you work with time in a world. To read the clock,
//! call [`Cx::now`](crate::Cx::now). To wait, call
//! [`Cx::sleep`](crate::Cx::sleep) or [`Cx::sleep_until`](crate::Cx::sleep_until).
//! Fictionet has no global time functions: the clock belongs to the run,
//! and world code reaches it only through its [`Cx`](crate::Cx).
//!
//! Under [`run`](crate::run) the clock measures real elapsed time. Under
//! [`lab`](crate::lab) it starts at zero and jumps to the earliest deadline
//! when every task is waiting. World code is the same either way.
//!
//! ```
//! # use fictionet::{Cx, Result, time::ms};
//! # async fn tick(fcx: Cx) -> Result {
//! let started = fcx.now();
//! fcx.sleep(ms(50)).await?;
//! assert!(fcx.now() >= started + ms(50));
//! # Ok(())
//! # }
//! ```
//!
//! # No dates
//!
//! The clock only counts time since the run started. It has no calendar.
//! What date it is in a world is the world's data, usually from its
//! arguments, such as `--date 2019-03-14`. The world adds the time since
//! start to get the current date for certificates, `Date` headers, or an NTP
//! server it runs. A world's date moves with the run's clock but can start
//! anywhere.

use std::cmp::Ordering;

pub use std::time::Duration;

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
use vstd::prelude::*;

/// A point in time on the run's clock, counted from the start of the run.
///
/// This is not [`std::time::Instant`], because that type always reads the
/// system clock. An `Instant` here is a plain value measured from
/// [`Instant::ZERO`], so a clock other than the system's can produce it.
///
/// Instants compare and hash as their time since the start. The
/// comparisons are written out, rather than derived, so that the world's
/// proofs check them against their specification.
#[derive(fictionet_buf::Audit, fictionet_buf::Fork, Clone, Copy, Debug)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub struct Instant {
    since_start: Duration,
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl PartialEq for Instant {
    fn eq(&self, other: &Instant) -> bool {
        self.since_start == other.since_start
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Eq for Instant {}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
#[allow(
    clippy::non_canonical_partial_ord_impl,
    reason = "Verus checks `cmp` against its specification only if it reads the specification first, and a call of `cmp` here led it to read `cmp` first"
)]
impl PartialOrd for Instant {
    fn partial_cmp(&self, other: &Instant) -> Option<Ordering> {
        Some(self.since_start.cmp(&other.since_start))
    }
}

#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Ord for Instant {
    fn cmp(&self, other: &Instant) -> Ordering {
        self.since_start.cmp(&other.since_start)
    }
}

impl std::hash::Hash for Instant {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.since_start.hash(state);
    }
}

impl Instant {
    /// The moment the run started.
    pub const ZERO: Instant = Instant {
        since_start: Duration::ZERO,
    };

    /// Time since the run started.
    pub fn since_start(self) -> Duration {
        self.since_start
    }

    /// Makes an instant from elapsed time since the run started.
    ///
    /// `Duration::MAX` is accepted as a deadline that never arrives.
    #[inline]
    pub fn from_since_start(since_start: Duration) -> Instant {
        Instant { since_start }
    }
}

impl std::ops::Add<Duration> for Instant {
    type Output = Instant;

    fn add(self, d: Duration) -> Instant {
        Instant {
            since_start: self.since_start + d,
        }
    }
}

/// Shorthand for a number of milliseconds: `ms(50)` is
/// `Duration::from_millis(50)`.
pub fn ms(n: u64) -> Duration {
    Duration::from_millis(n)
}

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
#[path = "../verification/verus/time.rs"]
mod verus_proofs;
