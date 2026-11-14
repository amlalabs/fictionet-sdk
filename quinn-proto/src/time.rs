//! Time as quinn-proto reads it.
//!
//! An [`Instant`] is a point on the caller's clock: a duration since a zero
//! the caller chooses. There is no `now()`. The caller says what time it is
//! on every call that needs one, so the code reads no clock of its own and
//! the same calls give the same results.

use core::fmt;
use core::ops::{Add, AddAssign, Sub, SubAssign};

use crate::Duration;

/// A point on the caller's monotonic clock: the time since its zero.
#[derive(
    fictionet_buf::Audit,
    fictionet_buf::Fork,
    Clone,
    Copy,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    Default,
)]
pub struct Instant(Duration);

impl Instant {
    /// The point `since_zero` after the clock's zero.
    pub const fn from_duration(since_zero: Duration) -> Self {
        Self(since_zero)
    }

    /// The time since the clock's zero.
    pub const fn since_zero(self) -> Duration {
        self.0
    }

    /// `self + duration`, or `None` if that is past the end of the clock.
    pub fn checked_add(self, duration: Duration) -> Option<Self> {
        self.0.checked_add(duration).map(Self)
    }

    /// `self - duration`, or `None` if that is before the clock's zero.
    pub fn checked_sub(self, duration: Duration) -> Option<Self> {
        self.0.checked_sub(duration).map(Self)
    }

    /// The time from `earlier` to `self`, or `None` if `earlier` is later.
    pub fn checked_duration_since(self, earlier: Self) -> Option<Duration> {
        self.0.checked_sub(earlier.0)
    }

    /// The time from `earlier` to `self`, or zero if `earlier` is later.
    pub fn saturating_duration_since(self, earlier: Self) -> Duration {
        self.0.saturating_sub(earlier.0)
    }

    /// The time from `earlier` to `self`, or zero if `earlier` is later, as
    /// `std::time::Instant::duration_since` does.
    pub fn duration_since(self, earlier: Self) -> Duration {
        self.saturating_duration_since(earlier)
    }
}

impl fmt::Debug for Instant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Instant({:?})", self.0)
    }
}

impl Add<Duration> for Instant {
    type Output = Self;

    /// Panics past the end of the clock, as `std::time::Instant` does.
    fn add(self, duration: Duration) -> Self {
        self.checked_add(duration)
            .expect("overflow when adding duration to instant")
    }
}

impl AddAssign<Duration> for Instant {
    fn add_assign(&mut self, duration: Duration) {
        *self = *self + duration;
    }
}

impl Sub<Duration> for Instant {
    type Output = Self;

    /// Panics before the clock's zero, as `std::time::Instant` does.
    fn sub(self, duration: Duration) -> Self {
        self.checked_sub(duration)
            .expect("overflow when subtracting duration from instant")
    }
}

impl SubAssign<Duration> for Instant {
    fn sub_assign(&mut self, duration: Duration) {
        *self = *self - duration;
    }
}

impl Sub for Instant {
    type Output = Duration;

    /// The time from `earlier` to `self`, or zero if `earlier` is later.
    fn sub(self, earlier: Self) -> Duration {
        self.duration_since(earlier)
    }
}

/// Where tests start the clock.
#[cfg(test)]
pub(crate) const TEST_START: Instant = Instant::from_duration(Duration::from_secs(1));
