//! Time, as smoltcp's `time` module has it: an [`Instant`] in microseconds
//! since an arbitrary start and a [`Duration`] between two of them.
//!
//! The engines underneath count whole milliseconds, so the interface hands
//! them `total_millis()` of each instant it is polled at.

use core::fmt;
use core::ops;

/// A moment, in microseconds since an arbitrary start.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Instant {
    micros: i64,
}

impl Instant {
    /// The zero moment.
    pub const ZERO: Self = Self::from_micros_const(0);

    /// The instant `micros` microseconds after the start.
    #[inline]
    pub fn from_micros<T: Into<i64>>(micros: T) -> Self {
        Self {
            micros: micros.into(),
        }
    }

    /// As `from_micros`, usable in constants.
    #[inline]
    #[must_use]
    pub const fn from_micros_const(micros: i64) -> Self {
        Self { micros }
    }

    /// The instant `millis` milliseconds after the start.
    #[inline]
    pub fn from_millis<T: Into<i64>>(millis: T) -> Self {
        Self {
            micros: millis.into() * 1000,
        }
    }

    /// As `from_millis`, usable in constants.
    #[inline]
    #[must_use]
    pub const fn from_millis_const(millis: i64) -> Self {
        Self {
            micros: millis * 1000,
        }
    }

    /// The instant `secs` seconds after the start.
    #[inline]
    pub fn from_secs<T: Into<i64>>(secs: T) -> Self {
        Self {
            micros: secs.into() * 1_000_000,
        }
    }

    /// The system clock now, counted from the Unix epoch, as smoltcp's
    /// `Instant::now` counts it.
    #[cfg(feature = "std")]
    #[must_use]
    pub fn now() -> Self {
        Self::from(std::time::SystemTime::now())
    }

    /// The fractional milliseconds part.
    #[inline]
    #[must_use]
    pub const fn millis(&self) -> i64 {
        self.total_millis() % 1000
    }

    /// The fractional microseconds part.
    #[inline]
    #[must_use]
    pub const fn micros(&self) -> i64 {
        self.micros % 1_000_000
    }

    /// The whole seconds.
    #[inline]
    #[must_use]
    pub const fn secs(&self) -> i64 {
        self.micros / 1_000_000
    }

    /// The whole milliseconds since the start.
    #[inline]
    #[must_use]
    pub const fn total_millis(&self) -> i64 {
        self.micros / 1000
    }

    /// The microseconds since the start.
    #[inline]
    #[must_use]
    pub const fn total_micros(&self) -> i64 {
        self.micros
    }
}

#[cfg(feature = "std")]
impl From<std::time::SystemTime> for Instant {
    fn from(other: std::time::SystemTime) -> Self {
        let since = other
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default();
        Self::from_micros(i64::try_from(since.as_micros()).unwrap_or(i64::MAX))
    }
}

impl fmt::Display for Instant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{:0>3}s", self.secs(), self.millis())
    }
}

impl ops::Add<Duration> for Instant {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Duration) -> Self {
        Self::from_micros(self.micros + rhs.total_micros() as i64)
    }
}

impl ops::AddAssign<Duration> for Instant {
    #[inline]
    fn add_assign(&mut self, rhs: Duration) {
        self.micros += rhs.total_micros() as i64;
    }
}

impl ops::Sub<Duration> for Instant {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Duration) -> Self {
        Self::from_micros(self.micros - rhs.total_micros() as i64)
    }
}

impl ops::SubAssign<Duration> for Instant {
    #[inline]
    fn sub_assign(&mut self, rhs: Duration) {
        self.micros -= rhs.total_micros() as i64;
    }
}

impl ops::Sub<Self> for Instant {
    type Output = Duration;
    #[inline]
    fn sub(self, rhs: Self) -> Duration {
        Duration::from_micros((self.micros - rhs.micros).unsigned_abs())
    }
}

/// A span of time, in microseconds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Duration {
    micros: u64,
}

impl Duration {
    /// No time.
    pub const ZERO: Self = Self::from_micros(0);
    /// The longest span.
    pub const MAX: Self = Self::from_micros(u64::MAX);

    /// `micros` microseconds.
    #[inline]
    #[must_use]
    pub const fn from_micros(micros: u64) -> Self {
        Self { micros }
    }

    /// `millis` milliseconds.
    #[inline]
    #[must_use]
    pub const fn from_millis(millis: u64) -> Self {
        Self {
            micros: millis * 1000,
        }
    }

    /// `secs` seconds.
    #[inline]
    #[must_use]
    pub const fn from_secs(secs: u64) -> Self {
        Self {
            micros: secs * 1_000_000,
        }
    }

    /// The fractional milliseconds part.
    #[inline]
    #[must_use]
    pub const fn millis(&self) -> u64 {
        self.total_millis() % 1000
    }

    /// The fractional microseconds part.
    #[inline]
    #[must_use]
    pub const fn micros(&self) -> u64 {
        self.micros % 1_000_000
    }

    /// The whole seconds.
    #[inline]
    #[must_use]
    pub const fn secs(&self) -> u64 {
        self.micros / 1_000_000
    }

    /// The whole milliseconds.
    #[inline]
    #[must_use]
    pub const fn total_millis(&self) -> u64 {
        self.micros / 1000
    }

    /// The microseconds.
    #[inline]
    #[must_use]
    pub const fn total_micros(&self) -> u64 {
        self.micros
    }
}

impl fmt::Display for Duration {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{:03}s", self.secs(), self.millis())
    }
}

impl ops::Add for Duration {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self::from_micros(self.micros + rhs.micros)
    }
}

impl ops::AddAssign for Duration {
    fn add_assign(&mut self, rhs: Self) {
        self.micros += rhs.micros;
    }
}

impl ops::Sub for Duration {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self::from_micros(self.micros - rhs.micros)
    }
}

impl ops::SubAssign for Duration {
    fn sub_assign(&mut self, rhs: Self) {
        self.micros -= rhs.micros;
    }
}

impl ops::Mul<u32> for Duration {
    type Output = Self;
    fn mul(self, rhs: u32) -> Self {
        Self::from_micros(self.micros * u64::from(rhs))
    }
}

impl ops::Div<u32> for Duration {
    type Output = Self;
    fn div(self, rhs: u32) -> Self {
        Self::from_micros(self.micros / u64::from(rhs))
    }
}

impl From<core::time::Duration> for Duration {
    fn from(other: core::time::Duration) -> Self {
        Self::from_micros(u64::try_from(other.as_micros()).unwrap_or(u64::MAX))
    }
}

impl From<Duration> for core::time::Duration {
    fn from(val: Duration) -> Self {
        Self::from_micros(val.total_micros())
    }
}
