//! Time: an [`Instant`] in microseconds since an arbitrary start and a
//! [`Duration`] between two of them.
//!
//! The layers underneath count whole milliseconds, so the interface hands
//! them `total_millis()` of each instant it is polled at.

use core::ops;

/// A moment: so many microseconds after a start that you choose, such as the
/// start of your program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Instant {
    micros: i64,
}

impl Instant {
    /// The start.
    pub const ZERO: Self = Self::from_micros(0);

    /// The moment `micros` microseconds after the start.
    #[inline]
    #[must_use]
    pub const fn from_micros(micros: i64) -> Self {
        Self { micros }
    }

    /// The moment `millis` milliseconds after the start, or the nearest
    /// moment the type holds.
    #[inline]
    #[must_use]
    pub const fn from_millis(millis: i64) -> Self {
        Self {
            micros: mul_i64(millis, 1000),
        }
    }

    /// The moment `secs` seconds after the start, or the nearest moment the
    /// type holds.
    #[inline]
    #[must_use]
    pub const fn from_secs(secs: i64) -> Self {
        Self {
            micros: mul_i64(secs, 1_000_000),
        }
    }

    /// The milliseconds past the whole second.
    #[inline]
    #[must_use]
    pub const fn millis(&self) -> i64 {
        self.total_millis() % 1000
    }

    /// The microseconds past the whole second.
    #[inline]
    #[must_use]
    pub const fn micros(&self) -> i64 {
        self.micros % 1_000_000
    }

    /// The whole seconds since the start.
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

/// `a * b`, held at `i64::MIN` and `i64::MAX`.
const fn mul_i64(a: i64, b: i64) -> i64 {
    match a.checked_mul(b) {
        Some(product) => product,
        None if (a < 0) == (b < 0) => i64::MAX,
        None => i64::MIN,
    }
}

/// `a * b`, held at `u64::MAX`.
const fn mul_u64(a: u64, b: u64) -> u64 {
    if (b != 0) && (a > u64::MAX / b) {
        u64::MAX
    } else {
        a * b
    }
}

impl Default for Instant {
    fn default() -> Self {
        Self::ZERO
    }
}

impl Default for Duration {
    fn default() -> Self {
        Self::ZERO
    }
}

/// A duration's microseconds as an `i64` offset, `i64::MAX` past it.
const fn offset_of(d: Duration) -> i64 {
    if d.micros > i64::MAX as u64 {
        i64::MAX
    } else {
        d.micros as i64
    }
}

impl ops::Add<Duration> for Instant {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Duration) -> Self {
        Self::from_micros(self.micros.saturating_add(offset_of(rhs)))
    }
}

impl ops::AddAssign<Duration> for Instant {
    #[inline]
    fn add_assign(&mut self, rhs: Duration) {
        self.micros = self.micros.saturating_add(offset_of(rhs));
    }
}

impl ops::Sub<Duration> for Instant {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Duration) -> Self {
        Self::from_micros(self.micros.saturating_sub(offset_of(rhs)))
    }
}

impl ops::SubAssign<Duration> for Instant {
    #[inline]
    fn sub_assign(&mut self, rhs: Duration) {
        self.micros = self.micros.saturating_sub(offset_of(rhs));
    }
}

impl ops::Sub<Self> for Instant {
    type Output = Duration;
    /// The time between the two moments. It is never negative: `a - b` and `b - a`
    /// are the same, so compare them first if you need to know which is later.
    #[inline]
    fn sub(self, rhs: Self) -> Duration {
        let (late, early) = if self.micros >= rhs.micros {
            (self.micros, rhs.micros)
        } else {
            (rhs.micros, self.micros)
        };
        Duration::from_micros(late.wrapping_sub(early) as u64)
    }
}

/// A length of time, in microseconds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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

    /// `millis` milliseconds, or the longest span.
    #[inline]
    #[must_use]
    pub const fn from_millis(millis: u64) -> Self {
        Self {
            micros: mul_u64(millis, 1000),
        }
    }

    /// `secs` seconds, or the longest span.
    #[inline]
    #[must_use]
    pub const fn from_secs(secs: u64) -> Self {
        Self {
            micros: mul_u64(secs, 1_000_000),
        }
    }

    /// The milliseconds past the whole second.
    #[inline]
    #[must_use]
    pub const fn millis(&self) -> u64 {
        self.total_millis() % 1000
    }

    /// The microseconds past the whole second.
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

impl ops::Add for Duration {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::from_micros(self.micros.saturating_add(rhs.micros))
    }
}

impl ops::AddAssign for Duration {
    #[inline]
    fn add_assign(&mut self, rhs: Self) {
        self.micros = self.micros.saturating_add(rhs.micros);
    }
}

impl ops::Sub for Duration {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self::from_micros(self.micros.saturating_sub(rhs.micros))
    }
}

impl ops::SubAssign for Duration {
    #[inline]
    fn sub_assign(&mut self, rhs: Self) {
        self.micros = self.micros.saturating_sub(rhs.micros);
    }
}

impl ops::Mul<u32> for Duration {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: u32) -> Self {
        Self::from_micros(mul_u64(self.micros, u64::from(rhs)))
    }
}

impl ops::Div<u32> for Duration {
    type Output = Self;
    /// The span divided by `rhs`; dividing by zero gives the longest span.
    #[inline]
    fn div(self, rhs: u32) -> Self {
        if rhs == 0 {
            Self::MAX
        } else {
            Self::from_micros(self.micros / u64::from(rhs))
        }
    }
}

impl core::fmt::Display for Instant {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}.{:0>3}s", self.secs(), self.millis())
    }
}

impl core::fmt::Display for Duration {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}.{:03}s", self.secs(), self.millis())
    }
}
