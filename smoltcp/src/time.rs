//! Simulation instants and durations in microseconds.

/// Microseconds since the simulation's clock origin.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Instant {
    micros: i64,
}

impl Instant {
    pub(crate) const ZERO: Self = Self { micros: 0 };

    /// The instant this many microseconds after the origin, or before it
    /// if negative.
    pub fn from_micros(micros: impl Into<i64>) -> Self {
        Self {
            micros: micros.into(),
        }
    }

    /// The instant this many milliseconds from the origin, or `None` if
    /// that many microseconds overflow an `i64`.
    pub fn checked_from_millis(millis: impl Into<i64>) -> Option<Self> {
        Some(Self::from_micros(millis.into().checked_mul(1000)?))
    }

    /// The instant this many seconds from the origin, or `None` if that
    /// many microseconds overflow an `i64`.
    pub fn checked_from_secs(secs: impl Into<i64>) -> Option<Self> {
        Some(Self::from_micros(secs.into().checked_mul(1_000_000)?))
    }

    /// Microseconds since the origin, negative before it.
    #[must_use]
    pub const fn total_micros(self) -> i64 {
        self.micros
    }

    /// The instant `duration` later, or `None` if it overflows.
    #[must_use]
    pub fn checked_add(self, duration: Duration) -> Option<Self> {
        let micros = i128::from(self.micros).checked_add(i128::from(duration.micros))?;
        Some(Self::from_micros(i64::try_from(micros).ok()?))
    }

    /// The instant `duration` earlier, or `None` if it overflows.
    #[must_use]
    pub fn checked_sub(self, duration: Duration) -> Option<Self> {
        let micros = i128::from(self.micros).checked_sub(i128::from(duration.micros))?;
        Some(Self::from_micros(i64::try_from(micros).ok()?))
    }

    /// The time from `earlier` to this instant, or `None` if `earlier` is
    /// later.
    #[must_use]
    pub fn checked_duration_since(self, earlier: Self) -> Option<Duration> {
        if self < earlier {
            return None;
        }
        Some(Duration::from_micros(self.micros.abs_diff(earlier.micros)))
    }
}

/// A nonnegative number of microseconds.
#[derive(Debug, Default, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Duration {
    micros: u64,
}

impl Duration {
    /// A duration of this many microseconds.
    #[must_use]
    pub const fn from_micros(micros: u64) -> Self {
        Self { micros }
    }

    /// A duration of this many milliseconds, or `None` if that many
    /// microseconds overflow a `u64`.
    #[must_use]
    pub fn checked_from_millis(millis: u64) -> Option<Self> {
        Some(Self::from_micros(millis.checked_mul(1000)?))
    }

    /// A duration of this many seconds, or `None` if that many
    /// microseconds overflow a `u64`.
    #[must_use]
    pub fn checked_from_secs(secs: u64) -> Option<Self> {
        Some(Self::from_micros(secs.checked_mul(1_000_000)?))
    }

    /// The whole milliseconds in this duration, rounded down.
    #[must_use]
    pub const fn total_millis(self) -> u64 {
        self.micros / 1000
    }

    /// The microseconds in this duration.
    #[must_use]
    pub const fn total_micros(self) -> u64 {
        self.micros
    }

    /// The sum of two durations, or `None` if it overflows.
    #[must_use]
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        Some(Self::from_micros(self.micros.checked_add(rhs.micros)?))
    }

    /// This duration less `rhs`, or `None` if `rhs` is longer.
    #[must_use]
    pub fn checked_sub(self, rhs: Self) -> Option<Self> {
        Some(Self::from_micros(self.micros.checked_sub(rhs.micros)?))
    }

    /// This duration `rhs` times over, or `None` if it overflows.
    #[must_use]
    pub fn checked_mul(self, rhs: u32) -> Option<Self> {
        Some(Self::from_micros(self.micros.checked_mul(u64::from(rhs))?))
    }

    /// This duration divided by `rhs`, rounded down, or `None` if `rhs` is
    /// zero.
    #[must_use]
    pub fn checked_div(self, rhs: u32) -> Option<Self> {
        Some(Self::from_micros(self.micros.checked_div(u64::from(rhs))?))
    }
}

impl TryFrom<core::time::Duration> for Duration {
    type Error = core::num::TryFromIntError;

    fn try_from(other: core::time::Duration) -> Result<Self, Self::Error> {
        Ok(Self::from_micros(u64::try_from(other.as_micros())?))
    }
}

impl From<Duration> for core::time::Duration {
    fn from(duration: Duration) -> Self {
        Self::from_micros(duration.micros)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn duration_arithmetic_is_reversible_when_representable() {
        for micros in [0, 1, 1000, u64::MAX / 2, u64::MAX] {
            let duration = Duration::from_micros(micros);
            for rhs in [0, 1, u64::MAX] {
                let rhs = Duration::from_micros(rhs);
                if let Some(sum) = duration.checked_add(rhs) {
                    assert_eq!(sum.checked_sub(rhs), Some(duration));
                }
                if let Some(difference) = duration.checked_sub(rhs) {
                    assert_eq!(difference.checked_add(rhs), Some(duration));
                }
            }
            for scale in [0, 1, 2, u32::MAX] {
                if let Some(product) = duration.checked_mul(scale)
                    && scale != 0
                {
                    assert_eq!(product.checked_div(scale), Some(duration));
                }
                assert_eq!(duration.checked_div(scale).is_some(), scale != 0);
            }
        }
    }

    #[test]
    fn signed_clock_arithmetic_preserves_order_and_distance() {
        for micros in [i64::MIN, -1, 0, 1, i64::MAX] {
            let instant = Instant::from_micros(micros);
            for delta in [0, 1, i64::MAX as u64, u64::MAX] {
                let duration = Duration::from_micros(delta);
                if let Some(later) = instant.checked_add(duration) {
                    assert!(later >= instant);
                    assert_eq!(later.checked_sub(duration), Some(instant));
                    assert_eq!(later.checked_duration_since(instant), Some(duration));
                }
                if let Some(earlier) = instant.checked_sub(duration) {
                    assert!(earlier <= instant);
                    assert_eq!(earlier.checked_add(duration), Some(instant));
                }
            }
        }
    }

    #[test]
    fn conversions_refuse_unrepresentable_times() {
        for micros in [0, 1, u64::MAX] {
            let duration = Duration::from_micros(micros);
            assert_eq!(
                Duration::try_from(core::time::Duration::from(duration)),
                Ok(duration)
            );
        }
        assert!(Duration::checked_from_secs(u64::MAX).is_none());
        assert!(Duration::checked_from_millis(u64::MAX).is_none());
        assert!(Instant::checked_from_secs(i64::MAX).is_none());
        assert!(Instant::checked_from_millis(i64::MIN).is_none());
        assert!(Duration::try_from(core::time::Duration::MAX).is_err());
    }
}
