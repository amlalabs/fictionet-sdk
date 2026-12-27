//! The interface's clock in whole milliseconds.

/// Converts signed microseconds to whole non-negative milliseconds.
#[must_use]
#[allow(
    clippy::inline_always,
    reason = "single-point clock conversion stays inline in poll entry points"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn micros_to_ms(micros: i64) -> u64 {
    if micros < 0 {
        0
    } else {
        (micros as u64) / 1000
    }
}
