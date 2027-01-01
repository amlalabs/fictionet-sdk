//! The arithmetic of an interface's times (the clamped clock, poll deadlines
//! and delays), the choice of the transports' wake, and the flags in a
//! configuration's generation.

use fictionet_core::Time;

use crate::AUX_GEN_BIT;

/// Result of clamping an incoming moment against the facade's previous one and the stack's millisecond watermark.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClampedTime {
    /// The effective moment (monotonically non-decreasing).
    pub at: Time,
    /// Effective millisecond watermark (`max(raw.as_millis(), last_now_ms)`).
    pub ms: u64,
    /// Whether the millisecond watermark strictly advanced.
    pub ms_advanced: bool,
}

/// Clamps `raw` monotonically against both `prev` and `last_now_ms`,
/// preventing both millisecond and sub-millisecond regressions.
#[must_use]
#[allow(
    clippy::inline_always,
    reason = "single-point clock clamp stays inline in poll entry points"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn clamp(prev: Time, last_now_ms: u64, raw: Time) -> ClampedTime {
    let raw_ms = raw.as_millis();
    if raw_ms > last_now_ms {
        ClampedTime {
            at: raw,
            ms: raw_ms,
            ms_advanced: true,
        }
    } else if raw_ms == last_now_ms {
        ClampedTime {
            at: later(prev, raw),
            ms: last_now_ms,
            ms_advanced: false,
        }
    } else {
        ClampedTime {
            at: later(prev, Time::from_millis(last_now_ms)),
            ms: last_now_ms,
            ms_advanced: false,
        }
    }
}

/// The later of two moments, the second of two equal ones.
const fn later(a: Time, b: Time) -> Time {
    if b.as_micros() < a.as_micros() { a } else { b }
}

/// Non-mutating clamped moment for `poll_at` / `poll_delay`.
#[must_use]
#[inline]
pub const fn effective(last_now_ms: u64, raw: Time) -> Time {
    if raw.as_millis() < last_now_ms {
        Time::from_millis(last_now_ms)
    } else {
        raw
    }
}

/// The moment of an optional millisecond wake deadline, `base` at the
/// earliest.
#[must_use]
#[inline]
pub const fn poll_at(base: Time, next_ms: Option<u64>) -> Option<Time> {
    match next_ms {
        Some(at) => Some(later(base, Time::from_millis(at))),
        None => None,
    }
}

/// Selects the earliest active transport wake deadline, keeping TCP active
/// whenever either `tcp_count > 0` or owed TCP resets (`tcp_owed_len > 0`)
/// are pending.
#[must_use]
#[inline]
pub const fn select_transport_wake(
    tcp_count: usize,
    tcp_owed_len: usize,
    tcp_wake: u64,
    udp_count: usize,
    udp_wake: u64,
) -> u64 {
    let a = if (tcp_count > 0) | (tcp_owed_len > 0) {
        tcp_wake
    } else {
        u64::MAX
    };
    let b = if udp_count > 0 { udp_wake } else { u64::MAX };
    if a < b { a } else { b }
}

/// Sets or clears [`AUX_GEN_BIT`] on `config_gen` without altering the low 63
/// configuration-generation bits.
#[must_use]
#[inline]
pub const fn aux_gen_set(config_gen: u64, has_aux: bool) -> u64 {
    if has_aux {
        config_gen | AUX_GEN_BIT
    } else {
        config_gen & !AUX_GEN_BIT
    }
}

/// Whether [`AUX_GEN_BIT`] is set on `config_gen`.
#[must_use]
#[inline]
pub const fn has_aux_flag(config_gen: u64) -> bool {
    (config_gen & AUX_GEN_BIT) != 0
}

/// Whether the socket set's cached generation bits disagree with `stack_gen`.
#[must_use]
#[inline]
pub const fn needs_config_sync(sockets_gen: u64, stack_gen: u64) -> bool {
    (sockets_gen & !AUX_GEN_BIT) != stack_gen
}
