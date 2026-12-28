//! The arithmetic of an interface's times (the clamped clock, poll deadlines
//! and delays), the choice of the transports' wake, and the flags in a
//! configuration's generation.

use crate::AUX_GEN_BIT;

/// Maximum millisecond timestamp representable in an `i64` microsecond instant.
pub const MAX_INSTANT_MS: u64 = 9_223_372_036_854_775;

/// Maximum microsecond timestamp corresponding to [`MAX_INSTANT_MS`].
pub const MAX_INSTANT_MICROS: i64 = 9_223_372_036_854_775_000;

/// Converts signed microseconds to whole non-negative milliseconds.
pub use fictionet_core::micros_to_ms;

/// Converts whole milliseconds to microseconds, saturating at [`MAX_INSTANT_MICROS`].
#[must_use]
#[inline]
pub const fn ms_to_micros(ms: u64) -> i64 {
    if ms > MAX_INSTANT_MS {
        MAX_INSTANT_MICROS
    } else {
        (ms as i64) * 1000
    }
}

/// Result of clamping an incoming microsecond timestamp against the facade's
/// previous microsecond instant and the stack's millisecond watermark.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClampedTime {
    /// Effective microsecond timestamp (monotonically non-decreasing).
    pub micros: i64,
    /// Effective millisecond watermark (`max(micros_to_ms(raw), last_now_ms)`).
    pub ms: u64,
    /// Whether the millisecond watermark strictly advanced.
    pub ms_advanced: bool,
}

/// Clamps `raw_micros` monotonically against both `prev_micros` and
/// `last_now_ms`, preventing both millisecond and sub-millisecond regressions.
#[must_use]
#[allow(
    clippy::inline_always,
    reason = "single-point clock clamp stays inline in poll entry points"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn clamp_micros(prev_micros: i64, last_now_ms: u64, raw_micros: i64) -> ClampedTime {
    let raw_ms = micros_to_ms(raw_micros);
    if raw_ms > last_now_ms {
        ClampedTime {
            micros: raw_micros,
            ms: raw_ms,
            ms_advanced: true,
        }
    } else if raw_ms == last_now_ms {
        let eff = if raw_micros < prev_micros {
            prev_micros
        } else {
            raw_micros
        };
        ClampedTime {
            micros: eff,
            ms: last_now_ms,
            ms_advanced: false,
        }
    } else {
        let floor = ms_to_micros(last_now_ms);
        let eff = if floor < prev_micros {
            prev_micros
        } else {
            floor
        };
        ClampedTime {
            micros: eff,
            ms: last_now_ms,
            ms_advanced: false,
        }
    }
}

/// Non-mutating clamped microsecond instant for `poll_at` / `poll_delay`.
#[must_use]
#[inline]
pub const fn effective_micros(last_now_ms: u64, raw_micros: i64) -> i64 {
    let raw_ms = micros_to_ms(raw_micros);
    if (raw_micros < 0) | (raw_ms < last_now_ms) {
        ms_to_micros(last_now_ms)
    } else {
        raw_micros
    }
}

/// Converts an optional millisecond wake deadline into a microsecond instant
/// clamped to be at least `base_micros`.
#[must_use]
#[inline]
pub const fn poll_at_micros(base_micros: i64, next_ms: Option<u64>) -> Option<i64> {
    match next_ms {
        Some(at) => {
            let w = ms_to_micros(at);
            if w < base_micros {
                Some(base_micros)
            } else {
                Some(w)
            }
        }
        None => None,
    }
}

/// Computes `max(0, wake_micros - base_micros)` in microseconds without `i64`
/// overflow across the full `i64::MIN..=i64::MAX` range.
#[must_use]
#[inline]
pub const fn poll_delay_micros(base_micros: i64, wake_micros: i64) -> u64 {
    if wake_micros <= base_micros {
        0
    } else if (base_micros >= 0) | (wake_micros < 0) {
        (wake_micros - base_micros) as u64
    } else {
        let neg_part = (-1 - base_micros) as u64;
        (wake_micros as u64) + neg_part + 1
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
