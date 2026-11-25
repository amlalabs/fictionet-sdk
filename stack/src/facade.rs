//! Aeneas-translatable facade state machines for `fictionet-net`:
//!
//! - Single-point monotonic microsecond/millisecond clock clamping and poll
//!   deadline/delay arithmetic.
//! - Stable TCP/UDP slot-bound tracking (`SlotBounds`) supporting both
//!   growable forward (`Owned`) and fixed reverse (`Borrowed`) socket slices
//!   with immutable relative UDP row indices (obligations O1 and O2).
//! - Transport wake selection and configuration-generation flag helpers.

use crate::AUX_GEN_BIT;

/// Maximum millisecond timestamp representable in an `i64` microsecond instant.
pub const MAX_INSTANT_MS: u64 = 9_223_372_036_854_775;

/// Maximum microsecond timestamp corresponding to [`MAX_INSTANT_MS`].
pub const MAX_INSTANT_MICROS: i64 = 9_223_372_036_854_775_000;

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

/// Indexing direction of the UDP sub-slice inside a socket set's storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UdpLayout {
    /// Growable `Owned` storage: UDP rows grow upward from `udp_start`.
    Forward,
    /// Fixed-length `Borrowed` storage: UDP rows grow downward from `udp_end`.
    Reverse,
}

/// Summary of a storage scan after removing a socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScanBounds {
    /// One past the highest occupied TCP slot (`0` if none).
    pub tcp_end: usize,
    /// Lowest occupied UDP slot (`capacity` if none).
    pub min_udp: usize,
    /// One past the highest occupied UDP slot (`0` if none).
    pub max_udp_end: usize,
    /// Current storage slice length.
    pub capacity: usize,
    /// Whether a UDP send error is still pending delivery.
    pub has_send_error: bool,
}

/// Clamped TCP and UDP round-robin turns after a removal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClampedTurns {
    /// Next TCP round-robin turn.
    pub tcp_turn: usize,
    /// Next UDP round-robin turn.
    pub udp_turn: usize,
}

/// Tracked TCP and UDP occupancy counts and slice bounds for a `SocketSet`.
///
/// Preserves immutable relative UDP row indices across arbitrary TCP and UDP
/// insertions and removals (including while a UDP `send_error` is pending):
/// - In [`UdpLayout::Reverse`] (`Borrowed` slice of fixed length `L`), UDP
///   sockets are allocated top-down from `L - 1`, and relative index
///   `rel = udp_end - 1 - abs` never changes.
/// - In [`UdpLayout::Forward`] (`Owned` growable `Vec`), UDP sockets are
///   allocated at indices `>= udp_start`, and relative index
///   `rel = abs - udp_start` never changes while any UDP socket or pending
///   `send_error` exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotBounds {
    /// Number of occupied TCP sockets.
    pub tcp_count: usize,
    /// Number of occupied UDP sockets.
    pub udp_count: usize,
    /// One past the highest occupied TCP slot.
    pub tcp_end: usize,
    /// Inclusive start of the active UDP sub-slice.
    pub udp_start: usize,
    /// Exclusive end of the active UDP sub-slice.
    pub udp_end: usize,
    /// Indexing direction of the active UDP sub-slice.
    pub udp_layout: UdpLayout,
}

impl SlotBounds {
    /// Creates empty slot bounds for a storage slice of length `capacity`.
    #[must_use]
    #[inline]
    pub const fn new(capacity: usize, udp_layout: UdpLayout) -> Self {
        let (udp_start, udp_end) = match udp_layout {
            UdpLayout::Forward => (0, 0),
            UdpLayout::Reverse => (capacity, capacity),
        };
        Self {
            tcp_count: 0,
            udp_count: 0,
            tcp_end: 0,
            udp_start,
            udp_end,
            udp_layout,
        }
    }

    /// Length of the active UDP sub-slice (`udp_end - udp_start`).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path UDP span check in egress_loop"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn udp_span(&self) -> usize {
        self.udp_end.saturating_sub(self.udp_start)
    }

    /// Whether the UDP sub-slice uses reverse indexing (`Borrowed` storage).
    #[must_use]
    #[allow(
        clippy::inline_always,
        reason = "hot-path layout check in UDP dispatch"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn is_udp_reverse(&self) -> bool {
        let layout = self.udp_layout;
        matches!(layout, UdpLayout::Reverse)
    }

    /// Maps a relative UDP row index (`0..udp_span()`) to its absolute slot
    /// index inside the storage slice.
    #[must_use]
    #[inline]
    pub const fn udp_rel_to_abs(&self, rel: usize) -> Option<usize> {
        let span = self.udp_span();
        if rel >= span {
            return None;
        }
        let layout = self.udp_layout;
        match layout {
            UdpLayout::Forward => Some(self.udp_start + rel),
            UdpLayout::Reverse => Some(self.udp_end - 1 - rel),
        }
    }

    /// Maps an absolute slot index inside `udp_start..udp_end` to its relative
    /// UDP row index (`0..udp_span()`).
    #[must_use]
    #[inline]
    pub const fn udp_abs_to_rel(&self, abs: usize) -> Option<usize> {
        if (abs < self.udp_start) | (abs >= self.udp_end) {
            return None;
        }
        let layout = self.udp_layout;
        match layout {
            UdpLayout::Forward => Some(abs - self.udp_start),
            UdpLayout::Reverse => Some(self.udp_end - 1 - abs),
        }
    }

    /// Starting slot index to scan when inserting a UDP socket in
    /// [`UdpLayout::Forward`] (`Owned`) mode.
    #[must_use]
    #[inline]
    pub const fn udp_search_start(&self, has_send_error: bool) -> usize {
        if (self.udp_count == 0) & !has_send_error {
            self.tcp_end
        } else {
            self.udp_start
        }
    }

    /// Records insertion of a TCP socket at slot `index`.
    #[inline]
    pub const fn note_add_tcp(&mut self, index: usize) {
        self.tcp_count += 1;
        if index + 1 > self.tcp_end {
            self.tcp_end = index + 1;
        }
    }

    /// Records insertion of a UDP socket at slot `index`.
    ///
    /// Returns `true` when the UDP sub-slice was previously empty with no
    /// pending `send_error` (so the caller should reset `udp.turn = 0`).
    #[inline]
    pub const fn note_add_udp(&mut self, index: usize, has_send_error: bool) -> bool {
        let fresh = (self.udp_count == 0) & !has_send_error;
        let layout = self.udp_layout;
        match layout {
            UdpLayout::Reverse => {
                if index < self.udp_start {
                    self.udp_start = index;
                }
                self.udp_count += 1;
                fresh
            }
            UdpLayout::Forward => {
                if fresh {
                    self.udp_start = index;
                    self.udp_end = index + 1;
                    self.udp_count = 1;
                    true
                } else {
                    if index < self.udp_start {
                        self.udp_start = index;
                    }
                    if index + 1 > self.udp_end {
                        self.udp_end = index + 1;
                    }
                    self.udp_count += 1;
                    false
                }
            }
        }
    }

    /// Updates TCP/UDP bounds after a removal without shifting remaining UDP
    /// sockets' relative indices or clobbering `udp_turn` on unrelated removals.
    #[must_use]
    #[inline]
    pub const fn apply_recomputed(
        &mut self,
        scan: ScanBounds,
        tcp_turn: usize,
        udp_turn: usize,
    ) -> ClampedTurns {
        self.tcp_end = scan.tcp_end;
        let new_tcp_turn = if tcp_turn >= scan.tcp_end {
            0
        } else {
            tcp_turn
        };
        let layout = self.udp_layout;
        match layout {
            UdpLayout::Reverse => {
                self.udp_end = scan.capacity;
                if !scan.has_send_error {
                    self.udp_start = if self.udp_count == 0 {
                        scan.capacity
                    } else {
                        scan.min_udp
                    };
                }
            }
            UdpLayout::Forward => {
                if !scan.has_send_error {
                    if self.udp_count == 0 {
                        self.udp_start = 0;
                        self.udp_end = 0;
                    } else {
                        self.udp_end = if scan.max_udp_end >= self.udp_start {
                            scan.max_udp_end
                        } else {
                            self.udp_start
                        };
                    }
                } else if scan.max_udp_end > self.udp_end {
                    self.udp_end = scan.max_udp_end;
                }
            }
        }
        let udp_len = self.udp_span();
        let new_udp_turn = if (udp_len == 0) | (udp_turn >= udp_len) {
            0
        } else {
            udp_turn
        };
        ClampedTurns {
            tcp_turn: new_tcp_turn,
            udp_turn: new_udp_turn,
        }
    }
}
