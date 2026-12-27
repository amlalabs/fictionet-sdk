//! Sequence positions and the small arithmetic the rules share.
//!
//! A position is RFC 9293's sequence number lifted to a `u64` (section
//! 3.4): the sending side starts at `CYCLE + ISS`, the receiving side at
//! `CYCLE + IRS`, so a position half a cycle below either start is still
//! positive. The wire value is the low 32 bits. A connection whose
//! position comes near `LIMIT` is spent and aborts itself.

/// One sequence cycle.
pub const CYCLE: u64 = 4_294_967_296;
/// Half a cycle (RFC 9293 section 3.4).
pub const HALF: u64 = 2_147_483_648;
/// No position of a live connection reaches this.
pub const LIMIT: u64 = 4_611_686_018_427_387_904;
/// A deadline that never comes.
pub const FAR: u64 = u64::MAX;

/// The smaller of two.
#[inline]
#[must_use]
pub const fn min64(a: u64, b: u64) -> u64 {
    if a < b { a } else { b }
}

/// The larger of two.
#[inline]
#[must_use]
pub const fn max64(a: u64, b: u64) -> u64 {
    if a < b { b } else { a }
}

/// Natural-number subtraction: zero when `b` exceeds `a`.
#[inline]
#[must_use]
pub const fn sub0(a: u64, b: u64) -> u64 {
    a.saturating_sub(b)
}

/// The wire value of a position (RFC 9293 section 3.4).
#[inline]
#[must_use]
pub const fn wire(position: u64) -> u32 {
    (position & 0xffff_ffff) as u32
}

/// RFC 9293 section 3.4 (`TcpSpec.liftSeq`): the position of `s` nearest
/// `base`, half a cycle away counting as below.
#[allow(
    clippy::inline_always,
    reason = "a few instructions, on every segment's checks"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
#[must_use]
pub const fn lift_seq(base: u64, s: u32) -> u64 {
    let d = s.wrapping_sub(base as u32) as u64;
    if d < HALF {
        base.wrapping_add(d)
    } else {
        sub0(base, CYCLE.wrapping_sub(d))
    }
}

/// `rfc/tcp`'s `lt32`: `s` comes before `t` in sequence space.
#[inline]
#[must_use]
pub const fn lt32(s: u32, t: u32) -> bool {
    let d = t.wrapping_sub(s);
    (0 < d) & (d < 0x8000_0000)
}

/// `rfc/tcp`'s `le32`: `s` is at or before `t` in sequence space.
#[inline]
#[must_use]
pub const fn le32(s: u32, t: u32) -> bool {
    t.wrapping_sub(s) < 0x8000_0000
}

/// RFC 9293 section 3.10.7.4 (`TcpSpec.inWindow`): `position` lies in the
/// window of `window` octets from `next`.
#[inline]
#[must_use]
pub const fn in_window(next: u64, window: u64, position: u64) -> bool {
    (next <= position) & (position < next.wrapping_add(window))
}

/// Whether the deadline `at` has come by `now`.
#[inline]
#[must_use]
pub const fn reached(at: u64, now: u64) -> bool {
    (at <= now) & (at < FAR)
}

/// A time limit of `ms` as the layer counts it: one more, since a clock of
/// whole milliseconds has the start of the limit up to one early. `FAR`
/// stays `FAR`.
#[inline]
#[must_use]
pub const fn full_limit(ms: u64) -> u64 {
    ms.saturating_add(1)
}

/// The time a call made at `now` runs at: `now`, or `FAR - 1` for a `now`
/// of `FAR`. `FAR` is the deadline that never comes, so no time the host
/// records (a connection's clock, a timer's start) may equal it.
#[inline]
#[must_use]
pub const fn clock_at(now: u64) -> u64 {
    if now < FAR { now } else { FAR - 1 }
}

/// Armed deadline `base + delay` capped below `FAR` (`u64::MAX - 1`) so an
/// armed timer never silently disarms by aliasing the `FAR` sentinel.
#[inline]
#[must_use]
pub const fn arm(base: u64, delay: u64) -> u64 {
    let at = base.saturating_add(delay);
    if at == FAR { FAR - 1 } else { at }
}
