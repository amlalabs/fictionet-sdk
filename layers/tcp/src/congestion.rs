//! RFC 5681's congestion control: slow start, congestion avoidance, fast
//! retransmit and fast recovery, and the restart after idle, in octets.

pub use crate::conn::Resend;
use crate::seq::{max64, min64, sub0};

/// RFC 7323 section 2.3: the largest window a peer can advertise.
pub const LARGEST_WINDOW: u64 = 65535 << 14;

/// The congestion state of one connection (RFC 5681 section 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Congestion {
    /// cwnd.
    pub cwnd: u64,
    /// ssthresh.
    pub ssthresh: u64,
    /// SMSS.
    pub mss: u64,
    /// The duplicate ACKs counted since the last new ACK.
    pub duplicate_acks: u64,
    /// In fast recovery (section 3.2).
    pub recovery: Recovery,
    /// SND.NXT when congestion avoidance last raised cwnd: the next raise
    /// waits for an ACK at or past it, so cwnd grows at most once per RTT
    /// there (section 3.1, "MUST NOT be increased by more than SMSS bytes
    /// per RTT").
    pub round_end: u64,
}

/// Whether a connection is in fast recovery, or recovering from a
/// retransmission timeout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Recovery {
    /// Neither.
    None,
    /// Fast recovery (section 3.2).
    Fast,
    /// After a retransmission timeout, before a new ACK (section 3.1).
    Timeout,
}

/// The initial window for an SMSS of `mss` (section 3.1, equation 1).
#[must_use]
pub const fn initial_window(mss: u64) -> u64 {
    if mss > 2190 {
        2 * mss
    } else if mss > 1095 {
        3 * mss
    } else {
        4 * mss
    }
}

impl Congestion {
    /// The state at the start of a connection whose SMSS is `mss`.
    #[must_use]
    pub const fn new(mss: u64) -> Self {
        Self {
            cwnd: initial_window(mss),
            ssthresh: LARGEST_WINDOW,
            mss,
            duplicate_acks: 0,
            recovery: Recovery::None,
            round_end: 0,
        }
    }
}

/// An ACK that moves SND.UNA from `una`, acknowledging `bytes` octets,
/// with SND.NXT at `next` (sections 3.1 and 3.2). Slow start grows cwnd by
/// at most SMSS per ACK; congestion avoidance by SMSS*SMSS/cwnd once per
/// RTT; an ACK in fast recovery deflates cwnd to ssthresh (section 3.2,
/// step 6).
#[must_use]
#[allow(
    clippy::manual_checked_ops,
    reason = "`checked_div` is an axiom in Aeneas's library"
)]
#[allow(
    clippy::inline_always,
    reason = "small arithmetic called on every ACK; out of line returns 48-byte Congestion via stack STLF"
)]
#[inline(always)]
pub const fn new_ack(c: Congestion, bytes: u64, una: u64, next: u64) -> Congestion {
    let mut out = c;
    out.duplicate_acks = 0;
    out.recovery = Recovery::None;
    if matches!(c.recovery, Recovery::Fast) {
        out.cwnd = c.ssthresh;
        return out;
    }
    if bytes == 0 {
        return out;
    }
    if c.cwnd < c.ssthresh {
        out.cwnd = c.cwnd + min64(bytes, c.mss);
        return out;
    }
    if una < c.round_end {
        return out;
    }
    let quotient = if c.cwnd == 0 {
        0
    } else {
        c.mss * c.mss / c.cwnd
    };
    out.cwnd = c.cwnd + min64(c.mss, max64(1, quotient));
    out.round_end = next;
    out
}

/// ssthresh after a loss with `flight` octets outstanding (section 3.1,
/// equation 4).
#[must_use]
pub const fn loss_threshold(flight: u64, mss: u64) -> u64 {
    max64(flight / 2, 2 * mss)
}

/// A duplicate ACK with `flight` octets outstanding (section 3.2). The
/// third starts fast recovery: ssthresh from equation 4 and cwnd ssthresh
/// plus three segments; each later one inflates cwnd by one segment.
/// Answers the new state and whether the first unacknowledged segment is
/// to be sent again now (fast retransmit).
#[cold]
#[inline(never)]
#[must_use]
pub const fn duplicate_ack(c: Congestion, flight: u64) -> (Congestion, Resend) {
    let mut out = c;
    out.duplicate_acks = c.duplicate_acks + 1;
    if matches!(c.recovery, Recovery::Fast) {
        out.cwnd = c.cwnd + c.mss;
        return (out, Resend::No);
    }
    if out.duplicate_acks == 3 {
        let threshold = loss_threshold(flight, c.mss);
        out.recovery = Recovery::Fast;
        out.ssthresh = threshold;
        out.cwnd = threshold + 3 * c.mss;
        return (out, Resend::First);
    }
    (out, Resend::No)
}

/// A retransmission timeout with `flight` octets outstanding (section 3.1,
/// equations 4 and 5): ssthresh halves the flight unless a timeout is
/// already being recovered from, and cwnd is one segment, the loss window.
#[cold]
#[inline(never)]
#[must_use]
pub const fn timeout(c: Congestion, flight: u64) -> Congestion {
    let mut out = c;
    if !matches!(c.recovery, Recovery::Timeout) {
        out.ssthresh = loss_threshold(flight, c.mss);
    }
    out.cwnd = c.mss;
    out.duplicate_acks = 0;
    out.recovery = Recovery::Timeout;
    out
}

/// The restart window after `idle_ms` of no sending, with the RTO `rto_ms`
/// (section 4.1): cwnd falls to the smaller of the initial window and cwnd
/// when the idle time passed one RTO.
#[cold]
#[inline(never)]
#[must_use]
pub const fn idle_restart(c: Congestion, idle_ms: u64, rto_ms: u64) -> Congestion {
    let mut out = c;
    if idle_ms > rto_ms {
        out.cwnd = min64(initial_window(c.mss), c.cwnd);
    }
    out
}

/// The octets in flight between SND.UNA and SND.NXT.
#[must_use]
pub const fn flight(una: u64, next: u64) -> u64 {
    sub0(next, una)
}
