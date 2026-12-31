//! RFC 5681's congestion control: slow start, congestion avoidance, fast
//! retransmit and fast recovery, and the restart after idle, in octets. The
//! initial slow start runs `HyStart++` (RFC 9406).

pub use crate::conn::Resend;
use crate::seq::{max64, min64, sub0};

/// RFC 7323 section 2.3: the largest window a peer can advertise.
pub const LARGEST_WINDOW: u64 = 65535 << 14;

/// The congestion state of one connection (RFC 5681 section 2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Congestion {
    /// cwnd.
    pub(crate) cwnd: u64,
    /// ssthresh.
    pub(crate) ssthresh: u64,
    /// SMSS.
    pub(crate) mss: u64,
    /// The duplicate ACKs counted since the last new ACK.
    pub(crate) duplicate_acks: u64,
    /// In fast recovery (section 3.2).
    pub(crate) recovery: Recovery,
    /// SND.NXT when congestion avoidance last raised cwnd: the next raise
    /// waits for an ACK that finds SND.UNA at or past it, so one of a segment
    /// sent after the raise, and cwnd grows once per RTT there (section 3.1,
    /// "SHOULD increment cwnd per equation (2) once per RTT"; "MUST NOT be
    /// increased by more than SMSS bytes per RTT").
    pub(crate) round_end: u64,
    /// RFC 6582 `recover`: the highest sequence number transmitted when fast
    /// retransmit was last entered or the retransmission timer last expired
    /// (RFC 6582 section 3.2 steps 1, 2 and 4).
    pub(crate) recover: u64,
    /// How fast recovery repairs loss.
    pub(crate) repair: Repair,
    /// `HyStart++` in the initial slow start (RFC 9406).
    pub(crate) hystart: HyStart,
}

/// RFC 9406 section 4.3: `MIN_RTT_THRESH`, in milliseconds.
pub const MIN_RTT_THRESH: u64 = 4;
/// RFC 9406 section 4.3: `MAX_RTT_THRESH`, in milliseconds.
pub const MAX_RTT_THRESH: u64 = 16;
/// RFC 9406 section 4.3: `MIN_RTT_DIVISOR`.
pub const MIN_RTT_DIVISOR: u64 = 8;
/// RFC 9406 section 4.3: `N_RTT_SAMPLE`.
pub const N_RTT_SAMPLE: u64 = 8;
/// RFC 9406 section 4.3: `CSS_GROWTH_DIVISOR`.
pub const CSS_GROWTH_DIVISOR: u64 = 4;
/// RFC 9406 section 4.3: `CSS_ROUNDS`.
pub const CSS_ROUNDS: u64 = 5;
/// An RTT of infinity (RFC 9406 section 4.2), in milliseconds.
pub const NO_RTT: u64 = u64::MAX;

/// The state of `HyStart++` (RFC 9406 section 4.2), RTTs in milliseconds.
///
/// It runs while ssthresh keeps its initial value, `LARGEST_WINDOW` ("An
/// implementation SHOULD use `HyStart++` only for the initial slow start
/// (when the ssthresh is at its initial value of arbitrarily high per
/// \[RFC5681\])", section 4.3), and cwnd is below it. Its RTT samples are
/// the ones RFC 6298 takes, so Karn's algorithm keeps out those of
/// retransmitted segments.
///
/// L, the most of an ACK's octets that grow cwnd, is one SMSS: section 4.3
/// lets an implementation tune it ("An implementation MAY tune them"), and
/// one SMSS keeps RFC 5681 section 3.1's "During slow start, a TCP increments
/// cwnd by at most SMSS bytes for each ACK received that cumulatively
/// acknowledges new data".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HyStart {
    /// `windowEnd`: "When `windowEnd` is `ACKed`, the current round ends and
    /// `windowEnd` is set to SND.NXT": when an ACK passes it.
    pub window_end: u64,
    /// `lastRoundMinRTT`.
    pub last_round_min_rtt: u64,
    /// `currentRoundMinRTT`.
    pub current_round_min_rtt: u64,
    /// `rttSampleCount`.
    pub rtt_sample_count: u64,
    /// `cssBaselineMinRtt`: [`NO_RTT`] in standard slow start, and the
    /// round's minimum RTT that started Conservative Slow Start (CSS) while
    /// in it.
    pub css_baseline_min_rtt: u64,
    /// The CSS rounds begun, the partial round CSS started in counted ("If
    /// the transition into CSS happens in the middle of a round, that
    /// partial round counts towards the limit").
    pub css_rounds: u64,
}

impl HyStart {
    /// The state at the start of a connection: "`lastRoundMinRTT` and
    /// `currentRoundMinRTT` are initialized to infinity at the
    /// initialization time". `windowEnd` is 0, so the first ACK starts a
    /// round.
    pub const INITIAL: Self = Self {
        window_end: 0,
        last_round_min_rtt: NO_RTT,
        current_round_min_rtt: NO_RTT,
        rtt_sample_count: 0,
        css_baseline_min_rtt: NO_RTT,
        css_rounds: 0,
    };
}

/// How fast recovery repairs the losses of one window.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repair {
    /// By partial acknowledgments (RFC 6582), on "TCP connections that are
    /// unable to use the TCP Selective Acknowledgment (SACK) option"
    /// (RFC 6582 section 1).
    Partial,
    /// By the SACK scoreboard (RFC 6675), when SACK was agreed.
    Sack,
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

/// The most segments of new data the initial window holds for an SMSS of
/// `mss` (section 3.1): "MUST NOT be more than 2 segments" above 2190
/// octets, 3 above 1095, else 4.
#[must_use]
pub const fn initial_window_segments(mss: u64) -> u64 {
    if mss > 2190 {
        2
    } else if mss > 1095 {
        3
    } else {
        4
    }
}

impl Congestion {
    /// The state at the start of a connection whose SMSS is `mss`.
    #[must_use]
    pub(crate) const fn new(mss: u64) -> Self {
        Self {
            cwnd: initial_window(mss),
            ssthresh: LARGEST_WINDOW,
            mss,
            duplicate_acks: 0,
            recovery: Recovery::None,
            round_end: 0,
            recover: 0,
            repair: Repair::Partial,
            hystart: HyStart::INITIAL,
        }
    }

    /// The state when the connection is synchronized, with ISS `iss`:
    /// "When the TCP protocol control block is initialized, recover is set
    /// to the initial send sequence number" (RFC 6582 section 3.2 step 1).
    /// Fast recovery repairs loss as `repair` says.
    #[must_use]
    pub(crate) const fn opened(mss: u64, iss: u64, repair: Repair) -> Self {
        let mut out = Self::new(mss);
        out.recover = iss;
        out.repair = repair;
        out
    }

    /// SMSS lowered to `mss` before any data is sent (in SYN-RECEIVED,
    /// with only the SYN,ACK sent): cwnd stays within the initial window
    /// of the new SMSS, and at one SMSS when it was one SMSS, after a lost
    /// SYN or SYN,ACK (RFC 5681 section 3.1: "IW, the initial value of
    /// cwnd, MUST be set using the following guidelines as an upper
    /// bound"; "if the SYN or SYN/ACK is lost, the initial window used by
    /// a sender after a correctly transmitted SYN MUST be one segment
    /// consisting of at most SMSS bytes").
    #[must_use]
    pub(crate) const fn lowered_before_data(self, mss: u64) -> Self {
        let mut out = self;
        out.mss = mss;
        if self.cwnd <= self.mss {
            out.cwnd = min64(self.cwnd, mss);
            return out;
        }
        // cwnd = min(cwnd, segments * mss), the product formed only when it
        // is at most cwnd.
        let segments = initial_window_segments(mss);
        if mss <= self.cwnd / segments {
            out.cwnd = segments * mss;
        }
        out
    }

    /// SMSS lowered to `mss` after our SYN is acknowledged and before any
    /// data is: cwnd keeps its number of segments, `cwnd * mss / SMSS`
    /// rounded down, so the initial window (RFC 5681 section 3.1, set in
    /// segments of SMSS), one segment after a lost SYN or SYN,ACK, stays
    /// that many segments of the new SMSS. `mss` is below SMSS, so SMSS is
    /// not zero.
    #[must_use]
    pub const fn lowered_after_syn(self, mss: u64) -> Self {
        let mut out = self;
        out.mss = mss;
        out.cwnd = ((self.cwnd as u128 * mss as u128) / self.mss as u128) as u64;
        out
    }
}

/// An ACK that moves SND.UNA from `una` to `ack`, acknowledging `bytes`
/// octets, with SND.NXT at `next` (RFC 5681 sections 3.1 and 3.2, RFC 6582
/// section 3.2 step 3). In fast recovery the ACK is full or partial
/// ([`recovery_ack`]); otherwise [`open_ack`].
#[must_use]
#[allow(
    clippy::inline_always,
    reason = "small arithmetic called on every ACK; out of line returns the Congestion via stack STLF"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn new_ack(c: Congestion, bytes: u64, una: u64, ack: u64, next: u64) -> Congestion {
    if matches!(c.recovery, Recovery::Fast) {
        return recovery_ack(c, bytes, ack);
    }
    open_ack(c, bytes, una, next)
}

/// An ACK that moves SND.UNA from `una`, acknowledging `bytes` octets,
/// with SND.NXT at `next`, outside fast recovery (RFC 5681 section 3.1).
/// Slow start grows cwnd by [`slow_start_step`] per ACK; congestion
/// avoidance by equation (2) once per RTT.
#[must_use]
#[allow(
    clippy::inline_always,
    reason = "small arithmetic called on every ACK; out of line returns the Congestion via stack STLF"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn open_ack(c: Congestion, bytes: u64, una: u64, next: u64) -> Congestion {
    let mut out = c;
    out.duplicate_acks = 0;
    out.recovery = Recovery::None;
    if bytes == 0 {
        return out;
    }
    if c.cwnd < c.ssthresh {
        out.cwnd = min64(
            c.cwnd.saturating_add(slow_start_step(c, bytes)),
            LARGEST_WINDOW,
        );
        return out;
    }
    if una < c.round_end {
        return out;
    }
    out.cwnd = min64(c.cwnd.saturating_add(min64(bytes, c.mss)), LARGEST_WINDOW);
    out.round_end = next;
    out
}

/// Whether `HyStart++` runs: outside loss recovery, in the initial slow start
/// with ssthresh still at its initial value (RFC 9406 section 4.3), and cwnd
/// below it.
#[must_use]
#[allow(
    clippy::inline_always,
    reason = "small HyStart++ arithmetic on every ACK of the initial slow start"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn hystart_on(c: Congestion) -> bool {
    matches!(c.recovery, Recovery::None) & (c.ssthresh == LARGEST_WINDOW) & (c.cwnd < c.ssthresh)
}

/// Slow start's increase of cwnd for an ACK of `bytes` new octets: RFC 5681
/// equation (2), `min(N, SMSS)`; in the CSS of `HyStart++` a quarter of it,
/// `min(N, L * SMSS) / CSS_GROWTH_DIVISOR` (RFC 9406 section 4.2).
#[must_use]
#[allow(
    clippy::inline_always,
    reason = "small HyStart++ arithmetic on every ACK of the initial slow start"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn slow_start_step(c: Congestion, bytes: u64) -> u64 {
    let step = min64(bytes, c.mss);
    if (c.ssthresh == LARGEST_WINDOW) & (c.hystart.css_baseline_min_rtt != NO_RTT) {
        step / CSS_GROWTH_DIVISOR
    } else {
        step
    }
}

/// The rounds of `HyStart++` (RFC 9406 section 4.2) in `c` on an ACK up to
/// `ack`, with SND.NXT at `next`, before the ACK's RTT sample. When the ACK
/// passes `windowEnd` (it acknowledges the octet there) the round ends:
/// after `CSS_ROUNDS` rounds of CSS, "enter congestion avoidance by setting
/// the ssthresh to the current cwnd"; otherwise the next round starts,
/// "`lastRoundMinRTT = currentRoundMinRTT`, `currentRoundMinRTT =
/// infinity`, `rttSampleCount = 0`", with `windowEnd` at SND.NXT.
#[allow(
    clippy::inline_always,
    reason = "small HyStart++ arithmetic on every ACK of the initial slow start"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn hystart_round(c: &mut Congestion, ack: u64, next: u64) {
    if !hystart_on(*c) | (ack <= c.hystart.window_end) {
        return;
    }
    let css = c.hystart.css_baseline_min_rtt != NO_RTT;
    if css & (c.hystart.css_rounds >= CSS_ROUNDS) {
        c.ssthresh = c.cwnd;
        return;
    }
    c.hystart.window_end = next;
    c.hystart.last_round_min_rtt = c.hystart.current_round_min_rtt;
    c.hystart.current_round_min_rtt = NO_RTT;
    c.hystart.rtt_sample_count = 0;
    if css {
        c.hystart.css_rounds += 1;
    }
}
/// `HyStart++` on an RTT sample of `rtt` ms from an ACK (RFC 9406 section
/// 4.2): "`currentRoundMinRTT = min(currentRoundMinRTT, currRTT)`,
/// `rttSampleCount += 1`". Once the round has `N_RTT_SAMPLE` samples,
/// standard slow start enters CSS when "`currentRoundMinRTT >=
/// (lastRoundMinRTT + RttThresh)`", with "`RttThresh =
/// max(MIN_RTT_THRESH, min(lastRoundMinRTT / MIN_RTT_DIVISOR,
/// MAX_RTT_THRESH))`"; CSS resumes slow start when "`currentRoundMinRTT <
/// cssBaselineMinRtt`".
#[allow(
    clippy::inline_always,
    reason = "small HyStart++ arithmetic on every ACK of the initial slow start"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub const fn hystart_sample(c: &mut Congestion, rtt: u64) {
    if !hystart_on(*c) {
        return;
    }
    let current = min64(c.hystart.current_round_min_rtt, rtt);
    let count = c.hystart.rtt_sample_count.saturating_add(1);
    c.hystart.current_round_min_rtt = current;
    c.hystart.rtt_sample_count = count;
    if count < N_RTT_SAMPLE {
        return;
    }
    let baseline = c.hystart.css_baseline_min_rtt;
    if baseline == NO_RTT {
        let last = c.hystart.last_round_min_rtt;
        if (current == NO_RTT) | (last == NO_RTT) {
            return;
        }
        let thresh = max64(
            MIN_RTT_THRESH,
            min64(last / MIN_RTT_DIVISOR, MAX_RTT_THRESH),
        );
        if current >= last.saturating_add(thresh) {
            c.hystart.css_baseline_min_rtt = current;
            c.hystart.css_rounds = 1;
        }
    } else if current < baseline {
        c.hystart.css_baseline_min_rtt = NO_RTT;
        c.hystart.css_rounds = 0;
    }
}

/// An ACK of new data in fast recovery, up to `ack`, acknowledging `bytes`
/// octets (RFC 6582 section 3.2 step 3; RFC 6675 section 5, steps A and
/// B). A full acknowledgment, of all the data up to and including
/// `recover`, deflates cwnd to ssthresh and ends fast recovery. A partial
/// one stays in fast recovery. Without SACK it deflates cwnd by `bytes` and
/// adds back SMSS when `bytes` is at least SMSS, and the caller retransmits
/// the first unacknowledged segment. With SACK cwnd rises by no more than
/// SMSS (RFC 5681 section 3.1), and the caller holds it to what the
/// scoreboard shows ([`sack_window`]).
#[cold]
#[inline(never)]
#[must_use]
pub const fn recovery_ack(c: Congestion, bytes: u64, ack: u64) -> Congestion {
    let mut out = c;
    out.duplicate_acks = 0;
    if ack > c.recover {
        out.cwnd = c.ssthresh;
        out.recovery = Recovery::None;
        return out;
    }
    if matches!(c.repair, Repair::Sack) {
        out.cwnd = min64(c.cwnd.saturating_add(c.mss), LARGEST_WINDOW);
        return out;
    }
    let back = if bytes >= c.mss { c.mss } else { 0 };
    out.cwnd = sub0(c.cwnd, bytes).saturating_add(back);
    out
}

/// In fast recovery with SACK, cwnd held to what the scoreboard shows: no
/// more than ssthresh plus the octets of the `flight` that are not in the
/// `pipe` of RFC 6675 section 4, which have left the network. RFC 5681
/// section 3.2 inflates cwnd for exactly those ("the additional segment
/// that has left the network", step 4), so with cwnd under this bound new
/// data goes only when RFC 6675 section 5 step C allows it, "cwnd - pipe >=
/// 1 SMSS" with the cwnd of its step 4.2, which is ssthresh.
#[must_use]
pub const fn sack_window(c: Congestion, flight: u64, pipe: u64) -> Congestion {
    let mut out = c;
    out.cwnd = min64(c.cwnd, c.ssthresh.saturating_add(sub0(flight, pipe)));
    out
}

/// RFC 6582 section 3.2: the Cumulative Acknowledgment `ack` "covers more
/// than recover" when `ack_number - 1 > recover`.
#[must_use]
pub const fn covers(ack: u64, recover: u64) -> bool {
    sub0(ack, 1) > recover
}

/// ssthresh after a loss with `flight` octets outstanding (section 3.1,
/// equation 4).
#[must_use]
pub const fn loss_threshold(flight: u64, mss: u64) -> u64 {
    max64(flight / 2, 2 * mss)
}

/// A duplicate ACK with `flight` octets outstanding, SND.UNA at `una` and
/// SND.NXT at `next` (RFC 5681 section 3.2, RFC 6582 section 3.2 step 2).
/// The third starts fast recovery when `una` covers more than `recover`:
/// `recover` becomes `next - 1`, ssthresh equation 4 and cwnd ssthresh plus
/// three segments; each later one inflates cwnd by one segment up to the
/// largest advertised window. A third that does not cover `recover` does
/// not enter fast retransmit.
/// Answers the new state and whether the first unacknowledged
/// segment is to be sent again now (fast retransmit).
#[cold]
#[inline(never)]
#[must_use]
pub const fn duplicate_ack(
    c: Congestion,
    flight: u64,
    una: u64,
    next: u64,
) -> (Congestion, Resend) {
    let mut out = c;
    out.duplicate_acks = c.duplicate_acks.saturating_add(1);
    if matches!(c.recovery, Recovery::Fast) {
        out.cwnd = min64(c.cwnd.saturating_add(c.mss), LARGEST_WINDOW);
        return (out, Resend::No);
    }
    if out.duplicate_acks == 3 {
        if covers(una, c.recover) {
            let threshold = loss_threshold(flight, c.mss);
            out.recovery = Recovery::Fast;
            out.ssthresh = threshold;
            out.cwnd = threshold.saturating_add(3 * c.mss);
            out.recover = sub0(next, 1);
            return (out, Resend::First);
        }
        // RFC 6582 section 3.2 step 2: do not enter fast retransmit and do not
        // reset ssthresh when SND.UNA does not cover `recover`.
        return (out, Resend::No);
    }
    (out, Resend::No)
}

/// A retransmission timeout with `flight` octets outstanding and SND.NXT
/// at `next` (section 3.1, equations 4 and 5; RFC 6582 section 3.2 step
/// 4): ssthresh halves the flight unless SND.UNA was already retransmitted
/// by the timer. cwnd is one segment, the loss window, and `recover` is the
/// highest sequence number transmitted, and fast recovery ends.
#[cold]
#[inline(never)]
#[must_use]
pub const fn timeout(
    c: Congestion,
    flight: u64,
    next: u64,
    una_resent_by_timer: bool,
) -> Congestion {
    let mut out = c;
    if !una_resent_by_timer {
        out.ssthresh = loss_threshold(flight, c.mss);
    }
    out.cwnd = c.mss;
    out.duplicate_acks = 0;
    out.recovery = Recovery::Timeout;
    out.recover = sub0(next, 1);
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

/// Which congestion control algorithm a connection runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Algorithm {
    /// RFC 5681 Reno with RFC 6582 `NewReno` fast recovery (default).
    Reno,
    /// RFC 9438 CUBIC, fixed-point integer arithmetic.
    #[cfg(feature = "cubic")]
    Cubic,
}

/// Maximum elapsed time difference `|t - K|` in milliseconds before clamping
/// the cubic delta (2,000 seconds; prevents intermediate overflow in `u128`).
#[cfg(feature = "cubic")]
pub const CUBIC_DELTA_MAX_MS: u64 = 2_000_000;

/// Exact integer floor cube root: returns `r` such that
/// `r^3 <= n < (r + 1)^3`, using pure `u64` binary search with zero overflow.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn icbrt(n: u64) -> u64 {
    let mut lo: u64 = 0;
    // 2_642_245^3 = 18_446_738_065_978_568_125 <= u64::MAX < 2_642_246^3.
    let mut hi: u64 = 2_642_246;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if mid * mid * mid <= n {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// RFC 9438 CUBIC per-connection state, all window sizes in octets and times
/// in milliseconds.
#[cfg(feature = "cubic")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cubic {
    /// `W_max` in octets (RFC 9438 section 4.1.2).
    pub(crate) w_max: u64,
    /// `cwnd_prior` in octets (RFC 9438 section 4.1.2).
    pub(crate) cwnd_prior: u64,
    /// `cwnd_epoch` in octets (RFC 9438 section 4.1.2).
    pub(crate) cwnd_epoch: u64,
    /// `W_est` in octets, Reno-friendly window estimate (RFC 9438 section 4.3).
    pub(crate) w_est: u64,
    /// `K` in milliseconds (RFC 9438 section 4.2, Figure 2).
    pub(crate) k_ms: u64,
    /// `t_epoch` in milliseconds (RFC 9438 section 4.1.2).
    pub(crate) t_epoch: u64,
    /// Time of the first application-limited ACK `cubic_new_ack` took since its
    /// last one in congestion avoidance (RFC 9438 section 5.8), else `FAR`.
    pub(crate) limited_since: u64,
    /// Whether the current congestion avoidance epoch has started.
    pub(crate) epoch_active: bool,
    /// Whether fast convergence is enabled (RFC 9438 section 4.7).
    pub(crate) fast_convergence: bool,
    /// Fractional accumulator for concave/convex `(target - cwnd) * mss / cwnd`.
    pub(crate) cwnd_cnt: u64,
    /// Fractional remainder mod `17 * cwnd` for `W_est` updates.
    pub(crate) est_rem: u64,
}

#[cfg(feature = "cubic")]
impl Cubic {
    /// Initial CUBIC state at connection start (fast convergence enabled).
    pub(crate) const INITIAL: Self = Self {
        w_max: 0,
        cwnd_prior: 0,
        cwnd_epoch: 0,
        w_est: 0,
        k_ms: 0,
        t_epoch: 0,
        limited_since: crate::seq::FAR,
        epoch_active: false,
        fast_convergence: true,
        cwnd_cnt: 0,
        est_rem: 0,
    };
}

/// RFC 9438 section 4.2 Figure 2: `K = cbrt((W_max - cwnd_epoch) / C)` in
/// milliseconds, with `C = 0.4` segments/s^3 (`1 / C = 2.5`, so in ms
/// `K_ms = floor(cbrt(2_500_000_000 * (w_max - cwnd_epoch) / mss))`).
#[cfg(feature = "cubic")]
#[must_use]
#[allow(
    clippy::manual_checked_ops,
    reason = "`checked_div` is an axiom in Aeneas's library"
)]
pub const fn cubic_k_ms(w_max: u64, cwnd_epoch: u64, mss: u64) -> u64 {
    if (w_max <= cwnd_epoch) | (mss == 0) {
        return 0;
    }
    let diff = (w_max - cwnd_epoch) as u128;
    let arg = (2_500_000_000u128 * diff) / (mss as u128);
    let capped = if arg > u64::MAX as u128 {
        u64::MAX
    } else {
        arg as u64
    };
    icbrt(capped)
}

/// RFC 9438 section 4.2 Figure 1: `W_cubic(t) = C * (t - K)^3 + W_max` in
/// octets, with `C = 0.4` segments/s^3 and `t_ms`, `k_ms` in milliseconds.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_w(w_max: u64, k_ms: u64, mss: u64, t_ms: u64) -> u64 {
    let delta = if t_ms >= k_ms {
        t_ms - k_ms
    } else {
        k_ms - t_ms
    };
    let d = min64(delta, CUBIC_DELTA_MAX_MS) as u128;
    let d3 = d * d * d;
    let bytes_u128 = (4u128 * d3 * (mss as u128)) / 10_000_000_000u128;
    let bytes = if bytes_u128 > LARGEST_WINDOW as u128 {
        LARGEST_WINDOW
    } else {
        bytes_u128 as u64
    };
    if t_ms < k_ms {
        sub0(w_max, bytes)
    } else {
        min64(w_max.saturating_add(bytes), LARGEST_WINDOW)
    }
}

/// RFC 9438 section 4.2: target window after one RTT, clamped to
/// `[cwnd, 1.5 * cwnd]` so CUBIC is non-decreasing and slower than slow start.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_target(
    cwnd: u64,
    w_max: u64,
    k_ms: u64,
    mss: u64,
    t_ms: u64,
    rtt_ms: u64,
) -> u64 {
    let w_next = cubic_w(w_max, k_ms, mss, t_ms.saturating_add(rtt_ms));
    let upper = min64(cwnd.saturating_add(cwnd / 2), LARGEST_WINDOW);
    if w_next < cwnd {
        cwnd
    } else if w_next > upper {
        upper
    } else {
        w_next
    }
}

/// RFC 9438 section 4.6 Figure 5: `ssthresh = max(flight * beta_cubic, 2 * SMSS)`,
/// `beta_cubic = 0.7`. `flight * 7` may not fit in a `u64`: `flight / 10` and
/// `flight % 10` are multiplied apart, and then no product is above
/// `max(flight, 63)`.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_ssthresh(flight: u64, mss: u64) -> u64 {
    let scaled = 7 * (flight / 10) + 7 * (flight % 10) / 10;
    max64(scaled, 2 * mss)
}

/// RFC 9438 section 4.7 fast convergence: before window reduction, if fast
/// convergence is enabled and `cwnd < W_max`, reduce `W_max = cwnd * (1 + beta) / 2`
/// (`17 / 20`, computed as in `cubic_ssthresh`), else `W_max = cwnd`.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_w_max_update(cwnd: u64, w_max: u64, fast_convergence: bool) -> u64 {
    if fast_convergence & (cwnd < w_max) {
        17 * (cwnd / 20) + 17 * (cwnd % 20) / 20
    } else {
        cwnd
    }
}

/// RFC 9438 sections 4.6 and 4.7: multiplicative decrease on packet loss.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_on_loss(c: Congestion, cb: Cubic, flight: u64) -> (Congestion, Cubic) {
    let mut out = c;
    let mut cb_out = cb;
    cb_out.w_max = cubic_w_max_update(c.cwnd, cb.w_max, cb.fast_convergence);
    cb_out.cwnd_prior = c.cwnd;
    let threshold = cubic_ssthresh(flight, c.mss);
    out.ssthresh = threshold;
    out.cwnd = threshold;
    cb_out.epoch_active = false;
    cb_out.cwnd_cnt = 0;
    cb_out.est_rem = 0;
    (out, cb_out)
}

/// The state after a loss found at a congestion window of `cwnd`: `cut`, from
/// `was`. "the TCP sender's congestion window should be reduced only once in
/// response to a series of dropped and/or CE packets from a single window of
/// data" (RFC 3168 section 6.1.2), so in a window of data `reduced` before,
/// `W_max` and `cwnd_prior` stay as that reduction set them, from the window
/// "just before _cwnd_ was reduced in the last congestion event" (RFC 9438
/// section 4.1.2). Linux's `tcp_enter_recovery` likewise starts no reduction
/// in CWR. When `cwnd` is above `was.cwnd_prior`, as when CUBIC was turned on
/// after that reduction, `was` holds nothing of it, and `cut` stands.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cut_once(was: Cubic, mut cut: Cubic, cwnd: u64, reduced: bool) -> Cubic {
    if reduced & (cwnd <= was.cwnd_prior) {
        cut.w_max = was.w_max;
        cut.cwnd_prior = was.cwnd_prior;
    }
    cut
}

/// RFC 9438 section 4.6 Figure 5: multiplicative decrease on ECN-Echo
/// (`cwnd >= 1 * SMSS`, `ssthresh >= 2 * SMSS`).
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_on_ece(c: Congestion, cb: Cubic, flight: u64) -> (Congestion, Cubic) {
    let mut out = c;
    let mut cb_out = cb;
    cb_out.w_max = cubic_w_max_update(c.cwnd, cb.w_max, cb.fast_convergence);
    cb_out.cwnd_prior = c.cwnd;
    let raw = 7 * (flight / 10) + 7 * (flight % 10) / 10;
    out.cwnd = max64(raw, c.mss);
    out.ssthresh = max64(raw, 2 * c.mss);
    cb_out.epoch_active = false;
    cb_out.cwnd_cnt = 0;
    cb_out.est_rem = 0;
    (out, cb_out)
}

/// RFC 9438 section 4.8: retransmission timeout, with SND.NXT at `next`.
///
/// Reduces `cwnd` to 1 SMSS, sets `ssthresh` using `beta_cubic = 0.7` unless
/// SND.UNA was already retransmitted by the timer, and resets `K` and `W_max` so the
/// next congestion avoidance stage starts from `W_max = cwnd_epoch`, `K = 0`.
/// `recover` becomes the highest sequence number transmitted (RFC 6582
/// section 3.2 step 4).
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_timeout(
    c: Congestion,
    cb: Cubic,
    flight: u64,
    next: u64,
    una_resent_by_timer: bool,
) -> (Congestion, Cubic) {
    let mut out = c;
    let mut cb_out = cb;
    if !matches!(c.recovery, Recovery::Timeout) {
        cb_out.cwnd_prior = c.cwnd;
    }
    if !una_resent_by_timer {
        out.ssthresh = cubic_ssthresh(flight, c.mss);
    }
    out.cwnd = c.mss;
    out.duplicate_acks = 0;
    out.recovery = Recovery::Timeout;
    out.recover = sub0(next, 1);
    cb_out.k_ms = 0;
    cb_out.w_max = 0;
    cb_out.epoch_active = false;
    cb_out.cwnd_cnt = 0;
    cb_out.est_rem = 0;
    (out, cb_out)
}

/// RFC 9438 sections 4.2 and 5.8: idle restart clamps `cwnd` to
/// `min(IW, cwnd)` and excludes the idle period from `t`.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_idle_restart(
    c: Congestion,
    cb: Cubic,
    idle_ms: u64,
    rto_ms: u64,
) -> (Congestion, Cubic) {
    let mut out = c;
    let mut cb_out = cb;
    if idle_ms > rto_ms {
        out.cwnd = min64(initial_window(c.mss), c.cwnd);
        cb_out.epoch_active = false;
        cb_out.cwnd_cnt = 0;
        cb_out.est_rem = 0;
    }
    (out, cb_out)
}

/// RFC 9438 section 4.3 Figure 4: updates `W_est` for `acked` acknowledged
/// octets using `alpha_cubic = 3*(1 - beta)/(1 + beta) = 9/17` while
/// `W_est < cwnd_prior`, and `alpha_cubic = 1` once `W_est >= cwnd_prior`.
#[cfg(feature = "cubic")]
#[must_use]
#[allow(
    clippy::manual_checked_ops,
    reason = "`checked_div` is an axiom in Aeneas's library"
)]
const fn cubic_update_est(mut cb: Cubic, cwnd: u64, mss: u64, acked: u64) -> Cubic {
    if cwnd == 0 {
        return cb;
    }
    let alpha_num: u128 = if cb.w_est < cb.cwnd_prior { 9 } else { 17 };
    let den: u128 = 17u128 * (cwnd as u128);
    let num = (cb.est_rem as u128) + alpha_num * (acked as u128) * (mss as u128);
    let inc = (num / den) as u64;
    cb.w_est = min64(cb.w_est.saturating_add(inc), LARGEST_WINDOW);
    cb.est_rem = (num % den) as u64;
    cb
}

/// RFC 9438 sections 4.2-4.5, 4.10 and 5.8: CUBIC update on a new ACK.
///
/// Acknowledges `acked` octets, up to `ack`, at `now` with smoothed RTT
/// `rtt_ms`. In fast recovery the ACK is full or partial (`recovery_ack`,
/// RFC 6582 section 3.2 step 3). When `app_limited` is true, `cwnd` is not
/// increased, and the time until the next ACK that is not application-limited
/// is left out of `t`: the elapsed time "MUST NOT include periods during which
/// _cwnd_ has not been updated due to application-limited behavior" (section
/// 4.2). The congestion avoidance stage goes on, so `W_est` stays (section
/// 4.3).
///
/// Slow start, while "_cwnd_ is no more than _ssthresh_" (section 4.10), is
/// [`slow_start_step`], with `HyStart++`. When `HyStart++` ends the first slow
/// start without loss, `W_max` is still 0, so the epoch that starts on the
/// first ACK in congestion avoidance takes "_K_ is set to 0, and `W_max` is
/// set to the congestion window size at the beginning of the current
/// congestion avoidance stage" (section 4.10).
#[cfg(feature = "cubic")]
#[must_use]
#[allow(
    clippy::manual_checked_ops,
    reason = "`checked_div` is an axiom in Aeneas's library"
)]
pub const fn cubic_new_ack(
    c: Congestion,
    cb: Cubic,
    acked: u64,
    ack: u64,
    rtt_ms: u64,
    now: u64,
    app_limited: bool,
) -> (Congestion, Cubic) {
    let mut cb_out = cb;
    if matches!(c.recovery, Recovery::Fast) {
        cb_out.epoch_active = false;
        return (recovery_ack(c, acked, ack), cb_out);
    }
    let mut out = c;
    out.duplicate_acks = 0;
    out.recovery = Recovery::None;
    if acked == 0 {
        return (out, cb_out);
    }
    if app_limited {
        cb_out.limited_since = min64(cb_out.limited_since, now);
        return (out, cb_out);
    }
    if c.cwnd <= c.ssthresh {
        out.cwnd = min64(
            c.cwnd.saturating_add(slow_start_step(c, acked)),
            LARGEST_WINDOW,
        );
        cb_out.epoch_active = false;
        return (out, cb_out);
    }
    // The time since the first application-limited ACK taken here does not
    // count in `t`.
    let limited = sub0(now, cb_out.limited_since);
    cb_out.t_epoch = cb_out.t_epoch.saturating_add(limited);
    cb_out.limited_since = crate::seq::FAR;
    if !cb_out.epoch_active {
        cb_out.t_epoch = now;
        cb_out.cwnd_epoch = c.cwnd;
        cb_out.w_est = c.cwnd;
        cb_out.cwnd_cnt = 0;
        cb_out.est_rem = 0;
        if cb_out.w_max <= c.cwnd {
            cb_out.w_max = c.cwnd;
            cb_out.k_ms = 0;
        } else {
            cb_out.k_ms = cubic_k_ms(cb_out.w_max, c.cwnd, c.mss);
        }
        cb_out.epoch_active = true;
    }
    let t_ms = sub0(now, cb_out.t_epoch);
    cb_out = cubic_update_est(cb_out, c.cwnd, c.mss, acked);
    let w_now = cubic_w(cb_out.w_max, cb_out.k_ms, c.mss, t_ms);
    if w_now < cb_out.w_est {
        out.cwnd = max64(c.cwnd, cb_out.w_est);
        return (out, cb_out);
    }
    let target = cubic_target(c.cwnd, cb_out.w_max, cb_out.k_ms, c.mss, t_ms, rtt_ms);
    let delta = sub0(target, c.cwnd);
    if (delta > 0) & (c.cwnd > 0) {
        let num = (cb_out.cwnd_cnt as u128) + (delta as u128) * (c.mss as u128);
        let den = c.cwnd as u128;
        let inc = min64((num / den) as u64, c.mss);
        out.cwnd = min64(c.cwnd.saturating_add(inc), LARGEST_WINDOW);
        cb_out.cwnd_cnt = (num % den) as u64;
    }
    (out, cb_out)
}

/// RFC 9438 sections 4.2 and 4.6: duplicate ACK handling for CUBIC.
///
/// On the third duplicate ACK, when SND.UNA `una` covers more than
/// `recover` (RFC 6582 section 3.2 step 2), applies CUBIC's multiplicative
/// decrease and fast convergence, enters fast recovery
/// (`cwnd = ssthresh + 3 * SMSS`), sets `recover` to `next - 1`, and
/// triggers fast retransmit. A third that does not cover `recover` changes
/// neither cwnd nor ssthresh.
#[cfg(feature = "cubic")]
#[must_use]
pub const fn cubic_duplicate_ack(
    c: Congestion,
    cb: Cubic,
    flight: u64,
    una: u64,
    next: u64,
) -> (Congestion, Cubic, Resend) {
    let mut out = c;
    out.duplicate_acks = c.duplicate_acks.saturating_add(1);
    if matches!(c.recovery, Recovery::Fast) {
        out.cwnd = min64(c.cwnd.saturating_add(c.mss), LARGEST_WINDOW);
        return (out, cb, Resend::No);
    }
    if out.duplicate_acks == 3 {
        if covers(una, c.recover) {
            let (mut reduced, cb_out) = cubic_on_loss(out, cb, flight);
            reduced.recovery = Recovery::Fast;
            reduced.cwnd = min64(reduced.ssthresh.saturating_add(3 * c.mss), LARGEST_WINDOW);
            reduced.recover = sub0(next, 1);
            return (reduced, cb_out, Resend::First);
        }
        return (out, cb, Resend::No);
    }
    (out, cb, Resend::No)
}

#[cfg(test)]
mod tests {
    use super::{
        Congestion, LARGEST_WINDOW, Recovery, Repair, Resend, duplicate_ack, open_ack,
        recovery_ack, sack_window,
    };

    #[test]
    fn reno_fast_recovery_stops_inflating_at_the_window_ceiling() {
        let mut congestion = Congestion::new(1460);
        congestion.recovery = Recovery::Fast;
        congestion.cwnd = LARGEST_WINDOW - congestion.mss - 1;
        let flight = 4 * congestion.mss;
        let una = 10;
        let next = una + flight;

        let (below_ceiling, resend) = duplicate_ack(congestion, flight, una, next);
        assert_eq!(below_ceiling.cwnd, LARGEST_WINDOW - 1);
        assert_eq!(resend, Resend::No);

        let (at_ceiling, resend) = duplicate_ack(below_ceiling, flight, una, next);
        assert_eq!(at_ceiling.cwnd, LARGEST_WINDOW);
        assert_eq!(resend, Resend::No);

        let (another, resend) = duplicate_ack(at_ceiling, flight, una, next);
        assert_eq!(another.cwnd, LARGEST_WINDOW);
        assert_eq!(another.recovery, Recovery::Fast);
        assert_eq!(another.duplicate_acks, congestion.duplicate_acks + 3);
        assert_eq!(resend, Resend::No);
    }

    #[test]
    fn reno_open_ack_growth_respects_the_window_ceiling() {
        let mut congestion = Congestion::new(1460);
        congestion.cwnd = LARGEST_WINDOW - 1;
        assert_eq!(open_ack(congestion, 2, 10, 20).cwnd, LARGEST_WINDOW);

        congestion.cwnd = LARGEST_WINDOW;
        assert_eq!(open_ack(congestion, 2, 10, 20).cwnd, LARGEST_WINDOW);
    }

    #[test]
    fn sack_partial_ack_inflation_respects_the_window_ceiling() {
        let mut congestion = Congestion::new(1460);
        congestion.recovery = Recovery::Fast;
        congestion.repair = Repair::Sack;
        congestion.recover = 100;
        congestion.cwnd = LARGEST_WINDOW - 1;

        let after = recovery_ack(congestion, 1, 99);
        assert_eq!(after.cwnd, LARGEST_WINDOW);
        assert_eq!(after.recovery, Recovery::Fast);
    }

    #[test]
    fn scoreboard_window_bound_saturates_without_overflow() {
        let mut congestion = Congestion::new(1460);
        congestion.cwnd = u64::MAX;
        congestion.ssthresh = u64::MAX - 10;
        assert_eq!(sack_window(congestion, 11, 0).cwnd, u64::MAX);
    }
}
