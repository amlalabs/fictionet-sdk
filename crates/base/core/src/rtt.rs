//! Millisecond RTT estimation for TCP (RFC 6298), with conservative fixed
//! precision and explicit lifetime.
//!
//! QUIC's estimator (RFC 9002) is `fictionet_proto_quic::rtt`; it uses the
//! timer outcome and the duration bounds defined here.

use crate::{Matches, Table};

const SCALE: u128 = 65536;
const HORIZON: u128 = 18_446_744_073_709_551_616;

/// The smaller of two durations.
#[must_use]
pub const fn minimum(a: u128, b: u128) -> u128 {
    if a < b { a } else { b }
}

/// The larger of two durations.
#[must_use]
pub const fn maximum(a: u128, b: u128) -> u128 {
    if a < b { b } else { a }
}

const fn subtract(a: u128, b: u128) -> u128 {
    a.saturating_sub(b)
}

/// `a * b` where the estimator's bounds keep the product below 2^128 (the
/// proofs' `times_spec`), so it is computed without an overflow check.
const fn times(a: u128, b: u128) -> u128 {
    a.wrapping_mul(b)
}

/// `a + b` where the estimator's bounds keep the sum below 2^128 (the
/// proofs' `plus_spec`), so it is computed without an overflow check.
const fn plus(a: u128, b: u128) -> u128 {
    a.wrapping_add(b)
}

#[derive(Clone, Copy, Debug)]
struct Interval {
    lower: u128,
    upper: u128,
}

#[derive(Clone, Copy, Debug)]
struct Estimate {
    smoothed: Interval,
    variation: Interval,
}

#[cold]
#[inline(never)]
const fn first(sample: u64) -> Estimate {
    let value = (sample as u128) << 16;
    Estimate {
        smoothed: Interval {
            lower: value,
            upper: value,
        },
        variation: Interval {
            lower: value >> 1,
            upper: value >> 1,
        },
    }
}

/// Scaled-value ceiling below which all intermediate RFC 6298 updates fit in
/// `u64` without overflow (`7 * (2^60 - 1) + 2^60 + 7 < 2^63`).
const FAST_SCALED: u128 = 1u128 << 60;
/// Unscaled millisecond ceiling (`FAST_SCALED / SCALE = 2^44`, ~550 million years).
const FAST_MS: u64 = 1u64 << 44;

/// Larger of two 64-bit durations.
#[inline]
const fn max64(a: u64, b: u64) -> u64 {
    if a < b { b } else { a }
}

/// One RFC 6298 section 2.3 update of `estimate` by `sample`, in place.
/// Every endpoint and the scaled sample are at most `(2^64 - 1) * SCALE`
/// (the proofs' `Bounded`), below 2^80, so no product or sum here comes
/// near 2^128. When the endpoints and sample are below `FAST_SCALED`
/// (~550 million years), the exact same update runs in 64-bit registers.
#[inline]
fn next(estimate: &mut Estimate, sample: u64) {
    let sl = estimate.smoothed.lower;
    let su = estimate.smoothed.upper;
    let vl = estimate.variation.lower;
    let vu = estimate.variation.upper;
    if (sample < FAST_MS)
        & (sl < FAST_SCALED)
        & (su < FAST_SCALED)
        & (vl < FAST_SCALED)
        & (vu < FAST_SCALED)
    {
        let value = sample << 16;
        let s_low = sl as u64;
        let s_high = su as u64;
        let v_low = vl as u64;
        let v_high = vu as u64;
        let lower = max64(s_low.saturating_sub(value), value.saturating_sub(s_high));
        let upper = max64(s_high.saturating_sub(value), value.saturating_sub(s_low));
        estimate.smoothed.lower = u128::from((s_low.wrapping_mul(7).wrapping_add(value)) >> 3);
        estimate.smoothed.upper =
            u128::from((s_high.wrapping_mul(7).wrapping_add(value).wrapping_add(7)) >> 3);
        estimate.variation.lower = u128::from((v_low.wrapping_mul(3).wrapping_add(lower)) >> 2);
        estimate.variation.upper =
            u128::from((v_high.wrapping_mul(3).wrapping_add(upper).wrapping_add(3)) >> 2);
        return;
    }
    next_wide(estimate, sample);
}

#[cold]
#[inline(never)]
fn next_wide(estimate: &mut Estimate, sample: u64) {
    let value = u128::from(sample) << 16;
    let smoothed = estimate.smoothed;
    let lower = maximum(
        subtract(smoothed.lower, value),
        subtract(value, smoothed.upper),
    );
    let upper = maximum(
        subtract(smoothed.upper, value),
        subtract(value, smoothed.lower),
    );
    estimate.smoothed.lower = plus(times(7, smoothed.lower), value) >> 3;
    estimate.smoothed.upper = plus(plus(times(7, smoothed.upper), value), 7) >> 3;
    estimate.variation.lower = plus(times(3, estimate.variation.lower), lower) >> 2;
    estimate.variation.upper = plus(plus(times(3, estimate.variation.upper), upper), 3) >> 2;
}

/// Checked RFC 6298 timer settings, in milliseconds.
#[derive(Clone, Copy, Debug)]
pub struct TcpConfig {
    granularity: u64,
    initial_rto: u64,
    minimum: u64,
    maximum: Option<u64>,
}

impl TcpConfig {
    /// Default RFC 6298 TCP RTO configuration (1 ms granularity, 1 s initial
    /// and floor, 60 s ceiling).
    pub const DEFAULT: Self = Self {
        granularity: 1,
        initial_rto: 1000,
        minimum: 1000,
        maximum: Some(60000),
    };

    /// Reject settings that defeat the RFC's recommended floor or ceiling rules.
    #[must_use]
    pub const fn new(
        granularity: u64,
        initial_rto: u64,
        floor: u64,
        ceiling: Option<u64>,
    ) -> Option<Self> {
        if granularity == 0 {
            return None;
        }
        if floor < 1000 {
            return None;
        }
        if initial_rto < floor {
            return None;
        }
        if let Some(cap) = ceiling {
            if cap < 60000 {
                return None;
            }
            if initial_rto > cap {
                return None;
            }
        }
        Some(Self {
            granularity,
            initial_rto,
            minimum: floor,
            maximum: ceiling,
        })
    }

    /// The clock granularity, initial timeout, floor, and ceiling, in
    /// milliseconds.
    #[must_use]
    pub const fn parameters(&self) -> (u64, u64, u64, Option<u64>) {
        (
            self.granularity,
            self.initial_rto,
            self.minimum,
            self.maximum,
        )
    }
}

impl Default for TcpConfig {
    fn default() -> Self {
        Self::DEFAULT
    }
}

fn limit_duration(cfg: &TcpConfig, duration: u128) -> u128 {
    let floor = maximum(u128::from(cfg.minimum), duration);
    let bounded = match cfg.maximum {
        None => floor,
        Some(cap) => minimum(u128::from(cap), floor),
    };
    minimum(HORIZON, bounded)
}

/// The RTO of `estimate` (RFC 6298 section 2.3). The endpoints are below
/// 2^80 and the granularity below 2^64, so no product or sum here comes
/// near 2^128.
#[inline]
fn timeout(cfg: &TcpConfig, estimate: &Estimate) -> u128 {
    let su = estimate.smoothed.upper;
    let vu = estimate.variation.upper;
    if (cfg.granularity < FAST_MS) & (su < FAST_SCALED) & (vu < FAST_SCALED) {
        let variation = max64(cfg.granularity << 16, (vu as u64) << 2);
        let duration = (su as u64).wrapping_add(variation).wrapping_add(65535) >> 16;
        let floor = max64(cfg.minimum, duration);
        let bounded = match cfg.maximum {
            None => floor,
            Some(cap) => {
                if cap < floor {
                    cap
                } else {
                    floor
                }
            }
        };
        return u128::from(bounded);
    }
    timeout_wide(cfg, estimate)
}

#[cold]
#[inline(never)]
fn timeout_wide(cfg: &TcpConfig, estimate: &Estimate) -> u128 {
    let variation = maximum(
        u128::from(cfg.granularity) << 16,
        estimate.variation.upper << 2,
    );
    let duration = plus(plus(estimate.smoothed.upper, variation), SCALE - 1) >> 16;
    limit_duration(cfg, duration)
}

/// An actual transmission and acknowledgment, including Karn disambiguation.
#[derive(Debug)]
pub struct TcpSample {
    /// When the segment was sent, in milliseconds.
    pub sent_at: u64,
    /// When its acknowledgment arrived, in milliseconds.
    pub acknowledged_at: u64,
    /// Whether the segment was retransmitted, so the ACK may be for either
    /// copy (Karn's algorithm, RFC 6298 section 3).
    pub retransmitted: bool,
    /// Whether TCP timestamps tell which copy the ACK is for, so a
    /// retransmitted segment still gives a sample.
    pub timestamp_disambiguated: bool,
}

const fn eligible(observation: &TcpSample) -> bool {
    if observation.acknowledged_at < observation.sent_at {
        return false;
    }
    !observation.retransmitted | observation.timestamp_disambiguated
}

struct Eligible;

impl Matches<TcpSample> for Eligible {
    fn matches(&self, observation: &TcpSample) -> bool {
        eligible(observation)
    }
}

/// Select a real eligible sample from the engine's bounded observation table.
#[must_use]
pub fn select_tcp<const N: usize>(available: &Table<TcpSample, (), N>) -> Option<usize> {
    available.find(&Eligible)
}

/// A retransmission deadline or the connection's earlier lifetime deadline.
#[derive(Debug)]
pub enum TimerOutcome {
    /// The retransmission timer fires at this time, before the idle deadline.
    Deadline(u64),
    /// The connection's idle deadline, at this time, comes first.
    Lifetime(u64),
}

const fn deadline(time: u128, idle_deadline: u64) -> TimerOutcome {
    if time < idle_deadline as u128 {
        TimerOutcome::Deadline(time as u64)
    } else {
        TimerOutcome::Lifetime(idle_deadline)
    }
}

/// RFC 6298 timer start, restart and stop events.
#[derive(Clone, Copy, Debug)]
pub enum TcpTimerEvent {
    /// A segment with data was sent; a running timer keeps its time
    /// (RFC 6298 5.1).
    DataSent,
    /// An ACK arrived (RFC 6298 5.2, 5.3).
    Acknowledgment {
        /// Whether it acknowledges new data, which restarts the timer.
        new_data: bool,
        /// Whether data is still outstanding; if not, the timer stops.
        outstanding: bool,
    },
    /// The timer expired and starts again from now with the current RTO
    /// (RFC 6298 5.6).
    RestartedAfterExpiry,
}

/// Fixed TCP estimator state. Endpoint uncertainty cannot grow with history.
#[derive(Clone, Copy, Debug)]
pub struct Tcp {
    estimate: Option<Estimate>,
    rto: u128,
    backoffs: u8,
    short_syn_timeout: bool,
}

impl Tcp {
    /// Initialize the configured timer without inventing an RTT observation.
    #[must_use]
    pub const fn new(cfg: &TcpConfig) -> Self {
        Self {
            estimate: None,
            rto: cfg.initial_rto as u128,
            backoffs: 0,
            short_syn_timeout: false,
        }
    }

    #[inline]
    fn measure(cfg: &TcpConfig, state: &mut Self, sample: u64) {
        match &mut state.estimate {
            None => {
                let estimate = first(sample);
                state.rto = timeout(cfg, &estimate);
                state.estimate = Some(estimate);
            }
            Some(estimate) => {
                next(estimate, sample);
                state.rto = timeout(cfg, estimate);
            }
        }
        state.backoffs = 0;
    }

    /// Ignore malformed chronology and ambiguous retransmissions. The
    /// estimator is updated in place.
    #[inline]
    pub fn observe(cfg: &TcpConfig, state: &mut Self, observation: &TcpSample) {
        if !eligible(observation) {
            return;
        }
        Self::measure(
            cfg,
            state,
            observation.acknowledged_at - observation.sent_at,
        );
    }

    /// Back off without wrapping; keep the SYN fallback across intervening ACKs
    /// when the initial RTO is below 3 seconds (RFC 6298 section 5.7).
    #[must_use]
    pub fn expire(cfg: &TcpConfig, mut before: Self, syn: bool) -> Self {
        before.rto = limit_duration(cfg, 2 * before.rto);
        before.backoffs = if before.backoffs < 2 {
            before.backoffs + 1
        } else {
            2
        };
        before.short_syn_timeout |= syn & (cfg.initial_rto < 3000);
        before
    }

    /// Re-initialize RTO to three seconds when data transmission begins after
    /// a short-RTO SYN expiry (RFC 6298 section 5.7).
    #[must_use]
    pub const fn begin_data(mut before: Self) -> Self {
        if before.short_syn_timeout {
            before.rto = 3000;
        }
        before.short_syn_timeout = false;
        before
    }

    /// Optionally forget estimates after multiple backoffs, retaining the timer.
    #[must_use]
    pub const fn clear(mut before: Self, forget: bool) -> Self {
        if !forget {
            return before;
        }
        if before.backoffs < 2 {
            return before;
        }
        before.estimate = None;
        before
    }

    /// The conservative RTO; a value of 2^64 lies beyond the clock horizon.
    #[must_use]
    pub const fn rto(&self) -> u128 {
        self.rto
    }

    /// Upper whole-millisecond estimate for transport consumers.
    #[must_use]
    pub const fn smoothed_rtt(&self) -> Option<u64> {
        match &self.estimate {
            None => None,
            Some(estimate) => Some(estimate.smoothed.upper.div_ceil(SCALE) as u64),
        }
    }

    /// Check time since the actual last transmission, without wrapping.
    #[must_use]
    pub const fn may_retransmit(&self, now: u64, last_transmission: u64) -> bool {
        last_transmission as u128 + self.rto <= now as u128
    }

    /// Schedule the recommended timer or service connection expiry first.
    #[must_use]
    pub fn timer(
        &self,
        running: Option<u64>,
        now: u64,
        idle_deadline: u64,
        event: TcpTimerEvent,
    ) -> Option<TimerOutcome> {
        match event {
            TcpTimerEvent::DataSent => {
                if let Some(time) = running {
                    return Some(deadline(u128::from(time), idle_deadline));
                }
            }
            TcpTimerEvent::Acknowledgment {
                new_data,
                outstanding,
            } => {
                if !outstanding {
                    return None;
                }
                if !new_data {
                    return running.map(|time| deadline(u128::from(time), idle_deadline));
                }
            }
            TcpTimerEvent::RestartedAfterExpiry => (),
        }
        Some(deadline(u128::from(now) + self.rto, idle_deadline))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn observation(sample: u64) -> TcpSample {
        TcpSample {
            sent_at: 0,
            acknowledged_at: sample,
            retransmitted: false,
            timestamp_disambiguated: false,
        }
    }

    #[test]
    fn tcp_preserves_fractional_history() {
        let cfg = TcpConfig::default();
        let mut state = Tcp::new(&cfg);
        for sample in 1000..=1020 {
            Tcp::observe(&cfg, &mut state, &observation(sample));
        }
        assert_eq!(state.rto(), 1049);
        assert!(!state.may_retransmit(1048, 0));
        assert!(state.may_retransmit(1049, 0));
    }

    #[test]
    fn tcp_karn_and_syn_fallback_survive_acknowledgments() {
        let cfg = TcpConfig::default();
        let mut state = Tcp::expire(&cfg, Tcp::new(&cfg), true);
        let mut sample = observation(100);
        sample.retransmitted = true;
        Tcp::observe(&cfg, &mut state, &sample);
        assert_eq!(state.smoothed_rtt(), None);
        assert_eq!(state.rto(), 2000);
        sample.timestamp_disambiguated = true;
        Tcp::observe(&cfg, &mut state, &sample);
        assert_eq!(state.smoothed_rtt(), Some(100));
        assert_eq!(Tcp::begin_data(state).rto(), 3000);
    }

    #[test]
    fn tcp_checks_configuration_and_clock_limits() {
        assert!(TcpConfig::new(0, 1000, 1000, None).is_none());
        assert!(TcpConfig::new(1, 1000, 999, None).is_none());
        assert!(TcpConfig::new(1, 1000, 1000, Some(59999)).is_none());
        assert!(TcpConfig::new(1, 60001, 1000, Some(60000)).is_none());
        let cfg = TcpConfig::new(1, 1000, 1000, None).unwrap();
        let mut state = Tcp::new(&cfg);
        Tcp::observe(&cfg, &mut state, &observation(u64::MAX));
        assert_eq!(state.smoothed_rtt(), Some(u64::MAX));
        assert_eq!(state.rto(), HORIZON);
        assert!(!state.may_retransmit(u64::MAX, 0));
        assert!(matches!(
            state.timer(None, 0, u64::MAX, TcpTimerEvent::DataSent),
            Some(TimerOutcome::Lifetime(u64::MAX))
        ));
    }

    #[test]
    fn tcp_selection_uses_real_eligible_observations() {
        let mut available: Table<TcpSample, (), 2> = Table::new();
        assert!(
            available
                .insert(
                    TcpSample {
                        sent_at: 100,
                        acknowledged_at: 99,
                        retransmitted: false,
                        timestamp_disambiguated: false
                    },
                    ()
                )
                .is_ok()
        );
        assert!(available.insert(observation(50), ()).is_ok());
        assert_eq!(select_tcp(&available), Some(1));
    }
}
