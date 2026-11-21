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

#[derive(Clone, Copy)]
struct Interval {
    lower: u128,
    upper: u128,
}

#[derive(Clone, Copy)]
struct Estimate {
    smoothed: Interval,
    variation: Interval,
}

const fn first(sample: u64) -> Estimate {
    let value = sample as u128 * SCALE;
    Estimate {
        smoothed: Interval {
            lower: value,
            upper: value,
        },
        variation: Interval {
            lower: value / 2,
            upper: value / 2,
        },
    }
}

/// One RFC 6298 section 2.3 update of `estimate` by `sample`, in place.
/// Every endpoint and the scaled sample are at most `(2^64 - 1) * SCALE`
/// (the proofs' `Bounded`), below 2^80, so no product or sum here comes
/// near 2^128.
fn next(estimate: &mut Estimate, sample: u64) {
    let value = u128::from(sample) * SCALE;
    let smoothed = estimate.smoothed;
    let lower = maximum(
        subtract(smoothed.lower, value),
        subtract(value, smoothed.upper),
    );
    let upper = maximum(
        subtract(smoothed.upper, value),
        subtract(value, smoothed.lower),
    );
    estimate.smoothed.lower = plus(times(7, smoothed.lower), value) / 8;
    estimate.smoothed.upper = plus(times(7, smoothed.upper), value).div_ceil(8);
    estimate.variation.lower = plus(times(3, estimate.variation.lower), lower) / 4;
    estimate.variation.upper = plus(times(3, estimate.variation.upper), upper).div_ceil(4);
}

/// Checked RFC 6298 timer settings, in milliseconds.
#[derive(Clone, Copy)]
pub struct TcpConfig {
    granularity: u64,
    initial_rto: u64,
    minimum: u64,
    maximum: Option<u64>,
}

impl TcpConfig {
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
}

impl Default for TcpConfig {
    fn default() -> Self {
        Self {
            granularity: 1,
            initial_rto: 1000,
            minimum: 1000,
            maximum: Some(60000),
        }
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
fn timeout(cfg: &TcpConfig, estimate: &Estimate) -> u128 {
    let variation = maximum(
        times(u128::from(cfg.granularity), SCALE),
        times(4, estimate.variation.upper),
    );
    let duration = plus(estimate.smoothed.upper, variation).div_ceil(SCALE);
    limit_duration(cfg, duration)
}

/// An actual transmission and acknowledgment, including Karn disambiguation.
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
#[derive(Clone, Copy)]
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
#[derive(Clone, Copy)]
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

    fn measure(cfg: &TcpConfig, state: &mut Self, sample: u64) {
        let estimate = match state.estimate {
            None => first(sample),
            Some(mut old) => {
                next(&mut old, sample);
                old
            }
        };
        state.rto = timeout(cfg, &estimate);
        state.estimate = Some(estimate);
        state.backoffs = 0;
    }

    /// Ignore malformed chronology and ambiguous retransmissions. The
    /// estimator is updated in place.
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

    /// Back off without wrapping; keep the SYN fallback across intervening ACKs.
    #[must_use]
    pub fn expire(cfg: &TcpConfig, mut before: Self, syn: bool) -> Self {
        before.rto = limit_duration(cfg, 2 * before.rto);
        before.backoffs = if before.backoffs < 2 {
            before.backoffs + 1
        } else {
            2
        };
        before.short_syn_timeout |= syn;
        before
    }

    /// Apply the conservative three-second SYN fallback when data starts.
    #[must_use]
    pub const fn begin_data(mut before: Self) -> Self {
        if before.short_syn_timeout {
            before.rto = maximum(3000, before.rto);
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
