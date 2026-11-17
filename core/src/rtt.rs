//! Millisecond RTT estimation with conservative fixed precision and explicit lifetime.

use crate::{Matches, Table};

pub mod quic;

const SCALE: u128 = 65536;
const HORIZON: u128 = 18446744073709551616;

fn minimum(a: u128, b: u128) -> u128 {
    if a < b { a } else { b }
}

fn maximum(a: u128, b: u128) -> u128 {
    if a < b { b } else { a }
}

fn subtract(a: u128, b: u128) -> u128 {
    if a < b { 0 } else { a - b }
}

struct Interval {
    lower: u128,
    upper: u128,
}

struct Estimate {
    smoothed: Interval,
    variation: Interval,
}

fn first(sample: u64) -> Estimate {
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

fn next(before: Estimate, sample: u64) -> Estimate {
    let value = sample as u128 * SCALE;
    let lower = maximum(
        subtract(before.smoothed.lower, value),
        subtract(value, before.smoothed.upper),
    );
    let upper = maximum(
        subtract(before.smoothed.upper, value),
        subtract(value, before.smoothed.lower),
    );
    Estimate {
        smoothed: Interval {
            lower: (7 * before.smoothed.lower + value) / 8,
            upper: (7 * before.smoothed.upper + value + 7) / 8,
        },
        variation: Interval {
            lower: (3 * before.variation.lower + lower) / 4,
            upper: (3 * before.variation.upper + upper + 3) / 4,
        },
    }
}

/// Checked RFC 6298 timer settings, in milliseconds.
pub struct TcpConfig {
    granularity: u64,
    initial_rto: u64,
    minimum: u64,
    maximum: Option<u64>,
}

impl TcpConfig {
    /// Reject settings that defeat the RFC's recommended floor or ceiling rules.
    pub fn new(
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
    let floor = maximum(cfg.minimum as u128, duration);
    let bounded = match cfg.maximum {
        None => floor,
        Some(cap) => minimum(cap as u128, floor),
    };
    minimum(HORIZON, bounded)
}

fn timeout(cfg: &TcpConfig, estimate: &Estimate) -> u128 {
    let variation = maximum(
        cfg.granularity as u128 * SCALE,
        4 * estimate.variation.upper,
    );
    let duration = (estimate.smoothed.upper + variation + SCALE - 1) / SCALE;
    limit_duration(cfg, duration)
}

/// An actual transmission and acknowledgment, including Karn disambiguation.
pub struct TcpSample {
    pub sent_at: u64,
    pub acknowledged_at: u64,
    pub retransmitted: bool,
    pub timestamp_disambiguated: bool,
}

fn eligible(observation: &TcpSample) -> bool {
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
pub fn select_tcp<const N: usize>(available: &Table<TcpSample, (), N>) -> Option<usize> {
    available.find(&Eligible)
}

/// A retransmission deadline or the connection's earlier lifetime deadline.
pub enum TimerOutcome {
    Deadline(u64),
    Lifetime(u64),
}

fn deadline(time: u128, idle_deadline: u64) -> TimerOutcome {
    if time < idle_deadline as u128 {
        TimerOutcome::Deadline(time as u64)
    } else {
        TimerOutcome::Lifetime(idle_deadline)
    }
}

/// RFC 6298 timer start, restart and stop events.
pub enum TcpTimerEvent {
    DataSent,
    Acknowledgment { new_data: bool, outstanding: bool },
    RestartedAfterExpiry,
}

/// Fixed TCP estimator state. Endpoint uncertainty cannot grow with history.
pub struct Tcp {
    estimate: Option<Estimate>,
    rto: u128,
    backoffs: u8,
    short_syn_timeout: bool,
}

impl Tcp {
    /// Initialize the configured timer without inventing an RTT observation.
    pub fn new(cfg: &TcpConfig) -> Self {
        Self {
            estimate: None,
            rto: cfg.initial_rto as u128,
            backoffs: 0,
            short_syn_timeout: false,
        }
    }

    fn measure(cfg: &TcpConfig, mut before: Self, sample: u64) -> Self {
        let estimate = match before.estimate {
            None => first(sample),
            Some(old) => next(old, sample),
        };
        before.rto = timeout(cfg, &estimate);
        before.estimate = Some(estimate);
        before.backoffs = 0;
        before
    }

    /// Ignore malformed chronology and ambiguous retransmissions.
    pub fn observe(cfg: &TcpConfig, before: Self, observation: &TcpSample) -> Self {
        if !eligible(observation) {
            return before;
        }
        Self::measure(
            cfg,
            before,
            observation.acknowledged_at - observation.sent_at,
        )
    }

    /// Back off without wrapping; keep the SYN fallback across intervening ACKs.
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
    pub fn begin_data(mut before: Self) -> Self {
        if before.short_syn_timeout {
            before.rto = maximum(3000, before.rto);
        }
        before.short_syn_timeout = false;
        before
    }

    /// Optionally forget estimates after multiple backoffs, retaining the timer.
    pub fn clear(mut before: Self, forget: bool) -> Self {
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
    pub fn rto(&self) -> u128 {
        self.rto
    }

    /// Upper whole-millisecond estimate for transport consumers.
    pub fn smoothed_rtt(&self) -> Option<u64> {
        match &self.estimate {
            None => None,
            Some(estimate) => Some(((estimate.smoothed.upper + SCALE - 1) / SCALE) as u64),
        }
    }

    /// Check time since the actual last transmission, without wrapping.
    pub fn may_retransmit(&self, now: u64, last_transmission: u64) -> bool {
        last_transmission as u128 + self.rto <= now as u128
    }

    /// Schedule the recommended timer or service connection expiry first.
    pub fn timer(
        &self,
        running: Option<u64>,
        now: u64,
        idle_deadline: u64,
        event: TcpTimerEvent,
    ) -> Option<TimerOutcome> {
        match event {
            TcpTimerEvent::DataSent => match running {
                Some(time) => return Some(deadline(time as u128, idle_deadline)),
                None => (),
            },
            TcpTimerEvent::Acknowledgment {
                new_data,
                outstanding,
            } => {
                if !outstanding {
                    return None;
                }
                if !new_data {
                    return match running {
                        None => None,
                        Some(time) => Some(deadline(time as u128, idle_deadline)),
                    };
                }
            }
            TcpTimerEvent::RestartedAfterExpiry => (),
        }
        Some(deadline(now as u128 + self.rto, idle_deadline))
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
            state = Tcp::observe(&cfg, state, &observation(sample));
        }
        assert_eq!(state.rto(), 1049);
        assert!(!state.may_retransmit(1048, 0));
        assert!(state.may_retransmit(1049, 0));
    }

    #[test]
    fn tcp_karn_and_syn_fallback_survive_acknowledgments() {
        let cfg = TcpConfig::default();
        let state = Tcp::expire(&cfg, Tcp::new(&cfg), true);
        let mut sample = observation(100);
        sample.retransmitted = true;
        let state = Tcp::observe(&cfg, state, &sample);
        assert_eq!(state.smoothed_rtt(), None);
        assert_eq!(state.rto(), 2000);
        sample.timestamp_disambiguated = true;
        let state = Tcp::observe(&cfg, state, &sample);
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
        let state = Tcp::observe(&cfg, Tcp::new(&cfg), &observation(u64::MAX));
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
