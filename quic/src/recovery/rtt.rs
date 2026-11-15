//! The round-trip time estimate, RFC 9002 section 5 and `UpdateRtt` in
//! its Appendix A.7. Every duration is in nanoseconds.

use fictionet_core::{Fork, Time};

use super::math::narrow;

/// kInitialRtt: the round-trip time assumed before any sample, 333 ms.
pub const INITIAL_RTT: u64 = 333_000_000;

/// The round-trip time of one path, as RFC 9002 Appendix A.3 names it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub struct Rtt {
    /// latest_rtt: the most recent sample.
    pub latest: u64,
    /// smoothed_rtt.
    pub smoothed: u64,
    /// rttvar.
    pub var: u64,
    /// min_rtt: the least sample, with no acknowledgment delay taken off.
    pub min: u64,
    /// first_rtt_sample: when the first sample was taken, if one was.
    pub first: Option<Time>,
}

impl Rtt {
    /// The estimate before any sample (Appendix A.4).
    pub const fn new() -> Self {
        Rtt {
            latest: 0,
            smoothed: INITIAL_RTT,
            var: INITIAL_RTT / 2,
            min: 0,
            first: None,
        }
    }

    /// `UpdateRtt`: takes the sample `latest`, measured at `now`, from an
    /// acknowledgment that reported `ack_delay`. `max_ack_delay` is given
    /// once the handshake is confirmed, and limits the delay from then on.
    pub fn update(&mut self, now: Time, latest: u64, ack_delay: u64, max_ack_delay: Option<u64>) {
        self.latest = latest;
        if self.first.is_none() {
            self.min = latest;
            self.smoothed = latest;
            self.var = latest / 2;
            self.first = Some(now);
            return;
        }
        self.min = self.min.min(latest);
        let ack_delay = match max_ack_delay {
            Some(most) => ack_delay.min(most),
            None => ack_delay,
        };
        let adjusted = match self.min.checked_add(ack_delay) {
            Some(floor) if latest >= floor => latest - ack_delay,
            _ => latest,
        };
        self.var = blend(self.var, 3, self.smoothed.abs_diff(adjusted), 4);
        self.smoothed = blend(self.smoothed, 7, adjusted, 8);
    }
}

impl Default for Rtt {
    fn default() -> Self {
        Rtt::new()
    }
}

/// `(old * weight + new) / parts`, for `weight < parts`. The result lies
/// between `old` and `new`, so it fits.
fn blend(old: u64, weight: u8, new: u64, parts: u8) -> u64 {
    let sum = u128::from(old) * u128::from(weight) + u128::from(new);
    sum.checked_div(u128::from(parts)).map_or(old, narrow)
}
