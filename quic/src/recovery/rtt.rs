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

#[cfg(kani)]
mod proofs {
    use super::*;

    /// `UpdateRtt` from any estimate, with any sample: nothing overflows,
    /// min_rtt is the least sample, the first sample is taken whole, and
    /// later the smoothed value moves toward the sample without passing
    /// it or leaving where it was on the other side.
    #[kani::proof]
    fn update_follows_appendix_a() {
        let before = Rtt {
            latest: kani::any(),
            smoothed: kani::any(),
            var: kani::any(),
            min: kani::any(),
            first: kani::any::<bool>().then(|| Time(kani::any())),
        };
        let mut rtt = before;
        let (now, latest, ack_delay): (u64, u64, u64) = (kani::any(), kani::any(), kani::any());
        let max_ack_delay: Option<u64> = kani::any();
        rtt.update(Time(now), latest, ack_delay, max_ack_delay);

        assert!(rtt.latest == latest);
        if before.first.is_none() {
            assert!(rtt.first == Some(Time(now)));
            assert!(rtt.smoothed == latest && rtt.min == latest && rtt.var == latest / 2);
            return;
        }
        assert!(rtt.first == before.first);
        assert!(rtt.min == before.min.min(latest));
        // The adjusted sample is the sample less the acknowledgment
        // delay, when that does not go under min_rtt.
        let delay = match max_ack_delay {
            Some(most) => ack_delay.min(most),
            None => ack_delay,
        };
        let adjusted = if u128::from(latest) >= u128::from(rtt.min) + u128::from(delay) {
            latest - delay
        } else {
            latest
        };
        assert!(
            u128::from(rtt.smoothed)
                == (7 * u128::from(before.smoothed) + u128::from(adjusted)) / 8
        );
        let apart = u128::from(before.smoothed.abs_diff(adjusted));
        assert!(u128::from(rtt.var) == (3 * u128::from(before.var) + apart) / 4);
        assert!(rtt.smoothed >= before.smoothed.min(adjusted));
        assert!(rtt.smoothed <= before.smoothed.max(adjusted));
    }
}
