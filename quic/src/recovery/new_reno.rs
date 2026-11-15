//! NewReno, as RFC 9002 Appendix B writes it.

use fictionet_core::{Fork, Time};

use super::control::{Controller, Flight, Flown, LEAST_DATAGRAM, initial_window, minimum_window};

/// The NewReno congestion controller of RFC 9002 section 7.
#[derive(Clone, Debug, PartialEq, Eq, Fork)]
pub struct NewReno {
    /// max_datagram_size.
    datagram: u64,
    /// congestion_window.
    window: u64,
    /// ssthresh. `None` is infinite.
    threshold: Option<u64>,
    /// congestion_recovery_start_time. `None` before any recovery period.
    recovery: Option<Time>,
}

impl NewReno {
    /// A controller for datagrams of up to `datagram` bytes, which is
    /// taken as 1200 when it is less.
    pub fn new(datagram: u16) -> Self {
        let datagram = u64::from(datagram.max(LEAST_DATAGRAM));
        NewReno {
            datagram,
            window: initial_window(datagram),
            threshold: None,
            recovery: None,
        }
    }

    /// ssthresh, when a congestion event has set it.
    pub fn threshold(&self) -> Option<u64> {
        self.threshold
    }

    /// `InCongestionRecovery`: true for a packet sent no later than the
    /// start of the recovery period.
    fn recovering(&self, sent: Time) -> bool {
        self.recovery.is_some_and(|start| sent <= start)
    }
}

impl Controller for NewReno {
    type Mark = ();

    fn sent(&mut self, _now: Time, _bytes: u64, _flight: &Flight) {}

    fn acked(&mut self, _now: Time, packet: &Flown<()>, flight: &Flight) {
        if flight.limited || self.recovering(packet.sent) {
            return;
        }
        let grow = match self.threshold {
            // Congestion avoidance.
            Some(threshold) if self.window >= threshold => self
                .datagram
                .saturating_mul(packet.bytes)
                .checked_div(self.window),
            // Slow start.
            _ => Some(packet.bytes),
        };
        if let Some(grow) = grow {
            self.window = self.window.saturating_add(grow);
        }
    }

    fn lost(&mut self, _now: Time, _packet: &Flown<()>, _flight: &Flight) {}

    fn congestion(&mut self, now: Time, sent: Time, _flight: &Flight) {
        if self.recovering(sent) {
            return;
        }
        self.recovery = Some(now);
        // kLossReductionFactor is one half.
        let threshold = self.window / 2;
        self.threshold = Some(threshold);
        self.window = threshold.max(minimum_window(self.datagram));
    }

    fn persistent(&mut self, _now: Time, _flight: &Flight) {
        self.window = minimum_window(self.datagram);
        self.recovery = None;
    }

    fn ack_end(&mut self, _now: Time, _flight: &Flight) {}

    fn window(&self) -> u64 {
        self.window
    }

    fn pace(&self) -> Option<u64> {
        None
    }
}

/// Each event does what RFC 9002 Appendix B says, from any state with a
/// window of at least kMinimumWindow, for any packet and any time.
#[cfg(kani)]
mod proofs {
    use super::*;
    use crate::recovery::rtt::Rtt;

    fn any_time() -> Time {
        Time(kani::any())
    }

    fn any_flight() -> Flight {
        Flight {
            in_flight: kani::any(),
            limited: kani::any(),
            rtt: Rtt::new(),
            sample: None,
        }
    }

    fn any_reno() -> NewReno {
        let mut reno = NewReno::new(kani::any());
        reno.window = minimum_window(reno.datagram).saturating_add(kani::any());
        reno.threshold = kani::any();
        reno.recovery = kani::any::<bool>().then(any_time);
        reno
    }

    /// B.5: nothing while limited or in recovery, the packet's bytes in
    /// slow start, and max_datagram_size * bytes / window in congestion
    /// avoidance.
    #[kani::proof]
    fn acked_follows_appendix_b() {
        let before = any_reno();
        let mut reno = before.clone();
        let packet = Flown {
            sent: any_time(),
            bytes: u64::from(kani::any::<u16>()),
            mark: (),
        };
        let flight = any_flight();
        reno.acked(any_time(), &packet, &flight);

        let in_recovery = match before.recovery {
            Some(start) => packet.sent.0 <= start.0,
            None => false,
        };
        let slow_start = match before.threshold {
            Some(threshold) => before.window < threshold,
            None => true,
        };
        let grown = u128::from(reno.window) - u128::from(before.window);
        if flight.limited || in_recovery {
            assert!(grown == 0);
        } else if slow_start {
            assert!(reno.window == before.window.saturating_add(packet.bytes));
        } else if reno.window != u64::MAX {
            // The quotient of max_datagram_size * bytes by the window,
            // rounded down.
            let product = u128::from(before.datagram) * u128::from(packet.bytes);
            let window = u128::from(before.window);
            assert!(grown * window <= product);
            assert!(product - grown * window < window);
        }
        assert!(reno.threshold == before.threshold);
        assert!(reno.recovery == before.recovery);
    }

    /// B.6: nothing for a packet sent before the recovery period began.
    /// Otherwise the period begins now, ssthresh is half the window, and
    /// the window is ssthresh or kMinimumWindow. A window above the
    /// minimum always comes down: it is never left unchanged on a loss.
    #[kani::proof]
    fn congestion_follows_appendix_b() {
        let before = any_reno();
        let mut reno = before.clone();
        let (now, sent) = (any_time(), any_time());
        reno.congestion(now, sent, &any_flight());

        let minimum = 2 * before.datagram;
        let in_recovery = match before.recovery {
            Some(start) => sent.0 <= start.0,
            None => false,
        };
        if in_recovery {
            assert!(reno == before);
        } else {
            assert!(reno.recovery == Some(now));
            assert!(reno.threshold == Some(before.window / 2));
            assert!(reno.window == (before.window / 2).max(minimum));
            assert!(reno.window >= minimum);
            if before.window > minimum {
                assert!(reno.window < before.window);
            }
        }
    }

    /// B.8: persistent congestion sets the window to kMinimumWindow and
    /// ends the recovery period.
    #[kani::proof]
    fn persistent_follows_appendix_b() {
        let before = any_reno();
        let mut reno = before.clone();
        reno.persistent(any_time(), &any_flight());
        assert!(reno.window == 2 * before.datagram);
        assert!(reno.recovery.is_none());
        assert!(reno.threshold == before.threshold);
    }
}
