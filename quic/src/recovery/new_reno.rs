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
