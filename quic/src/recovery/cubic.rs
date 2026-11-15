//! CUBIC, RFC 9438, on the events of RFC 9002 Appendix B.
//!
//! Windows are in bytes and the curve's time is in milliseconds. A
//! fraction of a byte that an acknowledgment earns is carried to the next
//! one, so small acknowledgments are not rounded away.

use fictionet_core::{Fork, Time};

use super::control::{Controller, Flight, Flown, LEAST_DATAGRAM, initial_window, minimum_window};
use super::math::{after, cbrt, narrow, since};

/// Nanoseconds in a millisecond.
const MILLI: u64 = 1_000_000;

/// The CUBIC congestion controller.
///
/// C is 0.4 and beta is 0.7, with fast convergence (RFC 9438 section 4.7).
/// Slow start is Reno's. A congestion event is dated by packet send time,
/// as RFC 9002 Appendix B.6 does, so one round of losses is one event.
#[derive(Clone, Debug, PartialEq, Eq, Fork)]
pub struct Cubic {
    /// SMSS: max_datagram_size.
    datagram: u64,
    /// cwnd.
    window: u64,
    /// ssthresh. `None` is infinite.
    threshold: Option<u64>,
    /// congestion_recovery_start_time.
    recovery: Option<Time>,
    /// W_max. Zero when no congestion event has set it.
    w_max: u64,
    /// cwnd_prior: the window when ssthresh was last set.
    prior: u64,
    /// The congestion avoidance stage under way.
    epoch: Option<Epoch>,
    /// When the sender became limited by its application, while it still
    /// is. The curve's clock does not run meanwhile.
    idle: Option<Time>,
}

/// One congestion avoidance stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
struct Epoch {
    /// t_epoch.
    start: Time,
    /// K, in milliseconds.
    k: u64,
    /// The window the curve passes through at K: W_max, or the window at
    /// the start of the stage when that is higher.
    origin: u64,
    /// W_est.
    est: u64,
    /// What is left over from growing W_est, in the units of its divisor.
    est_left: u64,
    /// What is left over from growing the window.
    left: u64,
}

impl Cubic {
    /// A controller for datagrams of up to `datagram` bytes, which is
    /// taken as 1200 when it is less.
    pub fn new(datagram: u16) -> Self {
        let datagram = u64::from(datagram.max(LEAST_DATAGRAM));
        Cubic {
            datagram,
            window: initial_window(datagram),
            threshold: None,
            recovery: None,
            w_max: 0,
            prior: 0,
            epoch: None,
            idle: None,
        }
    }

    /// ssthresh, when a congestion event has set it.
    pub fn threshold(&self) -> Option<u64> {
        self.threshold
    }

    /// W_max: the window just before the last reduction, lowered by fast
    /// convergence. Zero before any.
    pub fn w_max(&self) -> u64 {
        self.w_max
    }

    fn recovering(&self, sent: Time) -> bool {
        self.recovery.is_some_and(|start| sent <= start)
    }

    /// Starts a congestion avoidance stage (RFC 9438 Figure 2). With no
    /// W_max above the window, K is zero and the curve starts at the
    /// window (sections 4.8 and 4.10).
    fn begin(&self, now: Time) -> Epoch {
        let (k, origin) = if self.w_max > self.window {
            // K^3 = (W_max - cwnd_epoch) / C, with windows in datagrams and
            // K in seconds. In bytes and milliseconds, with C = 4/10:
            // K^3 = (W_max - cwnd_epoch) * 10^9 * 10 / (4 * datagram).
            let cube = u128::from(self.w_max - self.window) * 10_000_000_000
                / u128::from(self.datagram.saturating_mul(4).max(1));
            (cbrt(cube), self.w_max)
        } else {
            (0, self.window)
        };
        Epoch {
            start: now,
            k,
            origin,
            est: self.window,
            est_left: 0,
            left: 0,
        }
    }

    /// W_cubic at `millis` into the stage (RFC 9438 Figure 1), in bytes.
    fn curve(&self, epoch: &Epoch, millis: u64) -> u64 {
        let apart = u128::from(millis.abs_diff(epoch.k));
        let cube = apart.saturating_mul(apart).saturating_mul(apart);
        // C * datagram * (t - K)^3, with t - K in milliseconds.
        let rise = narrow(
            cube.saturating_mul(u128::from(self.datagram.saturating_mul(4))) / 10_000_000_000,
        );
        if millis >= epoch.k {
            epoch.origin.saturating_add(rise)
        } else {
            epoch.origin.saturating_sub(rise)
        }
    }
}

impl Controller for Cubic {
    type Mark = ();

    fn sent(&mut self, _now: Time, _bytes: u64, _flight: &Flight) {}

    fn acked(&mut self, now: Time, packet: &Flown<()>, flight: &Flight) {
        if flight.limited {
            self.idle = self.idle.or(Some(now));
            return;
        }
        if let Some(idle) = self.idle.take()
            && let Some(epoch) = &mut self.epoch
        {
            epoch.start = after(epoch.start, since(now, idle));
        }
        if self.recovering(packet.sent) {
            return;
        }
        if self
            .threshold
            .is_none_or(|threshold| self.window < threshold)
        {
            // Slow start.
            self.window = self.window.saturating_add(packet.bytes);
            return;
        }
        let mut epoch = match self.epoch {
            Some(epoch) => epoch,
            None => self.begin(now),
        };
        let elapsed = since(now, epoch.start);
        let cubic = self.curve(&epoch, elapsed / MILLI);
        // The window to reach one round trip from now, held between the
        // window and one and a half times it.
        let target = self
            .curve(&epoch, elapsed.saturating_add(flight.rtt.smoothed) / MILLI)
            .min(self.window.saturating_add(self.window / 2))
            .max(self.window);

        // W_est grows by alpha * datagram * bytes / cwnd (Figure 4).
        // alpha is 3 * (1 - beta) / (1 + beta) = 9/17 until W_est reaches
        // cwnd_prior, and 1 from then on.
        let (times, parts) = if epoch.est >= self.prior {
            (1, 1)
        } else {
            (9, 17)
        };
        let earned = u128::from(self.datagram)
            .saturating_mul(u128::from(packet.bytes))
            .saturating_mul(times)
            .saturating_add(u128::from(epoch.est_left));
        let per = u128::from(self.window).saturating_mul(parts).max(1);
        epoch.est = epoch.est.saturating_add(narrow(earned / per));
        epoch.est_left = narrow(earned % per);
        if epoch.est >= self.prior && parts != 1 {
            epoch.est_left = 0;
        }

        if cubic < epoch.est {
            // The Reno-friendly region.
            self.window = self.window.max(epoch.est);
        } else {
            // The concave and convex regions: (target - cwnd) / cwnd
            // datagrams for each datagram acknowledged.
            let earned = u128::from(target.saturating_sub(self.window))
                .saturating_mul(u128::from(packet.bytes))
                .saturating_add(u128::from(epoch.left));
            let per = u128::from(self.window).max(1);
            self.window = self.window.saturating_add(narrow(earned / per));
            epoch.left = narrow(earned % per);
        }
        self.epoch = Some(epoch);
    }

    fn lost(&mut self, _now: Time, _packet: &Flown<()>, _flight: &Flight) {}

    fn congestion(&mut self, now: Time, sent: Time, _flight: &Flight) {
        if self.recovering(sent) {
            return;
        }
        self.recovery = Some(now);
        // Fast convergence: a window that fell short of the last W_max
        // lowers it further, by (1 + beta) / 2.
        self.w_max = if self.window < self.w_max {
            narrow(u128::from(self.window) * 17 / 20)
        } else {
            self.window
        };
        self.prior = self.window;
        // Multiplicative decrease by beta (Figure 5), not below QUIC's
        // minimum window.
        let threshold = narrow(u128::from(self.window) * 7 / 10).max(minimum_window(self.datagram));
        self.threshold = Some(threshold);
        self.window = threshold;
        self.epoch = None;
        self.idle = None;
    }

    fn persistent(&mut self, _now: Time, _flight: &Flight) {
        // As a timeout (section 4.8): the next stage starts its curve at
        // the window it begins with.
        self.window = minimum_window(self.datagram);
        self.recovery = None;
        self.w_max = 0;
        self.epoch = None;
        self.idle = None;
    }

    fn ack_end(&mut self, _now: Time, _flight: &Flight) {}

    fn window(&self) -> u64 {
        self.window
    }

    fn pace(&self) -> Option<u64> {
        None
    }
}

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
            rtt: Rtt {
                smoothed: kani::any(),
                ..Rtt::new()
            },
            sample: None,
        }
    }

    /// A state, whichever it is, with a window of at least
    /// kMinimumWindow.
    fn any_cubic() -> Cubic {
        let mut cubic = Cubic::new(kani::any());
        cubic.window = minimum_window(cubic.datagram).saturating_add(kani::any());
        cubic.threshold = kani::any();
        cubic.recovery = kani::any::<bool>().then(any_time);
        cubic.w_max = kani::any();
        cubic.prior = kani::any();
        cubic.epoch = kani::any::<bool>().then(|| Epoch {
            start: any_time(),
            k: kani::any(),
            origin: kani::any(),
            est: kani::any(),
            est_left: kani::any(),
            left: kani::any(),
        });
        cubic.idle = kani::any::<bool>().then(any_time);
        cubic
    }

    /// RFC 9438 sections 4.6 and 4.7, on the event of RFC 9002 B.6:
    /// nothing for a packet sent before the recovery period began.
    /// Otherwise the window is multiplied by beta, 7/10, and not taken
    /// under kMinimumWindow, ssthresh is the new window, and W_max is the
    /// old window, or 17/20 of it when it was short of the last W_max.
    /// A window above the minimum always comes down.
    #[kani::proof]
    fn congestion_cuts_by_beta() {
        let before = any_cubic();
        let mut cubic = before.clone();
        let (now, sent) = (any_time(), any_time());
        cubic.congestion(now, sent, &any_flight());

        let in_recovery = match before.recovery {
            Some(start) => sent.0 <= start.0,
            None => false,
        };
        if in_recovery {
            assert!(cubic == before);
            return;
        }
        let minimum = 2 * before.datagram;
        let window = u128::from(before.window);
        assert!(cubic.recovery == Some(now));
        assert!(u128::from(cubic.window) == (window * 7 / 10).max(u128::from(minimum)));
        assert!(cubic.threshold == Some(cubic.window));
        assert!(cubic.prior == before.window);
        if before.window < before.w_max {
            assert!(u128::from(cubic.w_max) == window * 17 / 20);
        } else {
            assert!(cubic.w_max == before.window);
        }
        if before.window > minimum {
            assert!(cubic.window < before.window);
        }
        assert!(cubic.epoch.is_none());
    }

    /// Persistent congestion sets the window to kMinimumWindow.
    #[kani::proof]
    fn persistent_collapses_the_window() {
        let before = any_cubic();
        let mut cubic = before.clone();
        cubic.persistent(any_time(), &any_flight());
        assert!(cubic.window == 2 * before.datagram);
        assert!(cubic.recovery.is_none());
    }

    /// An acknowledgment never lowers the window, from any state and for
    /// any packet, and changes nothing but the idle mark while the sender
    /// is limited. Nothing overflows.
    #[kani::proof]
    #[kani::unwind(44)]
    fn an_acknowledgment_never_lowers_the_window() {
        let before = any_cubic();
        let mut cubic = before.clone();
        let packet = Flown {
            sent: any_time(),
            bytes: u64::from(kani::any::<u16>()),
            mark: (),
        };
        let flight = any_flight();
        cubic.acked(any_time(), &packet, &flight);
        assert!(cubic.window >= before.window);
        assert!(cubic.threshold == before.threshold);
        assert!(cubic.recovery == before.recovery);
        if flight.limited {
            assert!(cubic.window == before.window);
            assert!(cubic.epoch == before.epoch);
        }
    }
}
