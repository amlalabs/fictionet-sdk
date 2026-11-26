//! Keep-alives (RFC 9293 section 3.8.4, RFC 1122 section 4.2.3.6) and the
//! user timeout (RFC 9293 section 3.9.1.1): the row's idle timer.
//!
//! A keep-alive is `<SEQ=SND.NXT-1><ACK=RCV.NXT><CTL=ACK>` with no data
//! (SHLD-12). It goes only with keep-alives on (MUST-24, off by default,
//! MUST-25), with nothing outstanding and no segment heard for an interval
//! (MUST-26), the interval the user's (MUST-27). An unanswered keep-alive
//! never closes the connection by itself (MUST-29).
//!
//! The user timeout runs while something is outstanding, from no earlier
//! than the first transmission of the oldest octet outstanding: "If data is
//! not successfully delivered to the destination within the timeout period,
//! the TCP endpoint will abort the connection". It does not end the
//! connection while the peer answers zero-window probes (MUST-37). With
//! keep-alives on and nothing outstanding, it ends a connection that
//! answered none of two keep-alives or more within the timeout of when it
//! was last heard. The connection is deleted
//! (`TcpProtoSpec.CloseCause.timeout`); the reset of section 3.10.5 is
//! ABORT's, which the timeout is not.
//!
//! With neither on, as by default, a row keeps none of this: each hook
//! returns after one test. Turning either on starts from the row's clock,
//! which is no earlier than the last segment heard or sent.

use crate::assemble::Run;
use crate::conn::{Answered, Conn, Idle, KeepAlive, State};
use crate::output::Plan;
use crate::seq::{FAR, max64, min64, reached};

/// Maximum finite keep-alive or user-timeout interval in milliseconds
/// (`u64::MAX / 4`), so `now + ms` never saturates to `FAR` while
/// `now < u64::MAX / 2`.
pub const MAX_IDLE_MS: u64 = FAR / 4;

/// Clamps a configured idle timeout to `[1, MAX_IDLE_MS]`, leaving `FAR`
/// unchanged for disabled.
const fn clamp_idle_ms(ms: u64) -> u64 {
    if ms == FAR {
        FAR
    } else if ms == 0 {
        1
    } else if ms > MAX_IDLE_MS {
        MAX_IDLE_MS
    } else {
        ms
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, E: AsRef<[Run]> + AsMut<[Run]>> Conn<B, E> {
    /// Whether keep-alives or the user timeout are on.
    #[inline]
    #[must_use]
    pub const fn idle_on(&self) -> bool {
        let idle = self.idle;
        matches!(idle, Idle::On)
    }

    /// `idle` from the two settings.
    const fn settle_idle(&mut self) {
        self.idle = if (self.keep_alive_ms & self.user_timeout_ms) == FAR {
            Idle::Off
        } else {
            Idle::On
        };
    }

    /// A new connection at `self.now`: heard now, no keep-alive sent,
    /// nothing outstanding.
    pub(crate) const fn start_idle(&mut self) {
        let now = self.now;
        self.last_heard = now;
        self.keep_alive_from = now;
        self.probes_unanswered = 0;
        self.keep_alive_owed = KeepAlive::No;
        self.probe_answered = Answered::No;
        self.outstanding_since = now;
        self.arm_idle();
    }

    /// A segment arrived for the row at `now`.
    #[inline]
    pub const fn heard(&mut self, now: u64) {
        if !self.idle_on() {
            return;
        }
        self.last_heard = now;
        self.probes_unanswered = 0;
        self.keep_alive_owed = KeepAlive::No;
        self.keep_alive_from = now;
        self.arm_idle();
    }

    /// The idle timer from the keep-alive and user timeout deadlines,
    /// worked out from the fields.
    #[cold]
    #[inline(never)]
    pub(crate) const fn arm_idle(&mut self) {
        let eligible = matches!(
            self.state,
            State::Established | State::CloseWait | State::FinWait2
        );
        let keep_alive =
            if (self.keep_alive_ms == FAR) | !eligible | (self.send.max != self.send.una) {
                FAR
            } else {
                let by_idle = self.keep_alive_from.saturating_add(self.keep_alive_ms);
                if self.probes_unanswered > 0 {
                    max64(by_idle, self.keep_alive_from.saturating_add(self.rto_ms()))
                } else {
                    by_idle
                }
            };
        let owed = self.keep_alive_owed;
        self.keep_alive_at = if matches!(owed, KeepAlive::Owed) {
            FAR
        } else {
            keep_alive
        };
        self.user_timeout_at = self.user_timeout_deadline();
        self.timers.idle = min64(self.keep_alive_at, self.user_timeout_at);
        self.timers.settle();
    }

    /// When the user timeout expires, from the fields.
    const fn user_timeout_deadline(&self) -> u64 {
        if self.user_timeout_ms == FAR {
            return FAR;
        }
        let st = self.state;
        if matches!(st, State::Closed | State::Listen | State::TimeWait) {
            return FAR;
        }
        let synchronized = self.send.una > self.send.iss;
        let answered = self.probe_answered;
        if (self.send.window == 0) & matches!(answered, Answered::Yes) & synchronized {
            return FAR;
        }
        if self.send.max > self.send.una {
            return self.outstanding_since.saturating_add(self.user_timeout_ms);
        }
        if (self.keep_alive_ms != FAR) & (self.probes_unanswered >= 2) {
            let by_idle = self.last_heard.saturating_add(self.user_timeout_ms);
            let by_rto = self.keep_alive_from.saturating_add(self.rto_ms());
            return max64(by_idle, by_rto);
        }
        FAR
    }

    /// Starts keeping the idle state, when neither timer was on before.
    const fn start_keeping(&mut self) {
        if self.idle_on() {
            return;
        }
        let now = self.now;
        self.last_heard = now;
        self.keep_alive_from = now;
        self.probes_unanswered = 0;
        self.keep_alive_owed = KeepAlive::No;
        self.outstanding_since = if self.send.max > self.send.una {
            self.retrans.una_since
        } else {
            now
        };
    }

    /// Sets the keep-alive interval to `interval_ms`, `FAR` for off.
    /// Finite values are clamped to `[1, MAX_IDLE_MS]` so armed deadlines
    /// always lie strictly in the future and below `FAR`.
    pub const fn set_keep_alive(&mut self, interval_ms: u64) {
        self.start_keeping();
        let was_off = self.keep_alive_ms == FAR;
        if was_off {
            self.keep_alive_from = self.now;
        }
        if was_off || interval_ms == FAR {
            self.probes_unanswered = 0;
        }
        self.keep_alive_ms = clamp_idle_ms(interval_ms);
        self.keep_alive_owed = KeepAlive::No;
        if !matches!(self.state, State::Closed) {
            self.owes = true;
        }
        self.settle_idle();
        self.arm_idle();
    }

    /// Sets the user timeout to `timeout_ms`, `FAR` for none.
    /// Finite values are clamped to `[1, MAX_IDLE_MS]` so armed deadlines
    /// always lie strictly in the future and below `FAR`.
    pub const fn set_user_timeout(&mut self, timeout_ms: u64) {
        self.start_keeping();
        if self.user_timeout_ms == FAR {
            self.outstanding_since = if self.send.max > self.send.una {
                self.retrans.una_since
            } else {
                self.now
            };
            self.last_heard = self.now;
        }
        self.user_timeout_ms = clamp_idle_ms(timeout_ms);
        if !matches!(self.state, State::Closed) {
            self.owes = true;
        }
        self.settle_idle();
        self.arm_idle();
    }

    /// The planned segment `plan` is going at `now`, with keep-alives or
    /// the user timeout on: before the row's variables move.
    #[cold]
    #[inline(never)]
    pub(crate) const fn idle_sent(&mut self, plan: &Plan, now: u64) {
        let keep_alive =
            (plan.seq < self.send.next) & (plan.text == 0) & (plan.flags & crate::arrive::FIN == 0);
        if keep_alive {
            // A keep-alive (SND.NXT-1).
            self.keep_alive_owed = KeepAlive::No;
            self.probes_unanswered = self.probes_unanswered.saturating_add(1);
            self.keep_alive_from = now;
        }
        let flags = plan.flags & (crate::arrive::SYN | crate::arrive::FIN);
        let occupies = (plan.text > 0) | (flags != 0);
        if occupies & (self.send.max == self.send.una) {
            self.outstanding_since = now;
        }
    }

    /// A processed acknowledgment arrived while the peer's window was or
    /// became zero (RFC 9293 section 3.8.6.1, MUST-37): restarts the stall
    /// (`una_since`, with its R1 advice), resets the zero-window probe stall
    /// clock (`probe_since`) and, once a probe has been sent, marks
    /// probes answered unconditionally regardless of `idle_on()`.
    #[cold]
    #[inline(never)]
    pub(crate) const fn zwp_acked(&mut self) {
        if self.retrans.probe_seen {
            self.probe_answered = Answered::Yes;
        }
        self.retrans.una_since = self.now;
        self.outstanding_since = self.now;
        // R1 is counted per stall (RFC 1122 4.2.3.5): the stall restarts.
        self.retrans.r1_advised = false;
        if self.retrans.probe_since != FAR {
            self.retrans.probe_since = FAR;
            self.retrans.retransmissions = 0;
        }
        self.refresh_cold_mask();
    }

    /// Whether the idle timer expired by `now` and deleted the connection
    /// for the user timeout.
    pub(crate) const fn idle_due(&mut self, now: u64) -> bool {
        let synchronized = self.send.una > self.send.iss;
        let answered = self.probe_answered;
        let zwp_answered =
            (self.send.window == 0) & matches!(answered, Answered::Yes) & synchronized;
        let ut_at_far = (now == FAR)
            & (self.user_timeout_ms < FAR)
            & !matches!(self.state, State::Closed | State::Listen | State::TimeWait)
            & !zwp_answered
            & (self.send.max > self.send.una)
            & (crate::seq::sub0(now, self.outstanding_since) >= self.user_timeout_ms);
        let ut_due = reached(self.user_timeout_at, now) | ut_at_far;
        if !reached(self.timers.idle, now) && !ut_due {
            return false;
        }
        if ut_due {
            if zwp_answered {
                self.outstanding_since = now;
            } else {
                self.reports.close = if self.send.max > self.send.una {
                    crate::conn::CloseReport::UserTimeout
                } else {
                    crate::conn::CloseReport::Aborted
                };
                self.reports.pending = true;
                self.send.buffer.clear();
                self.recv.buffer.clear();
                self.recv.early.clear();
                self.sacked.clear();
                self.close_row();
                return true;
            }
        }
        if reached(self.keep_alive_at, now) {
            self.keep_alive_due(now);
        }
        self.arm_idle();
        false
    }

    /// The keep-alive timer expired at `now`: a keep-alive is owed when
    /// the connection is synchronized and nothing is outstanding, its FIN
    /// included; else the timer starts again.
    const fn keep_alive_due(&mut self, now: u64) {
        let eligible = matches!(
            self.state,
            State::Established | State::CloseWait | State::FinWait2
        );
        if eligible & (self.send.max == self.send.una) {
            self.keep_alive_owed = KeepAlive::Owed;
            return;
        }
        self.keep_alive_from = now;
    }
}
