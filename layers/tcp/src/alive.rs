//! Keep-alives (RFC 9293 section 3.8.4, RFC 1122 section 4.2.3.6) and the
//! user timeout (RFC 9293 section 3.9.1.1): the row's idle timer; and the
//! FIN-WAIT-2 timeout.
//!
//! A keep-alive is `<SEQ=SND.NXT-1><ACK=RCV.NXT><CTL=ACK>` with no data
//! (SHLD-12). It goes only with keep-alives on (MUST-24, off by default,
//! MUST-25), with nothing outstanding and no segment heard for an interval
//! (MUST-26), the interval the user's (MUST-27). The ones after the first
//! go every `keep_alive_intvl_ms`, and with no user timeout the connection
//! is deleted when the timer after the `keep_alive_probes`th unanswered one
//! expires, as Linux's `tcp_keepalive_timer` does (`net/ipv4/tcp_timer.c`;
//! `tcp_keepalive_intvl` 75 s, `tcp_keepalive_probes` 9). At least two go
//! unanswered first, so no specific probe is taken as a dead connection
//! (MUST-29).
//!
//! RFC 9293 gives FIN-WAIT-2 no timer. Linux deletes an orphaned
//! connection that waited `tcp_fin_timeout` (60 s, at least 3.5 RTO,
//! `tcp_fin_time` in `include/net/tcp.h`) there for the peer's FIN, silently
//! (`net/ipv4/tcp_input.c` FIN-WAIT-1 case, `tcp_minisocks.c` FIN-WAIT-2
//! minisock). Closing the send side while the application still owns the
//! connection leaves RECEIVE available without this deadline.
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
use crate::seq::{FAR, arm, max64, min64, reached};
#[cfg(feature = "trace")]
use fictionet_layer_tcp_trace_derive::traced;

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
        let idle = self.incarnation.idle;
        matches!(idle, Idle::On)
    }

    /// `idle` from the two settings.
    pub(crate) const fn settle_idle(&mut self) {
        self.incarnation.idle =
            if (self.settings.keep_alive_ms & self.settings.user_timeout_ms) == FAR {
                Idle::Off
            } else {
                Idle::On
            };
    }

    /// A new connection at `self.now`: heard now, no keep-alive sent,
    /// nothing outstanding.
    pub(crate) const fn start_idle(&mut self) {
        let now = self.now;
        self.incarnation.last_heard = now;
        self.incarnation.keep_alive_from = now;
        self.incarnation.probes_unanswered = 0;
        self.incarnation.keep_alive_owed = KeepAlive::No;
        self.incarnation.probe_answered = Answered::No;
        self.incarnation.outstanding_since = now;
        self.arm_idle();
    }

    /// A segment arrived for the row at `now`.
    #[inline]
    pub const fn heard(&mut self, now: u64) {
        if !self.idle_on() {
            return;
        }
        self.incarnation.last_heard = now;
        self.incarnation.probes_unanswered = 0;
        self.incarnation.keep_alive_owed = KeepAlive::No;
        self.incarnation.keep_alive_from = now;
        self.arm_idle();
    }

    /// The idle timer from the keep-alive and user timeout deadlines,
    /// worked out from the fields.
    #[cold]
    #[inline(never)]
    pub(crate) const fn arm_idle(&mut self) {
        let eligible = matches!(
            self.incarnation.state,
            State::Established | State::CloseWait | State::FinWait2
        );
        let keep_alive = if (self.settings.keep_alive_ms == FAR)
            | !eligible
            | (self.incarnation.send.max != self.incarnation.send.una)
        {
            FAR
        } else {
            let by_idle = self
                .incarnation
                .keep_alive_from
                .saturating_add(self.settings.keep_alive_ms);
            let by_probe = if self.incarnation.probes_unanswered > 0 {
                // Nothing heard for the interval (MUST-26), as Linux checks
                // before each probe, and `tcp_keepalive_intvl`, at least an
                // RTO, after the last one.
                let by_heard = self
                    .incarnation
                    .last_heard
                    .saturating_add(self.settings.keep_alive_ms);
                let by_probe = self
                    .incarnation
                    .keep_alive_from
                    .saturating_add(max64(self.settings.keep_alive_intvl_ms, self.rto_ms()));
                max64(by_heard, by_probe)
            } else {
                by_idle
            };
            // Never sooner than an RTO after the last keep-alive, whatever
            // answered it or turned keep-alives off and on since.
            if self.incarnation.last_keep_alive == FAR {
                by_probe
            } else {
                max64(
                    by_probe,
                    self.incarnation
                        .last_keep_alive
                        .saturating_add(self.rto_ms()),
                )
            }
        };
        let owed = self.incarnation.keep_alive_owed;
        self.incarnation.keep_alive_at = if matches!(owed, KeepAlive::Owed) {
            FAR
        } else {
            keep_alive
        };
        self.incarnation.user_timeout_at = self.user_timeout_deadline();
        self.incarnation.timers.idle = min64(
            self.incarnation.keep_alive_at,
            self.incarnation.user_timeout_at,
        );
        self.incarnation.timers.settle();
    }

    /// When the user timeout expires, from the fields.
    const fn user_timeout_deadline(&self) -> u64 {
        if self.settings.user_timeout_ms == FAR {
            return FAR;
        }
        let st = self.incarnation.state;
        if matches!(st, State::Closed | State::Listen | State::TimeWait) {
            return FAR;
        }
        let synchronized = self.incarnation.send.una > self.incarnation.send.iss;
        let answered = self.incarnation.probe_answered;
        if (self.incarnation.send.window == 0) & matches!(answered, Answered::Yes) & synchronized {
            return FAR;
        }
        if self.incarnation.send.max > self.incarnation.send.una {
            return self
                .incarnation
                .outstanding_since
                .saturating_add(self.settings.user_timeout_ms);
        }
        if (self.settings.keep_alive_ms != FAR) & (self.incarnation.probes_unanswered >= 2) {
            let by_idle = self
                .incarnation
                .last_heard
                .saturating_add(self.settings.user_timeout_ms);
            let by_rto = self
                .incarnation
                .keep_alive_from
                .saturating_add(self.rto_ms());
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
        self.incarnation.last_heard = now;
        self.incarnation.keep_alive_from = now;
        self.incarnation.probes_unanswered = 0;
        self.incarnation.keep_alive_owed = KeepAlive::No;
        self.incarnation.outstanding_since =
            if self.incarnation.send.max > self.incarnation.send.una {
                self.incarnation.retrans.una_since
            } else {
                now
            };
    }

    /// Sets the keep-alive interval to `interval_ms`, `FAR` for off.
    /// Finite values are clamped to `[1, MAX_IDLE_MS]` so armed deadlines
    /// always lie strictly in the future and below `FAR`.
    #[cfg_attr(feature = "trace", traced(conn::keep_alive))]
    pub const fn set_keep_alive(&mut self, interval_ms: u64) {
        self.start_keeping();
        let was_off = self.settings.keep_alive_ms == FAR;
        if was_off {
            self.incarnation.keep_alive_from = self.now;
        }
        if was_off || interval_ms == FAR {
            self.incarnation.probes_unanswered = 0;
        }
        self.settings.keep_alive_ms = clamp_idle_ms(interval_ms);
        self.incarnation.keep_alive_owed = KeepAlive::No;
        if !matches!(self.incarnation.state, State::Closed) {
            self.owes = true;
        }
        self.settle_idle();
        self.arm_idle();
    }

    /// Sets the user timeout to `timeout_ms`, `FAR` for none.
    /// Finite values are clamped to `[1, MAX_IDLE_MS]` so armed deadlines
    /// always lie strictly in the future and below `FAR`.
    #[cfg_attr(feature = "trace", traced(conn::user_timeout))]
    pub const fn set_user_timeout(&mut self, timeout_ms: u64) {
        self.start_keeping();
        if self.settings.user_timeout_ms == FAR {
            self.incarnation.outstanding_since =
                if self.incarnation.send.max > self.incarnation.send.una {
                    self.incarnation.retrans.una_since
                } else {
                    self.now
                };
            self.incarnation.last_heard = self.now;
        }
        self.settings.user_timeout_ms = clamp_idle_ms(timeout_ms);
        if !matches!(self.incarnation.state, State::Closed) {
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
        let keep_alive = (plan.seq < self.incarnation.send.next)
            & (plan.text == 0)
            & (plan.flags & crate::arrive::FIN == 0);
        if keep_alive {
            // A keep-alive (SND.NXT-1).
            self.incarnation.keep_alive_owed = KeepAlive::No;
            self.incarnation.probes_unanswered =
                self.incarnation.probes_unanswered.saturating_add(1);
            self.incarnation.keep_alive_from = now;
            self.incarnation.last_keep_alive = now;
        }
        let flags = plan.flags & (crate::arrive::SYN | crate::arrive::FIN);
        let occupies = (plan.text > 0) | (flags != 0);
        if occupies & (self.incarnation.send.max == self.incarnation.send.una) {
            self.incarnation.outstanding_since = now;
        }
    }

    /// A processed acknowledgment arrived while the peer's window was or
    /// became zero (RFC 9293 section 3.8.6.1, MUST-37): restarts the stall
    /// (`retry_since`, with its R1 advice), resets the zero-window probe stall
    /// clock (`probe_since`) and, once a probe has been sent, marks
    /// probes answered unconditionally regardless of `idle_on()`. Only once
    /// our SYN is acknowledged (SND.UNA > ISS): before that no zero-window
    /// regime exists, and an ACK that moves nothing leaves the stall as it
    /// was, so a peer repeating the same ACK cannot hold the row past R2.
    #[cold]
    #[inline(never)]
    pub(crate) const fn zwp_acked(&mut self) {
        if self.incarnation.send.una <= self.incarnation.send.iss {
            self.incarnation.retrans.probe_since = FAR;
            // The window update still changes which send path the row needs.
            self.refresh_cold_mask();
            return;
        }
        if self.incarnation.retrans.probe_seen {
            self.incarnation.probe_answered = Answered::Yes;
        }
        self.incarnation.retrans.retry_since = self.now;
        self.incarnation.retrans.una_since = self.now;
        self.incarnation.outstanding_since = self.now;
        // R1 is counted per stall (RFC 1122 4.2.3.5): the stall restarts.
        self.incarnation.retrans.r1_advised = false;
        self.incarnation.retrans.probe_since = FAR;
        self.incarnation.retrans.retransmissions = 0;
        self.refresh_cold_mask();
    }

    /// Whether the idle timer expired by `now` and deleted the connection
    /// for the user timeout.
    pub(crate) const fn idle_due(&mut self, now: u64) -> bool {
        let synchronized = self.incarnation.send.una > self.incarnation.send.iss;
        let answered = self.incarnation.probe_answered;
        let zwp_answered =
            (self.incarnation.send.window == 0) & matches!(answered, Answered::Yes) & synchronized;
        let ut_at_far = (now == FAR)
            & (self.settings.user_timeout_ms < FAR)
            & !matches!(
                self.incarnation.state,
                State::Closed | State::Listen | State::TimeWait
            )
            & !zwp_answered
            & (self.incarnation.send.max > self.incarnation.send.una)
            & (crate::seq::sub0(now, self.incarnation.outstanding_since)
                >= self.settings.user_timeout_ms);
        let ut_due = reached(self.incarnation.user_timeout_at, now) | ut_at_far;
        if !reached(self.incarnation.timers.idle, now) && !ut_due {
            return false;
        }
        if ut_due {
            if zwp_answered {
                self.incarnation.outstanding_since = now;
            } else {
                self.reports.close = if self.incarnation.send.max > self.incarnation.send.una {
                    crate::conn::CloseReport::UserTimeout
                } else {
                    crate::conn::CloseReport::Aborted
                };
                self.reports.pending = true;
                self.send_buffer.clear();
                self.recv_buffer.clear();
                self.early.clear();
                self.sacked.clear();
                self.close_row();
                return true;
            }
        }
        if reached(self.incarnation.keep_alive_at, now) && self.keep_alive_due(now) {
            return true;
        }
        self.arm_idle();
        false
    }

    /// The keep-alive timer expired at `now`: when the connection is
    /// synchronized and nothing is outstanding, its FIN included, the
    /// connection is deleted after `keep_alive_probes` unanswered
    /// keep-alives with no user timeout, and else a keep-alive is owed;
    /// otherwise the timer starts again. Answers whether it was deleted.
    /// A delayed ACK still waiting is owed now: the peer drops a
    /// keep-alive's ACK field (section 3.10.7.4, first check), so the owed
    /// ACK goes first at SND.NXT and the keep-alive after it. Without this a
    /// keep-alive interval shorter than the delayed-ACK time (RFC 1122
    /// 4.2.3.2) sent the ACK only inside the keep-alive and the peer learned
    /// of new text only at its retransmission timeout.
    pub(crate) const fn keep_alive_due(&mut self, now: u64) -> bool {
        let eligible = matches!(
            self.incarnation.state,
            State::Established | State::CloseWait | State::FinWait2
        );
        if eligible & (self.incarnation.send.max == self.incarnation.send.una) {
            if (self.settings.user_timeout_ms == FAR)
                & (self.incarnation.probes_unanswered >= self.settings.keep_alive_probes)
            {
                self.delete_timed_out();
                return true;
            }
            self.incarnation.keep_alive_owed = KeepAlive::Owed;
            if self.incarnation.timers.ack != FAR {
                self.incarnation.ack_owed = true;
                self.incarnation.timers.ack = FAR;
                self.incarnation.timers.settle();
            }
            return false;
        }
        self.incarnation.keep_alive_from = now;
        false
    }

    /// The connection is deleted for a timeout with nothing to send (the
    /// FIN-WAIT-2 timer or unanswered keep-alives), with no reset, as Linux's
    /// FIN-WAIT-2 minisock is: the application is told it was aborted, and
    /// its data is dropped.
    pub(crate) const fn delete_timed_out(&mut self) {
        self.reports.close = crate::conn::CloseReport::Aborted;
        self.reports.pending = true;
        self.send_buffer.clear();
        self.recv_buffer.clear();
        self.early.clear();
        self.sacked.clear();
        self.close_row();
    }

    /// Sets the time between unanswered keep-alives to `interval_ms`.
    /// Finite values are clamped to `[1, MAX_IDLE_MS]`.
    pub const fn set_keep_alive_intvl(&mut self, interval_ms: u64) {
        self.settings.keep_alive_intvl_ms = clamp_idle_ms(interval_ms);
        if self.idle_on() {
            self.arm_idle();
        }
    }

    /// Sets how many unanswered keep-alives delete the connection, clamped
    /// to `[2, 127]`: at least two, so no specific probe is taken as a dead
    /// connection (MUST-29), and at most Linux's `MAX_TCP_KEEPCNT`.
    pub const fn set_keep_alive_probes(&mut self, probes: u8) {
        self.settings.keep_alive_probes = if probes < 2 {
            2
        } else if probes > 127 {
            127
        } else {
            probes
        };
    }

    /// An orphan in FIN-WAIT-2 waits from now for the peer's FIN:
    /// `fin_timeout_ms`, at least 3.5 RTO.
    pub(crate) const fn arm_fin_wait_2(&mut self) {
        if !self.orphaned {
            return;
        }
        let ms = self.settings.fin_timeout_ms;
        let rto = self.rto_ms();
        let floor = rto
            .saturating_add(rto)
            .saturating_add(rto)
            .saturating_add(rto - rto / 2);
        self.incarnation.timers.time_wait = arm(self.now, max64(ms, floor));
        self.incarnation.timers.settle();
    }

    /// Sets the orphan FIN-WAIT-2 timeout, clamped to 120 seconds.
    /// An orphan already in FIN-WAIT-2 waits that long from now.
    pub const fn set_fin_timeout(&mut self, timeout_ms: u64) {
        self.settings.fin_timeout_ms = if timeout_ms > crate::conn::TCP_FIN_TIMEOUT_MAX_MS {
            crate::conn::TCP_FIN_TIMEOUT_MAX_MS
        } else {
            timeout_ms
        };
        if matches!(self.incarnation.state, State::FinWait2) {
            self.arm_fin_wait_2();
        }
    }
}
