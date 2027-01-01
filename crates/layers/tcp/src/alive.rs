//! Keep-alives (RFC 9293 section 3.8.4, RFC 1122 section 4.2.3.6) and the
//! user timeout (RFC 9293 section 3.9.1.1): the row's idle timer.
//!
//! A keep-alive is `<SEQ=SND.NXT-1><ACK=RCV.NXT><CTL=ACK>` with no data
//! (SHLD-12). It goes only with keep-alives on (MUST-24, off by default,
//! MUST-25), with nothing outstanding and no segment heard for an interval
//! (MUST-26), the interval the user's (MUST-27). The ones after the first
//! go every `keep_alive_intvl_ms`, and with no user timeout the connection
//! sends an active `<SEQ=SND.NXT><CTL=RST>` and is deleted when the timer
//! after the `keep_alive_probes`th unanswered one expires, as Linux's
//! `tcp_keepalive_timer` does (`net/ipv4/tcp_timer.c`; `tcp_keepalive_intvl`
//! 75 s, `tcp_keepalive_probes` 9). At least two go unanswered first, so
//! no specific probe is taken as a dead connection (MUST-29).
//!
//! The user timeout runs while something is outstanding, from no earlier
//! than the first transmission of the oldest octet outstanding: "If data is
//! not successfully delivered to the destination within the timeout period,
//! the TCP endpoint will abort the connection". It does not end the
//! connection while the peer answers zero-window probes (MUST-37): with the
//! window closed it runs from the first probe the peer has not answered. With
//! keep-alives on and nothing outstanding, it ends a connection that
//! answered none of two keep-alives or more within the timeout since the
//! last segment arrived or the timeout was enabled, whichever came later.
//! The connection is deleted
//! (`TcpProtoSpec.CloseCause.timeout`); the reset of section 3.10.5 is
//! ABORT's, which the timeout is not.
//!
//! An orphan in FIN-WAIT-2 has a 60-second default deadline, with
//! a floor of 3.5 RTO as in Linux's `tcp_fin_time`. Traffic received
//! during the wait follows the TCP receive rules. Closing the send side
//! while the application owns the connection leaves RECEIVE available
//! without the orphan deadline.
//!
//! With neither on, as by default, a row keeps none of this: each hook
//! returns after one test. Turning either on starts from the row's clock,
//! which is no earlier than the last segment heard or sent.

use crate::assemble::Run;
use crate::conn::{
    Answered, COLD_DEFERRED, CloseReport, Conn, FirstHandoff, Idle, KeepAlive, State,
};
use crate::output::Plan;
use crate::seq::{FAR, full_limit, max64, min64, reached};
use crate::user::CallError;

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
    pub(crate) const fn idle_on(&self) -> bool {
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
        self.incarnation.idle_timeout_from = now;
        self.incarnation.keep_alive_from = now;
        self.incarnation.probes_unanswered = 0;
        self.incarnation.keep_alive_owed = KeepAlive::No;
        self.incarnation.probe_answered = Answered::No;
        self.arm_idle();
    }

    /// A segment arrived for the row at `now`: it answers every keep-alive
    /// sent, so the next waits only the interval from now (MUST-26).
    #[inline]
    pub(crate) const fn heard(&mut self, now: u64) {
        if !self.idle_on() {
            if self.incarnation.last_keep_alive != FAR {
                self.forget_keep_alive();
            }
            return;
        }
        self.incarnation.last_heard = now;
        self.incarnation.idle_timeout_from = now;
        self.incarnation.probes_unanswered = 0;
        self.incarnation.keep_alive_owed = KeepAlive::No;
        self.incarnation.keep_alive_from = now;
        self.incarnation.last_keep_alive = FAR;
        self.arm_idle();
    }

    /// A segment heard with keep-alives off answers the keep-alive sent
    /// before they were turned off (MUST-26): none is outstanding.
    #[cold]
    #[inline(never)]
    const fn forget_keep_alive(&mut self) {
        self.incarnation.last_keep_alive = FAR;
    }

    /// A synchronized connection sends keep-alives once all its text and FIN
    /// are acknowledged. While text or the FIN waits for a closed window it
    /// sends the window's probes instead, the same segment (RFC 9293 section
    /// 3.8.6.1), as Linux's `tcp_keepalive_timer` leaves a connection with
    /// text to send alone.
    const fn keep_alive_eligible(&self) -> bool {
        matches!(
            self.incarnation.state,
            State::Established | State::CloseWait | State::FinWait2
        ) & (self.incarnation.send.max == self.incarnation.send.una)
            && !self.probing()
    }

    /// The idle timer from the keep-alive and user timeout deadlines,
    /// worked out from the fields.
    #[cold]
    #[inline(never)]
    pub(crate) const fn arm_idle(&mut self) {
        let keep_alive = if (self.settings.keep_alive_ms == FAR) | !self.keep_alive_eligible() {
            FAR
        } else {
            let idle = full_limit(self.settings.keep_alive_ms);
            let by_idle = self.incarnation.keep_alive_from.saturating_add(idle);
            let by_probe = if self.incarnation.probes_unanswered > 0 {
                // Nothing heard for the interval (MUST-26), as Linux checks
                // before each probe, and `keep_alive_intvl_ms`, at least an
                // RTO, after the last one.
                let by_heard = self.incarnation.last_heard.saturating_add(idle);
                let interval = full_limit(max64(self.settings.keep_alive_intvl_ms, self.rto_ms()));
                let by_intvl = self.incarnation.keep_alive_from.saturating_add(interval);
                max64(by_heard, by_intvl)
            } else {
                by_idle
            };
            // Never sooner than an RTO after the last unanswered
            // keep-alive, even when keep-alives were turned off and on
            // since.
            if self.incarnation.last_keep_alive == FAR {
                by_probe
            } else {
                max64(
                    by_probe,
                    self.incarnation
                        .last_keep_alive
                        .saturating_add(full_limit(self.rto_ms())),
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
        if (self.incarnation.send.window == 0) & self.resend_answered() & synchronized {
            return FAR;
        }
        if self.undelivered() {
            if self.half_open_passive() {
                return self.half_open_user_timeout_deadline();
            }
            return self
                .undelivered_since()
                .saturating_add(self.settings.user_timeout_ms);
        }
        // While text or the FIN waits for a closed window, its probes take
        // over from the keep-alives (Linux's `tcp_keepalive_timer` leaves a
        // connection with text to send alone): their silence closes nothing.
        if (self.settings.keep_alive_ms != FAR)
            & (self.incarnation.probes_unanswered >= 2)
            & !self.probing()
        {
            let by_idle = self
                .incarnation
                .idle_timeout_from
                .saturating_add(self.settings.user_timeout_ms);
            let by_rto = self
                .incarnation
                .keep_alive_from
                .saturating_add(full_limit(self.rto_ms()));
            return max64(by_idle, by_rto);
        }
        FAR
    }

    /// Whether the peer answered text or a FIN that last went again into its
    /// closed window and is still outstanding. With nothing outstanding
    /// `probe_since` alone tells whether it answers.
    pub(crate) const fn resend_answered(&self) -> bool {
        matches!(self.incarnation.probe_answered, Answered::Yes)
            & (self.incarnation.send.max != self.incarnation.send.una)
    }

    /// Since when the user timeout of what is undelivered runs, the clock R2
    /// has: with the peer's window closed, from the first probe it has not
    /// answered, `FAR` while there is none (RFC 9293 section 3.8.6.1, MUST-37).
    const fn undelivered_since(&self) -> u64 {
        if (self.incarnation.send.window == 0)
            & (self.incarnation.send.una > self.incarnation.send.iss)
        {
            self.incarnation.retrans.probe_since
        } else {
            self.incarnation.retrans.retry_since
        }
    }

    /// Whether a SYN, text or a FIN waits for its acknowledgment, for the
    /// layer below to take it for the first time, or for a closed window that
    /// has been probed.
    const fn undelivered(&self) -> bool {
        (self.incarnation.send.max > self.incarnation.send.una)
            | matches!(
                self.incarnation.retrans.first_handoff,
                FirstHandoff::Deferred
            )
            | (self.incarnation.retrans.probe_ms != 0)
    }

    /// A connection in SYN-RECEIVED from a passive OPEN that goes back to
    /// LISTEN when it fails (section 3.10.7.4): a listener's half-open
    /// connection.
    pub(crate) const fn half_open_passive(&self) -> bool {
        matches!(self.incarnation.state, State::SynReceived) & self.returns_to_listen()
    }

    /// The user timeout of a listener's half-open connection. It does not
    /// end the connection before its SYN,ACK has been resent: Linux resends
    /// a request's SYN,ACK whatever `TCP_USER_TIMEOUT` says. While the resend
    /// has neither gone nor been put off by the layer below, the connection
    /// keeps as long as it may still go ([`resend_until`](Self::resend_until)).
    const fn half_open_user_timeout_deadline(&self) -> u64 {
        if self.incarnation.retrans.retransmissions == 0 {
            return FAR;
        }
        let over = self
            .incarnation
            .retrans
            .retry_since
            .saturating_add(self.settings.user_timeout_ms);
        if (self.incarnation.send.next > self.incarnation.send.una)
            | ((self.incarnation.cold_mask & COLD_DEFERRED) != 0)
        {
            return over;
        }
        max64(over, self.resend_until())
    }

    /// When the wait for a half-open connection's resend is over at the
    /// latest: at the next expiry of the retransmission timer, or at the R2
    /// time once that alone keeps the SYN,ACK back
    /// ([`check_retrans_r1_r2`](Self::check_retrans_r1_r2)).
    const fn resend_until(&self) -> u64 {
        let expiry = self.incarnation.timers.retransmit;
        if self.incarnation.retrans.retransmissions <= crate::conn::R1_RETRANSMISSIONS {
            return expiry;
        }
        min64(
            expiry,
            self.incarnation
                .retrans
                .retry_since
                .saturating_add(self.incarnation.retrans.r2_syn_ms),
        )
    }

    /// Ends a listener's half-open connection whose user timeout is over once
    /// its SYN,ACK was due again, for a device that takes no frame: the resend
    /// the connection is kept for cannot go. Whether it ended.
    pub(crate) const fn end_half_open(&mut self, now: u64) -> bool {
        let ends = self.half_open_passive()
            & (self.settings.user_timeout_ms != FAR)
            & (self.incarnation.retrans.retransmissions != 0)
            & self.undelivered()
            & (crate::seq::sub0(now, self.incarnation.retrans.retry_since)
                >= self.settings.user_timeout_ms);
        if ends {
            self.delete_timed_out(CloseReport::UserTimeout);
        }
        ends
    }

    /// Marks the row's segment as put off by the layer below, or takes the
    /// mark off. The user timeout of a half-open connection reads it.
    pub(crate) const fn put_off(&mut self, waits: bool) {
        if waits {
            self.incarnation.cold_mask |= COLD_DEFERRED;
        } else {
            self.incarnation.cold_mask &= !COLD_DEFERRED;
        }
        if self.half_open_passive() & self.idle_on() {
            self.arm_idle();
        }
    }

    /// Starts keeping the idle state, when neither timer was on before.
    const fn start_keeping(&mut self) {
        if self.idle_on() {
            return;
        }
        let now = self.now;
        self.incarnation.last_heard = now;
        self.incarnation.idle_timeout_from = now;
        self.incarnation.keep_alive_from = now;
        self.incarnation.probes_unanswered = 0;
        self.incarnation.keep_alive_owed = KeepAlive::No;
    }

    /// Sets the keep-alive interval to `interval_ms`, `FAR` for off.
    /// Finite values are clamped to `[1, MAX_IDLE_MS]` so armed deadlines
    /// always lie strictly in the future and below `FAR`.
    pub(crate) const fn set_keep_alive(&mut self, interval_ms: u64) {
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
    pub(crate) const fn set_user_timeout(&mut self, timeout_ms: u64) {
        self.start_keeping();
        if self.settings.user_timeout_ms == FAR {
            self.incarnation.idle_timeout_from = self.now;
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
        // Below SND.UNA only a keep-alive or a closed window's probe goes: an
        // acknowledgment into a closed window goes at SND.UNA itself.
        let keep_alive = (plan.seq < self.incarnation.send.una)
            & (plan.text == 0)
            & (plan.flags & crate::arrive::FIN == 0)
            & !self.probing();
        if keep_alive {
            // A keep-alive (SND.NXT-1).
            self.incarnation.keep_alive_owed = KeepAlive::No;
            self.incarnation.probes_unanswered =
                self.incarnation.probes_unanswered.saturating_add(1);
            self.incarnation.keep_alive_from = now;
            self.incarnation.last_keep_alive = now;
        }
    }

    /// A processed acknowledgment arrived while the peer's window was or
    /// became zero (RFC 9293 section 3.8.6.1, MUST-37): restarts the stall
    /// (`retry_since`, with its R1 advice), resets the zero-window probe stall
    /// clock (`probe_since`) and, once a probe has been sent, marks
    /// probes answered unconditionally regardless of `idle_on()`. With nothing
    /// outstanding `una_since` stays the time the window closed. Once the
    /// window is open the probes end, and text still held back waits for the
    /// override timeout (section 3.8.6.2.1), not their timer. Only once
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
        if self.incarnation.send.max != self.incarnation.send.una {
            self.incarnation.retrans.una_since = self.now;
        }
        // R1 is counted per stall (RFC 1122 4.2.3.5): the stall restarts.
        self.incarnation.retrans.r1_advised = false;
        self.incarnation.retrans.probe_since = FAR;
        self.incarnation.retrans.retransmissions = 0;
        if self.incarnation.send.window > 0 {
            // The probes end with their answers: a window that closes again
            // is answered only by an ACK after a probe or resend into it.
            self.incarnation.retrans.probe_seen = false;
            self.incarnation.probe_answered = Answered::No;
            // What waited as long as a probe does goes at once. Else the timer
            // no longer runs for the next probe, backed off.
            if matches!(
                self.incarnation.retrans.probe_owed,
                crate::conn::Probe::Owed
            ) {
                self.incarnation.timers.persist = self.now;
            } else if self.incarnation.retrans.probe_ms != 0 {
                self.incarnation.timers.persist = FAR;
            }
            self.incarnation.timers.settle();
            self.end_probes();
        }
        self.refresh_cold_mask();
    }

    /// The window opened, or text went into it: no probe is owed, and the
    /// next one is a first one again.
    pub(crate) const fn end_probes(&mut self) {
        self.incarnation.retrans.probe_ms = 0;
        self.incarnation.retrans.probe_owed = crate::conn::Probe::No;
    }

    /// Whether the idle timer expired by `now` and deleted the connection: for
    /// the user timeout, or after the last keep-alive without an answer.
    pub(crate) const fn idle_due(&mut self, now: u64) -> bool {
        let synchronized = self.incarnation.send.una > self.incarnation.send.iss;
        let zwp_answered =
            (self.incarnation.send.window == 0) & self.resend_answered() & synchronized;
        let ut_at_far = (now == FAR)
            & (self.settings.user_timeout_ms < FAR)
            & !matches!(
                self.incarnation.state,
                State::Closed | State::Listen | State::TimeWait
            )
            & !zwp_answered
            & !(self.half_open_passive() & (self.incarnation.retrans.retransmissions == 0))
            & self.undelivered()
            & (crate::seq::sub0(now, self.undelivered_since()) >= self.settings.user_timeout_ms);
        let ut_due = reached(self.incarnation.user_timeout_at, now) | ut_at_far;
        if !reached(self.incarnation.timers.idle, now) && !ut_due {
            return false;
        }
        if ut_due && !zwp_answered {
            let report = if self.undelivered() {
                CloseReport::UserTimeout
            } else {
                CloseReport::Aborted
            };
            self.delete_timed_out(report);
            return true;
        }
        if reached(self.incarnation.keep_alive_at, now) && self.keep_alive_due(now) {
            return true;
        }
        self.arm_idle();
        false
    }

    /// A keep-alive is owed when the connection is synchronized and nothing
    /// is outstanding, its FIN included; else the timer starts again. A delayed
    /// ACK still waiting is owed now: the peer drops a keep-alive's ACK field
    /// (RFC 9293 section 3.10.7.4, first check), so the ACK goes first at
    /// SND.NXT as a normal ACK and the keep-alive after it (RFC 1122 4.2.3.2
    /// lets an ACK go earlier than its delay).
    pub(crate) const fn owe_keep_alive(&mut self, now: u64) {
        if self.keep_alive_eligible() {
            self.incarnation.keep_alive_owed = KeepAlive::Owed;
            if self.incarnation.timers.ack != FAR {
                self.incarnation.ack_owed = true;
                self.incarnation.timers.ack = FAR;
                self.incarnation.timers.settle();
            }
            return;
        }
        self.incarnation.keep_alive_from = now;
    }

    /// The keep-alive timer expired at `now`: when the connection is
    /// synchronized and nothing is outstanding, its FIN included, the
    /// connection queues an active reset and is deleted after
    /// `keep_alive_probes` unanswered keep-alives with no user timeout, and
    /// else a keep-alive is owed; otherwise the timer starts again. Answers
    /// whether it closed.
    pub(crate) const fn keep_alive_due(&mut self, now: u64) -> bool {
        if self.keep_alive_eligible()
            & (self.settings.user_timeout_ms == FAR)
            & (self.incarnation.probes_unanswered >= self.settings.keep_alive_probes)
        {
            self.queue_active_reset();
            self.delete_timed_out(CloseReport::Aborted);
            return true;
        }
        self.owe_keep_alive(now);
        false
    }

    /// Closes a timed-out connection and queues the report.
    pub(crate) const fn delete_timed_out(&mut self, report: CloseReport) {
        self.reports.close = report;
        self.reports.pending = true;
        self.incarnation.ended = Some(CallError::ConnectionTimedOut);
        self.flush_and_close();
    }

    /// Flushes the queues and closes the row. The octets received in order
    /// stay for RECEIVE (`receive_refusal`).
    pub(crate) const fn flush_and_close(&mut self) {
        self.send_buffer.clear();
        self.early.clear();
        self.sacked.clear();
        self.close_row();
    }

    /// Sets the time between unanswered keep-alives to `interval_ms`.
    /// Clamped to `[1, MAX_IDLE_MS]` so repeating probes never stall at `FAR`.
    pub const fn set_keep_alive_intvl(&mut self, interval_ms: u64) {
        self.settings.keep_alive_intvl_ms = if interval_ms == 0 {
            1
        } else if interval_ms > MAX_IDLE_MS {
            MAX_IDLE_MS
        } else {
            interval_ms
        };
        if self.idle_on() {
            self.arm_idle();
        }
    }

    /// Sets how many unanswered keep-alives abort the connection, clamped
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
        let delay = full_limit(max64(ms, floor));
        self.incarnation.timers.time_wait = self.now.saturating_add(delay);
        self.incarnation.tw_at_far = delay == FAR - self.now;
        self.incarnation.timers.settle();
    }

    /// Sets the timeout used if the application later releases this connection
    /// in or before FIN-WAIT-2.
    pub(crate) const fn set_fin_timeout(&mut self, timeout_ms: u64) {
        self.settings.fin_timeout_ms = min64(timeout_ms, crate::conn::TCP_FIN_TIMEOUT_MAX_MS);
    }
}
