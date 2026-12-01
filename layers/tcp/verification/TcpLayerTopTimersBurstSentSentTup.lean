import TcpLayerTopTimersBurstRows
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersBurstSentBits
import TcpLayerTopTimersBurstSentSentFields
import TcpLayerTopTimersBurstSentColdTail

/-! # TcpLayerTopTimersBurstSent: the tuple step of sent: its timer facts and the sender cursor through it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

abbrev SentTup (B E : Type) : Type :=
    conn.State × Bool × conn.Idle × conn.Resend × conn.KeepAlive × U32 ×
    U8 × Bool × U16 × U64 × U64 × conn.Ends × U64 × Usize × conn.Agreed ×
    U64 × U64 × U64 × U64 × U64 × U64 × conn.Sending ×
    conn.Receiving × congestion.Congestion × fictionet_core.rtt.Tcp × Option U64 × fictionet_core.rtt.TcpConfig ×
    conn.Opened × conn.Isn × U8 × conn.Answered × Bool ×
    U64 × U64 × U64 × U64 × U64 × U64 × Option fictionet_interface_datagrams.IcmpMessage ×
    conn.RetransLimits × conn.KarnRtt × conn.ChallengeLimit × conn.EcnState ×
    conn.SendCold × conn.RecvCold × conn.Cc × U64 × Option conn.RecoveryExit × conn.Settings ×
    Bool × Bool × U64 × conn.Bound × conn.Reset × U64 × conn.Reports × conn.ReopenState ×
    assemble.Runs E × ring.Ring B × ring.Ring B × assemble.Runs E × Bool

def tupToConn {B E : Type} : SentTup B E → conn.Conn B E
  | (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed,
    retransmit, persist, timeWait, ack, idleTimer, wake, send,
    recv, congestion, rtt, minRtt, rttConfig, opened, isn, probesUnanswered, probeAnswered, twAtFar,
    lastHeard, keepAliveFrom, lastKeepAlive, outstandingSince, keepAliveAt, userTimeoutAt, softError,
    retrans, karn, challenge, ecn, sendCold, recvCold, cc, isnChosenAt, recoveryExit, settings,
    owes, changed, now, bound, reset, generation, reports, reopen, sacked, sendBuffer,
    recvBuffer, early, _) =>
    { incarnation := {
        state, ack_owed := ackOwed, idle, resend, keep_alive_owed := keepAliveOwed,
        ts_recent := tsRecent, cold_mask := coldMask, has_rx_ack_window := hasRxAckWindow,
        last_rx_ack_window := lastRxAckWindow, last_ack_sent := lastAckSent, last_send := lastSend,
        ends, tx_base_sum := txBaseSum, tx_max_len := txMaxLen, agreed,
        timers := { retransmit, persist, time_wait := timeWait, ack, idle := idleTimer, wake },
        send, recv, congestion, rtt, min_rtt_sample := minRtt, rtt_config := rttConfig, opened, isn,
        probes_unanswered := probesUnanswered, probe_answered := probeAnswered,
        last_heard := lastHeard, keep_alive_from := keepAliveFrom, last_keep_alive := lastKeepAlive,
        outstanding_since := outstandingSince,
        keep_alive_at := keepAliveAt, user_timeout_at := userTimeoutAt, soft_error := softError,
        retrans, karn, challenge, ecn, send_cold := sendCold, recv_cold := recvCold, cc, tw_at_far := twAtFar,
        isn_chosen_at := isnChosenAt },
      recovery_exit := recoveryExit, settings, owes, changed, now, bound, reset, generation, reports, reopen, sacked,
      send_buffer := sendBuffer, recv_buffer := recvBuffer, early }

/-- The retry-timer block of `output.Conn.sent` returns the send state it was given (both
arms end in `ok (_, s5, _, _, _)`): from its result equation `h`, the returned send equals
the given one. -/
macro "tup_send_eq" h:ident : tactic => `(tactic| (
  split at $h:ident
  · obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    obtain ⟨_, _, $h:ident⟩ := bind_ok_inv $h:ident
    obtain ⟨⟨_, _, _, _, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    exact (Prod.mk.inj (Prod.mk.inj (ok_inj $h:ident)).2).1.symm
  · obtain ⟨⟨_, _⟩, _, $h:ident⟩ := bind_ok_inv $h:ident
    simp only [uncurry_apply_pair] at $h:ident
    exact (Prod.mk.inj (Prod.mk.inj (ok_inj $h:ident)).2).1.symm))

/-- The translated step of `output.Conn.sent` before final timer settlement. -/
def sentTupStep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool) :
    Result (SentTup B E) :=
    if ((plan.text > 0#u64) || ((end1 != plan.seq) &&
      ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (prev_max = self5.incarnation.send.una)))) ||
      (((end1 != plan.seq) && (plan.seq = self5.incarnation.send.una)) &&
      (plan.seq < prev_max))
    then
      do
      let rto ←
        conn.Conn.rto_ms iR
          iM eR
          eM
          self5
      let (s4, b9, i27, r10, ka1, i28, i29, b10, i30, i31, i32, e1, i33, i34,
        a2, «at», i35, i36, i37, i38, i39, s5, r11, c2, t1, minRtt, tc1, o2, i40,
        i41, a3, b11, i42, i43, iLka, i44, i45, i46, o3, rl1, kr1, cl1, es1, sc1, rc1, c3,
        isnChosenAt, rexB, s6, b12, b13, i47, b14, r12, i48, r13, rs1, r14, r15, r16, r17,
        tc_in2) ←
        if plan.text > 0#u64
        then
          do
          let i49 ←
            seq.max64 self5.incarnation.send_cold.largest_flight_segment
              plan.text
          let i50 ← lift (conn.COLD_TX ||| conn.COLD_IW)
          let i51 ← lift (i50 ||| conn.COLD_LIMITED)
          let i52 ← lift (self5.incarnation.cold_mask &&& i51)
          let self6 ←
            if i52 != 0#u8
            then
              output.Conn.sent_cold iR
                iM eR
                eM
                {
                  self5
                    with
                    incarnation :=
                      {
                        self5.incarnation
                          with
                          send_cold :=
                            {
                              self5.incarnation.send_cold
                                with
                                largest_flight_segment := i49
                            }
                      }
                } plan prev_max end1 now
            else
              ok
                {
                  self5
                    with
                    incarnation :=
                      {
                        self5.incarnation
                          with
                          send_cold :=
                            {
                              self5.incarnation.send_cold
                                with
                                largest_flight_segment := i49
                            }
                      }
                }
          let (i53, b15) ←
            if self6.incarnation.timers.persist != seq.FAR
            then ok (seq.FAR, true)
            else ok (self6.incarnation.timers.persist, tc_in)
          ok (self6.incarnation.state, self6.incarnation.ack_owed,
            self6.incarnation.idle, self6.incarnation.resend,
            self6.incarnation.keep_alive_owed, self6.incarnation.ts_recent,
            self6.incarnation.cold_mask, self6.incarnation.has_rx_ack_window,
            self6.incarnation.last_rx_ack_window,
            self6.incarnation.last_ack_sent, now, self6.incarnation.ends,
            self6.incarnation.tx_base_sum, self6.incarnation.tx_max_len,
            self6.incarnation.agreed, self6.incarnation.timers.retransmit, i53,
            self6.incarnation.timers.time_wait, self6.incarnation.timers.ack,
            self6.incarnation.timers.idle, self6.incarnation.timers.wake,
            self6.incarnation.send, self6.incarnation.recv,
            self6.incarnation.congestion, self6.incarnation.rtt,
            self6.incarnation.min_rtt_sample, self6.incarnation.rtt_config, self6.incarnation.opened,
            self6.incarnation.isn, self6.incarnation.probes_unanswered,
            self6.incarnation.probe_answered, self6.incarnation.tw_at_far, self6.incarnation.last_heard,
            self6.incarnation.keep_alive_from,
            self6.incarnation.last_keep_alive,
            self6.incarnation.outstanding_since,
            self6.incarnation.keep_alive_at, self6.incarnation.user_timeout_at,
            self6.incarnation.soft_error, self6.incarnation.retrans,
            self6.incarnation.karn, self6.incarnation.challenge,
            self6.incarnation.ecn, self6.incarnation.send_cold,
            self6.incarnation.recv_cold, self6.incarnation.cc,
            self6.incarnation.isn_chosen_at, self6.recovery_exit, self6.settings, self6.owes,
            self6.changed, self6.now, self6.bound, self6.reset,
            self6.generation, self6.reports, self6.reopen, self6.sacked,
            self6.send_buffer, self6.recv_buffer, self6.early, b15)
        else
          ok (self5.incarnation.state, self5.incarnation.ack_owed,
            self5.incarnation.idle, self5.incarnation.resend,
            self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
            self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
            self5.incarnation.last_rx_ack_window,
            self5.incarnation.last_ack_sent, self5.incarnation.last_send,
            self5.incarnation.ends, self5.incarnation.tx_base_sum,
            self5.incarnation.tx_max_len, self5.incarnation.agreed,
            self5.incarnation.timers.retransmit,
            self5.incarnation.timers.persist,
            self5.incarnation.timers.time_wait, self5.incarnation.timers.ack,
            self5.incarnation.timers.idle, self5.incarnation.timers.wake,
            self5.incarnation.send, self5.incarnation.recv,
            self5.incarnation.congestion,
            self5.incarnation.rtt, self5.incarnation.min_rtt_sample, self5.incarnation.rtt_config,
            self5.incarnation.opened, self5.incarnation.isn,
            self5.incarnation.probes_unanswered,
            self5.incarnation.probe_answered, self5.incarnation.tw_at_far, self5.incarnation.last_heard,
            self5.incarnation.keep_alive_from,
            self5.incarnation.last_keep_alive,
            self5.incarnation.outstanding_since,
            self5.incarnation.keep_alive_at, self5.incarnation.user_timeout_at,
            self5.incarnation.soft_error, self5.incarnation.retrans,
            self5.incarnation.karn, self5.incarnation.challenge,
            self5.incarnation.ecn, self5.incarnation.send_cold,
            self5.incarnation.recv_cold, self5.incarnation.cc,
            self5.incarnation.isn_chosen_at, self5.recovery_exit, self5.settings, self5.owes,
            self5.changed, self5.now, self5.bound, self5.reset,
            self5.generation, self5.reports, self5.reopen, self5.sacked,
            self5.send_buffer, self5.recv_buffer, self5.early, tc_in)
      let (i49, s7, rl2, es2, b15) ←
        if (end1 != plan.seq) && ((self5.incarnation.timers.retransmit =
          seq.FAR) || (prev_max = self5.incarnation.send.una))
        then
          do
          let (fh, first_deferred) ←
            match rl1.first_handoff with
            | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
            | conn.FirstHandoff.Deferred =>
              ok (conn.FirstHandoff.Deferred, true)
          let wireSince ←
            if prev_max = s5.una then
              if end1 > prev_max then ok now else ok rl1.una_since
            else ok rl1.una_since
          let (i50, i51, fh1, b16, es3) ←
            if first_deferred
            then
              do
              let fh2 ←
                if end1 > prev_max
                then ok conn.FirstHandoff.None
                else ok fh
              ok (rl1.retry_since, rl1.retransmissions, fh2, rl1.r1_advised, es1)
            else
              do
              let (i52, i53, b17) ←
                if ((«at» = seq.FAR) || es1.timer_hold) && (prev_max = s5.una)
                then ok (now, 0#u8, false)
                else ok (rl1.retry_since, rl1.retransmissions, rl1.r1_advised)
              ok (i52, i53, fh, b17, es1)
          let (es4, at1) ←
            if first_deferred
            then
              do
              let i52 ←
                if es3.timer_hold
                then ok «at»
                else ok (core.num.U64.saturating_add now rto)
              ok (es3, i52)
            else
              do
              let at2 ← lift (core.num.U64.saturating_add now rto)
              ok (es3, at2)
          let (i52, b17) ←
            if ((«at» = seq.FAR) && (¬ es4.timer_hold)) || (at1 > «at»)
            then ok (at1, true)
            else ok («at», tc_in2)
          ok (i52, s5,
            {
              rl1
                with
                una_since := wireSince,
                retry_since := i50,
                retransmissions := i51,
                first_handoff := fh1,
                r1_advised := b16
            }, es4, b17)
        else
          do
          let (i50, b16) ←
            if ((end1 != plan.seq) && (plan.seq =
              self5.incarnation.send.una)) && (plan.seq <
              prev_max)
            then
              do
              let at1 ← lift (core.num.U64.saturating_add now rto)
              if at1 > «at»
              then ok (at1, true)
              else ok («at», tc_in2)
            else ok («at», tc_in2)
          ok (i50, s5, rl1, es1, b16)
      ok (s4, b9, i27, r10, ka1, i28, i29, b10, i30, i31, i32, e1, i33, i34,
        a2, i49, i35, i36, i37, i38, i39, s7, r11, c2, t1, minRtt, tc1, o2, i40, i41,
        a3, b11, i42, i43, iLka, i44, i45, i46, o3, rl2, kr1, cl1, es2, sc1, rc1, c3, isnChosenAt, rexB,
        s6, b12, b13, i47, b14, r12, i48, r13, rs1, r14, r15, r16, r17, b15)
    else
      ok (self5.incarnation.state, self5.incarnation.ack_owed,
        self5.incarnation.idle, self5.incarnation.resend,
        self5.incarnation.keep_alive_owed, self5.incarnation.ts_recent,
        self5.incarnation.cold_mask, self5.incarnation.has_rx_ack_window,
        self5.incarnation.last_rx_ack_window, self5.incarnation.last_ack_sent,
        self5.incarnation.last_send, self5.incarnation.ends,
        self5.incarnation.tx_base_sum, self5.incarnation.tx_max_len,
        self5.incarnation.agreed, self5.incarnation.timers.retransmit,
        self5.incarnation.timers.persist, self5.incarnation.timers.time_wait,
        self5.incarnation.timers.ack, self5.incarnation.timers.idle,
        self5.incarnation.timers.wake, self5.incarnation.send,
        self5.incarnation.recv,
        self5.incarnation.congestion,
        self5.incarnation.rtt, self5.incarnation.min_rtt_sample, self5.incarnation.rtt_config,
        self5.incarnation.opened, self5.incarnation.isn,
        self5.incarnation.probes_unanswered, self5.incarnation.probe_answered, self5.incarnation.tw_at_far,
        self5.incarnation.last_heard, self5.incarnation.keep_alive_from,
        self5.incarnation.last_keep_alive,
        self5.incarnation.outstanding_since, self5.incarnation.keep_alive_at,
        self5.incarnation.user_timeout_at, self5.incarnation.soft_error,
        self5.incarnation.retrans, self5.incarnation.karn,
        self5.incarnation.challenge, self5.incarnation.ecn,
        self5.incarnation.send_cold, self5.incarnation.recv_cold,
        self5.incarnation.cc, self5.incarnation.isn_chosen_at, self5.recovery_exit, self5.settings,
        self5.owes, self5.changed, self5.now, self5.bound, self5.reset,
        self5.generation, self5.reports, self5.reopen, self5.sacked,
        self5.send_buffer, self5.recv_buffer, self5.early, tc_in)

theorem sent_tup_facts_with_timer {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool)
    (hrto : 1000 ≤ self5.incarnation.rtt.rto.val)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc_in = ok tup) :
    (let cp := tupToConn tup
    cp.incarnation.state = self5.incarnation.state ∧ cp.incarnation.ack_owed = self5.incarnation.ack_owed ∧
    cp.incarnation.resend = self5.incarnation.resend ∧ cp.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧
    cp.incarnation.send = self5.incarnation.send ∧ cp.incarnation.rtt = self5.incarnation.rtt ∧ cp.incarnation.isn = self5.incarnation.isn ∧
    cp.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
    (cp.incarnation.probe_answered = self5.incarnation.probe_answered ∨
      (self5.incarnation.probe_answered = conn.Answered.Yes ∧ cp.incarnation.probe_answered = conn.Answered.No)) ∧
    cp.reset = self5.reset ∧ cp.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧
    cp.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧ cp.incarnation.last_heard = self5.incarnation.last_heard ∧
    cp.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧ cp.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧
    cp.reopen = self5.reopen ∧ cp.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
    (cp.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
      cp.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ cp.incarnation.timers.ack = self5.incarnation.timers.ack ∧
    cp.incarnation.timers.idle = self5.incarnation.timers.idle ∧
    (cp.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    timerReached cp.incarnation.timers.retransmit now ≤ timerReached self5.incarnation.timers.retransmit now ∧
    cp.incarnation.last_keep_alive = self5.incarnation.last_keep_alive) ∧
    (let cp := tupToConn tup
     (cp.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∨
       cp.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
     (end1 ≠ plan.seq → self5.incarnation.timers.retransmit = seq.FAR →
       self5.ecn.timer_hold = false →
       cp.incarnation.timers.retransmit.val = min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
     (self5.ecn.timer_hold = true →
       self5.timers.retransmit.val ≤ cp.timers.retransmit.val) ∧
     (self5.incarnation.timers.retransmit ≠ seq.FAR →
       self5.incarnation.timers.retransmit.val ≤ cp.incarnation.timers.retransmit.val) ∧
     (end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
       self5.incarnation.send.una.val ≤ prev_max.val →
       (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
         plan.seq.val < prev_max.val) →
       cp.incarnation.timers.retransmit ≠ seq.FAR →
       min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
         cp.incarnation.timers.retransmit.val)) ∧
    (tupToConn tup).send_cold.iw_sent = if plan.text > 0#u64 then
       if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
         if (self5.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
         then (TcpLayerTopTimersEmitSent.scIW self5 plan prev_max end1).iw_sent
         else self5.incarnation.send_cold.iw_sent
       else self5.incarnation.send_cold.iw_sent
     else self5.incarnation.send_cold.iw_sent := by
  unfold sentTupStep at htup
  split at htup
  · obtain ⟨rto, hrto_eq, htup⟩ := bind_ok_inv htup
    have hrto_pos : 0 < rto.val := by
      have hv := rto_ms_val' iR iM eR eM self5 rto hrto_eq
      have hfar : 1000 ≤ seq.FAR.val := by rw [far_val]; decide
      omega
    obtain ⟨tup2, htup2, htup⟩ := bind_ok_inv htup
    have htup2_f :
        let c2 := tupToConn tup2
        c2.incarnation.state = self5.incarnation.state ∧ c2.incarnation.ack_owed = self5.incarnation.ack_owed ∧ c2.incarnation.resend = self5.incarnation.resend ∧
        c2.incarnation.keep_alive_owed = self5.incarnation.keep_alive_owed ∧ c2.incarnation.send = self5.incarnation.send ∧ c2.incarnation.rtt = self5.incarnation.rtt ∧
        c2.incarnation.isn = self5.incarnation.isn ∧ c2.incarnation.probes_unanswered = self5.incarnation.probes_unanswered ∧
        (c2.incarnation.probe_answered = self5.incarnation.probe_answered ∨
          (self5.incarnation.probe_answered = conn.Answered.Yes ∧ c2.incarnation.probe_answered = conn.Answered.No)) ∧
        c2.reset = self5.reset ∧
        c2.settings.keep_alive_ms = self5.settings.keep_alive_ms ∧ c2.settings.user_timeout_ms = self5.settings.user_timeout_ms ∧
        c2.incarnation.last_heard = self5.incarnation.last_heard ∧ c2.incarnation.keep_alive_from = self5.incarnation.keep_alive_from ∧
        c2.incarnation.outstanding_since = self5.incarnation.outstanding_since ∧ c2.reopen = self5.reopen ∧
        c2.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧ c2.incarnation.timers.retransmit = self5.incarnation.timers.retransmit ∧
        (c2.incarnation.timers.time_wait = self5.incarnation.timers.time_wait ∧
          c2.incarnation.tw_at_far = self5.incarnation.tw_at_far) ∧ c2.incarnation.timers.ack = self5.incarnation.timers.ack ∧
        c2.incarnation.timers.idle = self5.incarnation.timers.idle ∧
        (c2.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        (c2.incarnation.send_cold.iw_sent = if plan.text > 0#u64 then
       if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
         if (self5.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
         then (TcpLayerTopTimersEmitSent.scIW self5 plan prev_max end1).iw_sent
         else self5.incarnation.send_cold.iw_sent
       else self5.incarnation.send_cold.iw_sent
     else self5.incarnation.send_cold.iw_sent) ∧
        c2.retrans.first_handoff = self5.retrans.first_handoff ∧
        c2.ecn.timer_hold = self5.ecn.timer_hold ∧
        c2.incarnation.last_keep_alive = self5.incarnation.last_keep_alive := by
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        have hs6_f : self6_t = { self5 with
              incarnation.cold_mask := self6_t.incarnation.cold_mask, incarnation.probe_answered := self6_t.incarnation.probe_answered,
              incarnation.retrans := self6_t.incarnation.retrans, incarnation.ecn := self6_t.incarnation.ecn, incarnation.send_cold := self6_t.incarnation.send_cold } ∧
            self6_t.incarnation.send_cold.rxt = self5.incarnation.send_cold.rxt ∧
            (self6_t.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (self5.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (self6_t.incarnation.probe_answered = self5.incarnation.probe_answered ∨
              (self5.incarnation.probe_answered = conn.Answered.Yes ∧ self6_t.incarnation.probe_answered = conn.Answered.No)) ∧
            self6_t.retrans.first_handoff = self5.retrans.first_handoff ∧
            self6_t.ecn.timer_hold = self5.ecn.timer_hold := by
          split at hs6_t
          · exact sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest } self6_t plan prev_max end1 now hs6_t
          · obtain rfl := ok_inj hs6_t; exact ⟨rfl, rfl, rfl, Or.inl rfl, rfl, rfl⟩
        have hs6_count : self6_t.incarnation.send_cold.iw_sent =
            if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
              if (self5.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
              then (TcpLayerTopTimersEmitSent.scIW self5 plan prev_max end1).iw_sent
              else self5.incarnation.send_cold.iw_sent
            else self5.incarnation.send_cold.iw_sent := by
          split at hs6_t
          · rw [ite_eq_left (by assumption)]
            exact (sent_cold_count iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest }
              self6_t plan prev_max end1 now hs6_t).trans (by
                split
                · exact scIW_count_congr _ _ plan prev_max end1 rfl
                · rfl)
          · rw [ite_eq_right (by assumption)]
            obtain rfl := ok_inj hs6_t
            rfl
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        refine ⟨by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], by rw [hs6_f.1], hs6_f.2.2.2.1,
          by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], by rw [hs6_f.1], by rw [hs6_f.1],
          by rw [hs6_f.1], hs6_f.2.1, by rw [hs6_f.1],
          ⟨by rw [hs6_f.1], by rw [hs6_f.1]⟩,
          by rw [hs6_f.1], by rw [hs6_f.1],
          hs6_f.2.2.1, by
            rw [ite_eq_left (by assumption)]
            exact hs6_count,
          hs6_f.2.2.2.2.1,
          hs6_f.2.2.2.2.2, by rw [hs6_f.1]⟩
      · obtain rfl := ok_inj htup2
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, by rw [ite_eq_right (by assumption)]; rfl, rfl, rfl, rfl⟩
    rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      i39_t, _, _, _, _, _, s4_t, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, rl1_t, _, _, es1_t, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [uncurry_apply_pair] at htup
    obtain ⟨⟨i56, s7, rl2, es2, b12⟩, hi56, htup⟩ := bind_ok_inv htup; simp only [uncurry_apply_pair] at htup
    have hs7 : s7 = s4_t := by tup_send_eq hi56
    subst s7
    obtain rfl := ok_inj htup
    dsimp only [tupToConn] at htup2_f ⊢
    have inner_timer : i39_t = self5.incarnation.timers.retransmit :=
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have allocated : (core.num.U64.saturating_add now rto).val =
        min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max := by
      rw [sat_add_val, rto_ms_val' iR iM eR eM self5 rto hrto_eq]
    have innerHold : es1_t.timer_hold = self5.ecn.timer_hold :=
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have timerPick :
        (i56 = self5.timers.retransmit ∨ i56 = core.num.U64.saturating_add now rto) ∧
        (end1 ≠ plan.seq → self5.timers.retransmit = seq.FAR →
          self5.ecn.timer_hold = false →
          i56 = core.num.U64.saturating_add now rto) ∧
        (self5.ecn.timer_hold = true → self5.timers.retransmit.val ≤ i56.val) ∧
        (self5.incarnation.timers.retransmit ≠ seq.FAR →
          self5.incarnation.timers.retransmit.val ≤ i56.val) ∧
        (end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
          self5.incarnation.send.una.val ≤ prev_max.val →
          (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
            plan.seq.val < prev_max.val) →
          i56 ≠ seq.FAR → (core.num.U64.saturating_add now rto).val ≤ i56.val) := by
      have innerMarker : rl1_t.first_handoff = self5.retrans.first_handoff :=
        htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      split at hi56
      · rename_i armedCond
        obtain ⟨⟨fh, deferred⟩, handoff, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨_, _, hi56⟩ := bind_ok_inv hi56
        obtain ⟨⟨origin, count, marker, r1, hold⟩, clock, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨⟨ecn, deadline⟩, select, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨⟨value, _⟩, write, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hi56)
        have holdRead : hold = es1_t := by
          cases deferred <;> simp only [Bool.false_eq_true, ↓reduceIte] at clock <;>
            split at clock <;> simp only [bind_ok] at clock <;>
            exact (congrArg (fun fields => fields.2.2.2.2) (ok_inj clock)).symm
        have ecnRead : ecn.timer_hold = self5.ecn.timer_hold := by
          have selectedEcn : ecn = hold := by
            cases deferred with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at select
              exact (Prod.mk.inj (ok_inj select)).1.symm
            | true =>
              simp only [↓reduceIte] at select
              split at select <;> simp only [bind_ok] at select <;>
                exact (Prod.mk.inj (ok_inj select)).1.symm
          rw [selectedEcn, holdRead, innerHold]
        have selected : (deadline = i39_t ∨ deadline = core.num.U64.saturating_add now rto) ∧
            (self5.ecn.timer_hold = false →
              deadline = core.num.U64.saturating_add now rto) := by
          cases observed : rl1_t.first_handoff <;> simp [observed] at handoff
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at select
            have eq := (Prod.mk.inj (ok_inj select)).2
            exact ⟨Or.inr eq.symm, fun _ => eq.symm⟩
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [↓reduceIte] at select
            split at select
            · rename_i held
              simp only [bind_ok] at select
              have eq := (Prod.mk.inj (ok_inj select)).2
              exact ⟨Or.inl eq.symm, fun notHeld =>
                Bool.noConfusion (notHeld.symm.trans (innerHold.symm.trans (holdRead ▸ held)))⟩
            · simp only [bind_ok] at select
              have eq := (Prod.mk.inj (ok_inj select)).2
              exact ⟨Or.inr eq.symm, fun _ => eq.symm⟩
        -- The deadline is now plus the RTO except for a deferred first segment under the hold.
        have selectedHeld : deadline = core.num.U64.saturating_add now rto ∨
            (deadline = i39_t ∧ self5.ecn.timer_hold = true ∧
              self5.retrans.first_handoff = .Deferred) := by
          cases observed : rl1_t.first_handoff <;> simp [observed] at handoff
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at select
            exact Or.inl (Prod.mk.inj (ok_inj select)).2.symm
          · obtain ⟨rfl, rfl⟩ := handoff
            simp only [↓reduceIte] at select
            split at select
            · rename_i held
              simp only [bind_ok] at select
              exact Or.inr ⟨(Prod.mk.inj (ok_inj select)).2.symm,
                innerHold.symm.trans (holdRead ▸ held), innerMarker.symm.trans observed⟩
            · simp only [bind_ok] at select
              exact Or.inl (Prod.mk.inj (ok_inj select)).2.symm
        -- A deferred first segment under the hold rearms only a stopped timer here.
        have heldFar : end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
            (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
              plan.seq.val < prev_max.val) →
            self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
            i39_t = seq.FAR := by
          intro _ atUna guard held deferredMark
          have lt := guard held deferredMark
          have armed := armedCond
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at armed
          rcases armed.2 with far | same
          · rw [inner_timer]; exact far
          · exfalso; rw [same, ← atUna] at lt; exact Nat.lt_irrefl _ lt
        split at write
        · rename_i update
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj write)
          refine ⟨selected.1.imp (·.trans inner_timer) id, fun _ _ => selected.2, ?_, ?_, ?_⟩
          · intro held
            have heldEcn : ecn.timer_hold = true := ecnRead.trans held
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true', heldEcn, Bool.true_eq_false, and_false, false_or] at update
            rw [← inner_timer]
            exact Nat.le_of_lt (update.resolve_left (fun h => h.2 trivial))
          · intro armedOld
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at update
            rcases update with ⟨far, _⟩ | later
            · exact absurd (inner_timer.symm.trans far) armedOld
            · rw [← inner_timer]; exact Nat.le_of_lt later
          · intro occ atUna _ guard notFar
            rcases selectedHeld with now_rto | ⟨kept, held, deferredMark⟩
            · rw [now_rto]
            · exfalso
              have far := heldFar occ atUna guard held deferredMark
              exact notFar (kept.trans far)
        · rename_i noUpdate
          obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj write)
          refine ⟨Or.inl inner_timer, fun _ far notHeld => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
          · simp [inner_timer, far, ecnRead, notHeld] at noUpdate
          · rw [inner_timer]
          · rw [inner_timer]
          · intro occ atUna _ guard notFar
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true', not_or, not_and, not_lt] at noUpdate
            rcases selectedHeld with now_rto | ⟨_, held, deferredMark⟩
            · rw [← now_rto]; exact noUpdate.2
            · exact absurd (heldFar occ atUna guard held deferredMark) notFar
      · rename_i noArm
        obtain ⟨⟨i50, b16⟩, hfast, hi56⟩ := bind_ok_inv hi56
        simp only [uncurry_apply_pair] at hi56
        have h1 : i50 = i56 := (Prod.mk.inj (ok_inj hi56)).1
        rw [← h1]
        -- the head-retransmission rearm: the later of the old deadline and now + RTO
        have hpick : (i50 = i39_t ∨ i50 = core.num.U64.saturating_add now rto) ∧
            i39_t.val ≤ i50.val := by
          split at hfast
          · simp only [lift, bind_ok] at hfast
            split at hfast
            · rename_i later
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact ⟨Or.inr rfl, Nat.le_of_lt later⟩
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact ⟨Or.inl rfl, Nat.le_refl _⟩
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
            exact ⟨Or.inl rfl, Nat.le_refl _⟩
        refine ⟨hpick.1.imp (·.trans inner_timer) id, fun occupied far _ => ?_, fun _ => ?_,
          fun _ => ?_, ?_⟩
        · simp [bne_iff_ne.mpr occupied, far] at noArm
        · rw [← inner_timer]; exact hpick.2
        · rw [← inner_timer]; exact hpick.2
        · intro occ atUna below _ _
          -- No rearm: the timer runs and SND.MAX was past SND.UNA, so this is the head resend.
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
            not_and, not_or] at noArm
          have notSame := (noArm occ).2
          have head : plan.seq.val < prev_max.val := by
            rw [atUna]
            have : self5.incarnation.send.una.val ≠ prev_max.val := fun e =>
              notSame (UScalar.eq_of_val_eq e.symm)
            omega
          split at hfast
          · simp only [lift, bind_ok] at hfast
            split at hfast
            · rename_i later
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact Nat.le_refl _
            · rename_i notLater
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfast)
              exact Nat.le_of_not_lt notLater
          · rename_i notHead
            exfalso; apply notHead
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
            exact ⟨⟨occ, atUna⟩, head⟩
    have timer_info :
        (i56 = self5.timers.retransmit ∨ i56.val =
          min (now.val + min self5.rtt.rto.val seq.FAR.val) U64.max) ∧
        (end1 ≠ plan.seq → self5.timers.retransmit = seq.FAR →
          self5.ecn.timer_hold = false →
          i56.val = min (now.val + min self5.rtt.rto.val seq.FAR.val) U64.max) ∧
        (self5.ecn.timer_hold = true → self5.timers.retransmit.val ≤ i56.val) ∧
        (self5.incarnation.timers.retransmit ≠ seq.FAR →
          self5.incarnation.timers.retransmit.val ≤ i56.val) ∧
        (end1 ≠ plan.seq → plan.seq = self5.incarnation.send.una →
          self5.incarnation.send.una.val ≤ prev_max.val →
          (self5.ecn.timer_hold = true → self5.retrans.first_handoff = .Deferred →
            plan.seq.val < prev_max.val) →
          i56 ≠ seq.FAR →
          min (now.val + min self5.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤ i56.val) :=
      ⟨timerPick.1.imp id (fun next => (congrArg UScalar.val next).trans allocated),
        (fun occupied far allowed => (congrArg UScalar.val (timerPick.2.1 occupied far allowed)).trans allocated),
        timerPick.2.2.1, timerPick.2.2.2.1,
        fun occ atUna below guard notFar => by
          rw [← allocated]; exact timerPick.2.2.2.2 occ atUna below guard notFar⟩
    have hi56_le : timerReached i56 now ≤ timerReached self5.incarnation.timers.retransmit now := by
      rcases timerPick.1 with kept | updated
      · rw [kept]
      · rw [updated, timerReached_sat_add_pos now rto hrto_pos]
        exact Nat.zero_le _
    exact ⟨⟨htup2_f.1, htup2_f.2.1, htup2_f.2.2.1, htup2_f.2.2.2.1,
      by cases s4_t; exact htup2_f.2.2.2.2.1,
      htup2_f.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hi56_le, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, timer_info, htup2_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · obtain rfl := ok_inj htup
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl⟩, rfl, rfl, rfl, le_refl _, rfl⟩, ⟨Or.inl rfl, ?_, fun _ => le_rfl, fun _ => le_rfl, ?_⟩, ?_⟩
    · rename_i no_step
      intro occupies was_far _
      simp [bne_iff_ne.mpr occupies, was_far] at no_step
    · rename_i no_step
      intro occ atUna below _ _
      exfalso; apply no_step
      by_cases same : prev_max = self5.incarnation.send.una
      · simp [bne_iff_ne.mpr occ, same]
      · have head : self5.incarnation.send.una < prev_max := by
          have : self5.incarnation.send.una.val ≠ prev_max.val := fun e =>
            same (UScalar.eq_of_val_eq e.symm)
          show self5.incarnation.send.una.val < prev_max.val
          omega
        have occ' : ¬ (end1.val = self5.incarnation.send.una.val) := fun e =>
          occ (by rw [atUna]; exact UScalar.eq_of_val_eq e)
        simp [atUna, head, occ']
    · rename_i no_step
      have no_text : ¬ plan.text > 0#u64 := by
        intro text
        apply no_step
        simp only [text, decide_true, Bool.true_or]
      rw [ite_eq_right no_text]
      rfl

/-- An armed SYN send preserves the existing retry clock and count
even when the native first-handoff marker is consumed by this send. -/
theorem sent_tup_keeps_armed_stall {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E) (noText : plan.text = 0#u64)
    (armed : row.incarnation.timers.retransmit ≠ seq.FAR)
    (unheld : row.incarnation.ecn.timer_hold = false)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).retrans.retry_since = row.retrans.retry_since ∧
      (tupToConn tuple).retrans.retransmissions = row.retrans.retransmissions := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  simp only [noText, noMore, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
  split at run
  · rename_i armRun
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    simp only [bind_ok, uncurry_apply_pair, armRun, ↓reduceIte, armed, unheld, decide_false,
      Bool.false_or, Bool.false_and, Bool.false_eq_true, lift] at run
    obtain ⟨⟨deadline, sendT, retrans, ecn, changed⟩, selected, run⟩ := bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := ok_inj run
    change retrans.retry_since = row.retrans.retry_since ∧ retrans.retransmissions = row.retrans.retransmissions
    cases marker : row.retrans.first_handoff
    all_goals
      simp only [marker, bind_ok, uncurry_apply_pair, armed, unheld, decide_false,
        Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift] at selected
      repeat' (split at selected <;> (try simp only [bind_ok, uncurry_apply_pair, lift] at selected))
      all_goals
        have eq := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj selected)).2).2).1
        rw [← eq]
        exact ⟨rfl, rfl⟩
  · obtain rfl := ok_inj run
    exact ⟨rfl, rfl⟩

/-- An unarmed control send initializes the native retry clock and count. -/
theorem sent_tup_starts_wire_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) (timerChanged : Bool)
    (tuple : SentTup B E) (noText : plan.text = 0#u64)
    (occupied : endSeq ≠ plan.seq) (unarmed : row.incarnation.timers.retransmit = seq.FAR)
    (stopped : prevMax = row.incarnation.send.una)
    (fresh : row.retrans.first_handoff = .None)
    (run : sentTupStep iR iM eR eM row plan endSeq prevMax now timerChanged = ok tuple) :
    (tupToConn tuple).incarnation.retrans.retry_since = now ∧
      (tupToConn tuple).incarnation.retrans.retransmissions = 0#u8 := by
  unfold sentTupStep at run
  have noMore : ¬ (0#u64 : U64) > 0#u64 := by decide
  have usesSpace : (endSeq != plan.seq) = true := bne_iff_ne.mpr occupied
  simp only [noText, noMore, usesSpace, unarmed, stopped, fresh, decide_false, decide_true,
    Bool.false_or, Bool.true_or, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    lift, bind_ok, uncurry_apply_pair] at run
  obtain ⟨_, _, result⟩ := bind_ok_inv run
  split at result <;> simp only [bind_ok, uncurry_apply_pair] at result
  all_goals split at result <;>
    (simp only [bind_ok, uncurry_apply_pair] at result; obtain rfl := ok_inj result; exact ⟨rfl, rfl⟩)

/-- The resend cursor and the timer resend end after the `plan.text > 0` block of
`output.Conn.sent`, including Limited Transmit and the initial-window early return. -/
theorem sent_tup_cursor {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc_in = ok tup) :
    let cp := tupToConn tup
    cp.incarnation.congestion.recovery = self5.incarnation.congestion.recovery ∧ cp.incarnation.send = self5.incarnation.send ∧
    cp.incarnation.resend = self5.incarnation.resend ∧ (plan.text = 0#u64 → cp.incarnation.cold_mask = self5.incarnation.cold_mask) ∧
    cp.incarnation.send_cold.timer_resent_end.val =
      (if 0 < plan.text.val ∧ textColdTail self5.incarnation.cold_mask then
        TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una self5.incarnation.send.iss plan.seq prev_max
          end1 self5.incarnation.send.window (plan.flags &&& arrive.SYN)
          (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
      else self5.incarnation.send_cold.timer_resent_end.val) := by
  unfold sentTupStep at htup
  split at htup
  · obtain ⟨_, _, htup⟩ := bind_ok_inv htup
    obtain ⟨tup2, htup2, htup⟩ := bind_ok_inv htup
    have htup2_c :
        let c2 := tupToConn tup2
        c2.incarnation.congestion.recovery = self5.incarnation.congestion.recovery ∧ c2.incarnation.send = self5.incarnation.send ∧
        c2.incarnation.resend = self5.incarnation.resend ∧ (plan.text = 0#u64 → c2.incarnation.cold_mask = self5.incarnation.cold_mask) ∧
        c2.incarnation.send_cold.timer_resent_end.val =
          (if 0 < plan.text.val ∧ textColdTail self5.incarnation.cold_mask then
            TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una self5.incarnation.send.iss plan.seq
              prev_max end1 self5.incarnation.send.window (plan.flags &&& arrive.SYN)
              (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
          else self5.incarnation.send_cold.timer_resent_end.val) := by
      split at htup2
      · rename_i hpos
        have hpos' : 0 < plan.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hpos
        obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        let before := { self5 with incarnation.send_cold.largest_flight_segment := largest }
        have hs6 : self6_t.incarnation.congestion = self5.incarnation.congestion ∧ self6_t.incarnation.send = self5.incarnation.send ∧
            self6_t.incarnation.resend = self5.incarnation.resend ∧
            self6_t.incarnation.send_cold.timer_resent_end.val =
              (if textColdTail self5.incarnation.cold_mask then
                TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold self5.incarnation.send.una self5.incarnation.send.iss plan.seq
                  prev_max end1 self5.incarnation.send.window (plan.flags &&& arrive.SYN)
                  (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)
              else self5.incarnation.send_cold.timer_resent_end.val) := by
          split at hs6_t
          · rename_i entered
            have frame := (sent_cold_fields iR iM eR eM before self6_t plan prev_max end1 now hs6_t).1
            refine ⟨by rw [frame], by rw [frame], by rw [frame], ?_⟩
            have tail := TcpLayerTopTimersEmitSent.sent_cold_timer_end_readback iR iM eR eM
              before self6_t plan prev_max end1 now hs6_t
            have frontier : before.incarnation.send_cold.timer_resent_end.val =
                self5.incarnation.send_cold.timer_resent_end.val := rfl
            rw [TcpLayerTopTimersEmitSent.timerResentEndAfter_congr frontier] at tail
            change _ = (if self5.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
                self5.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 then
              self5.incarnation.send_cold.timer_resent_end.val
            else TcpLayerTopTimersEmitSent.timerResentEndAfter self5.incarnation.send_cold
              self5.incarnation.send.una self5.incarnation.send.iss plan.seq prev_max end1 self5.incarnation.send.window
              (plan.flags &&& arrive.SYN)
              (match self5.incarnation.congestion.recovery with | .Timeout => true | _ => false)) at tail
            by_cases early : self5.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
                self5.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
            · rw [ite_eq_right (fun live => live.2 early)]
              rw [ite_eq_left early] at tail
              exact tail
            · rw [ite_eq_left ⟨entered, early⟩]
              rw [ite_eq_right early] at tail
              exact tail
          · rename_i skipped
            obtain rfl := ok_inj hs6_t
            rw [ite_eq_right (fun live => skipped live.1)]
            exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        obtain rfl := ok_inj htup2
        dsimp only [tupToConn]
        refine ⟨by rw [hs6.1], hs6.2.1, hs6.2.2.1,
          fun h0 => absurd hpos' (by simp [h0]), ?_⟩
        rw [hs6.2.2.2]
        by_cases htx : textColdTail self5.incarnation.cold_mask
        · rw [ite_eq_left htx, ite_eq_left ⟨hpos', htx⟩]
        · rw [ite_eq_right htx, ite_eq_right (fun hc => htx hc.2)]
      · rename_i hnpos
        have hnpos' : ¬ 0 < plan.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff] using hnpos
        obtain rfl := ok_inj htup2
        exact ⟨rfl, rfl, rfl, fun _ => rfl, (ite_eq_right (fun hc => hnpos' hc.1)).symm⟩
    rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, s4_t, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [uncurry_apply_pair] at htup
    obtain ⟨⟨_, s7, _, _, _⟩, hi56, htup⟩ := bind_ok_inv htup; simp only [uncurry_apply_pair] at htup
    have hs7 : s7 = s4_t := by tup_send_eq hi56
    subst s7
    obtain rfl := ok_inj htup
    dsimp only [tupToConn] at htup2_c ⊢
    exact ⟨htup2_c.1, by cases s4_t; exact htup2_c.2.1, htup2_c.2.2.1, htup2_c.2.2.2.1,
      htup2_c.2.2.2.2⟩
  · rename_i hno
    have hnpos : ¬ 0 < plan.text.val := fun hp => hno (by simp [TcpLayerTopTimersTickRow.uscalar_gt_iff, hp])
    obtain rfl := ok_inj htup
    exact ⟨rfl, rfl, rfl, fun _ => rfl, (ite_eq_right (fun hc => hnpos hc.1)).symm⟩

end TcpLayerTopTimersBurstSent
