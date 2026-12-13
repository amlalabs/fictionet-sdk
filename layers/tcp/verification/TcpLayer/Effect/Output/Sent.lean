import FictionetLayerTcp.Groups.output_Conn_fin_unsent
import TcpLayer.Effect.Output.FinUnsent
import TcpLayer.Effect.Output.SentSynAck
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.CoreProofs.SentFlight
import Library

/-! # `Conn::sent`, the one place proofs read it

`sent` updates a connection row after transmitting `built` at `now` across ten stages:
0. Path-MTU retry repair (`SentRepairRun`),
1. Retransmission tracking (`SentResendRun`),
2. Idle tracking (`SentIdleRun`),
3. Sequence end and `FIN` (`SentEndRun`),
4. Karn RTT tracking (`SentKarnRun`),
5. Flight recording (`SentFlightRecordRun`),
6. Send pointers and ACK state (`SentAckRun`),
7. Payload cold tracking and retransmit timer (`SentRetransRun`),
8. Control `SYN`/`FIN` cold tracking (`SentSynFinColdRun`),
9. Tail persist, idle rearm, settle, `more_text`, and `owes` clearing (`SentTailRun`).

`sent_effect` states all outcomes as `SentRun`. This is the only file that unfolds `output.Conn.sent`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

section Helpers

variable {B E : Type}

/-- `1#u64` when `plan.flags` has `SYN`, else `0#u64`. -/
def sentHasSyn (plan : output.Plan) : U64 := core.convert.num.FromU64Bool.from ((sentSynFin plan &&& arrive.SYN) != 0#u8)
/-- `1#u64` when `plan.flags` has `FIN`, else `0#u64`. -/
def sentHasFin (plan : output.Plan) : U64 := core.convert.num.FromU64Bool.from ((sentSynFin plan &&& arrive.FIN) != 0#u8)
/-- Updated `send.next` after transmitting a segment spanning `[plan.seq, endSeq)`. -/
def sentNextSeq (self4 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) : U64 :=
  if (endSeq != plan.seq) && decide (endSeq > self4.incarnation.send.next) then endSeq else self4.incarnation.send.next
/-- Row with `send.next`, `send.max`, and `flight` updated when `ACK` is clear. -/
abbrev sentWithSend (self4 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) (f1 : flight.Flight E) : conn.Conn B E :=
  { self4 with
    incarnation := { self4.incarnation with
      send := { self4.incarnation.send with next := sentNextSeq self4 plan endSeq, max := sentMaxSeq self4 endSeq } },
    flight := f1 }
/-- Whether clearing the delayed-ACK timer changes the timer schedule. -/
def sentAckTimerChanged (self4 : conn.Conn B E) (idle : Bool) : Bool :=
  if self4.incarnation.timers.ack != seq.FAR then true else idle
theorem sentAckTimerChanged_eq_false (row : conn.Conn B E) (idle : Bool) :
    sentAckTimerChanged row idle = false ↔ row.incarnation.timers.ack = seq.FAR ∧ idle = false := by
  by_cases same : row.incarnation.timers.ack = seq.FAR <;> simp [sentAckTimerChanged, same]

/-- Row passed to `offered` when `ACK` is set and `SYN` is clear. -/
abbrev sentPreOffered (self4 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) (f1 : flight.Flight E) : conn.Conn B E :=
  { self4 with
    incarnation := { self4.incarnation with
      ack_owed := false, last_ack_sent := self4.incarnation.recv.next,
      timers := { self4.incarnation.timers with ack := seq.FAR },
      send := { self4.incarnation.send with next := sentNextSeq self4 plan endSeq, max := sentMaxSeq self4 endSeq },
      recv := { self4.incarnation.recv with unacknowledged := 0#u8 } },
    flight := f1 }
/-- Row passed to `offered_syn` after committing the SYN-ACK's congestion and ECN fields. -/
abbrev sentPreOfferedSyn (self4 : conn.Conn B E) (plan : output.Plan) (endSeq prevMax : U64)
    (f1 : flight.Flight E) : conn.Conn B E :=
  let row := sentPreOffered self4 plan endSeq f1
  let fields := sentSynAckFields row plan.seq prevMax
  { row with incarnation := { row.incarnation with
      congestion := { row.incarnation.congestion with cwnd := fields.1 },
      ecn := { row.incarnation.ecn with reduced_until := fields.2 },
      send_cold := { row.incarnation.send_cold with first_syn_ack := .Gone } } }
/-- Whether `Conn::sent` enters the payload-cold and retransmission-timer stage. -/
def sentNeedsRetrans (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) : Bool :=
  ((decide (plan.text > 0#u64) ||
    ((endSeq != plan.seq) && (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
       decide (self.incarnation.send.max = self5.incarnation.send.una)))) ||
    (((endSeq != plan.seq) && decide (plan.seq = self5.incarnation.send.una)) && decide (plan.seq < self.incarnation.send.max)))
/-- Cold-state flags checked before calling `sent_cold` on payload-carrying segments. -/
def sentColdPayloadMask : U8 := (conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED
/-- Row with `send_cold.largest_flight_segment` updated to `largest`. -/
abbrev sentWithLargest (self5 : conn.Conn B E) (largest : U64) : conn.Conn B E :=
  { self5 with incarnation := { self5.incarnation with
      send_cold := { self5.incarnation.send_cold with largest_flight_segment := largest } } }
/-- Updated `timers.persist` after the payload cold-tracking step. -/
def sentTextPersist (selfCold : conn.Conn B E) : U64 :=
  if selfCold.incarnation.timers.persist != seq.FAR then seq.FAR else selfCold.incarnation.timers.persist
/-- Updated `timer_changed` after the payload cold-tracking step. -/
def sentTextTimerChanged (selfCold : conn.Conn B E) (timerChanged : Bool) : Bool :=
  if selfCold.incarnation.timers.persist != seq.FAR then true else timerChanged
/-- Row after updating `last_send` and `timers.persist` in the payload step. -/
abbrev sentTextRow (selfCold : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { selfCold with incarnation := { selfCold.incarnation with
      last_send := now, timers := { selfCold.incarnation.timers with persist := sentTextPersist selfCold } } }
/-- Updated retransmission timer, limits, and timer-changed flag produced in Stage 6. -/
structure SentRetransArm where
  retransAt : U64
  retrans : conn.RetransLimits
  timerChanged : Bool
/-- Compute the updated retransmission timer, limits, and timer-changed flag in Stage 6. -/
def sentArmFields (self self5 selfMid : conn.Conn B E) (plan : output.Plan) (endSeq now rto : U64) (timerMid : Bool) : SentRetransArm :=
  let retrans0 := selfMid.incarnation.timers.retransmit
  let s5 := selfMid.incarnation.send; let rl1 := selfMid.incarnation.retrans; let es1 := selfMid.incarnation.ecn
  if (endSeq != plan.seq) && (decide (self5.incarnation.timers.retransmit = seq.FAR) || decide (self.incarnation.send.max = self5.incarnation.send.una)) then
    let firstDeferred := match rl1.first_handoff with | .None => false | .Deferred => true
    let unaSince := if self.incarnation.send.max = s5.una then (if endSeq > self.incarnation.send.max then now else rl1.una_since) else rl1.una_since
    let (retrySince, retransmissions, fh1, r1Advised) :=
      if firstDeferred then (rl1.retry_since, rl1.retransmissions,
        (if endSeq > self.incarnation.send.max then conn.FirstHandoff.None else rl1.first_handoff), rl1.r1_advised)
      else if (decide (retrans0 = seq.FAR) || es1.timer_hold) && decide (self.incarnation.send.max = s5.una) then (now, 0#u8, rl1.first_handoff, false)
      else (rl1.retry_since, rl1.retransmissions, rl1.first_handoff, rl1.r1_advised)
    let at1 := if firstDeferred then (if es1.timer_hold then retrans0 else core.num.U64.saturating_add now rto) else core.num.U64.saturating_add now rto
    let (retransAt, timerOut) := if (decide (retrans0 = seq.FAR) && (!es1.timer_hold)) || decide (at1 > retrans0) then (at1, true) else (retrans0, timerMid)
    { retransAt := retransAt,
      retrans := { rl1 with una_since := unaSince, retry_since := retrySince, retransmissions := retransmissions, first_handoff := fh1, r1_advised := r1Advised },
      timerChanged := timerOut }
  else if ((endSeq != plan.seq) && decide (plan.seq = self5.incarnation.send.una)) && decide (plan.seq < self.incarnation.send.max) then
    let at1 := core.num.U64.saturating_add now rto
    if at1 > retrans0 then { retransAt := at1, retrans := rl1, timerChanged := true } else { retransAt := retrans0, retrans := rl1, timerChanged := timerMid }
  else { retransAt := retrans0, retrans := rl1, timerChanged := timerMid }
/-- Row after applying `sentArmFields` to `selfMid`. -/
abbrev sentArmRow (self self5 selfMid : conn.Conn B E) (plan : output.Plan) (endSeq now rto : U64) (timerMid : Bool) : conn.Conn B E :=
  let arm := sentArmFields self self5 selfMid plan endSeq now rto timerMid
  { selfMid with incarnation := { selfMid.incarnation with timers := { selfMid.incarnation.timers with retransmit := arm.retransAt }, retrans := arm.retrans } }
/-- Whether the tail of `Conn::sent` arms the persist timer via `persist_ms`. -/
def sentNeedsPersistArm (self7 : conn.Conn B E) (unsent : U64) : Bool :=
  (!(decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una))) && decide (self7.incarnation.timers.persist = seq.FAR)
/-- Updated `timers.persist` when `sentNeedsPersistArm` is false. -/
def sentPersistNoArm (self7 : conn.Conn B E) (unsent : U64) : U64 :=
  if (decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una)) && (self7.incarnation.timers.persist != seq.FAR) then seq.FAR
  else self7.incarnation.timers.persist
/-- Updated `timer_changed` when `sentNeedsPersistArm` is false. -/
def sentPersistNoArmChanged (self7 : conn.Conn B E) (unsent : U64) (timerChanged2 : Bool) : Bool :=
  if (decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una)) && (self7.incarnation.timers.persist != seq.FAR) then true
  else timerChanged2
/-- Value of `more_text` when `unsent > 0` and `seq.reached` returns `persistDue`. -/
def sentMoreText (self9 : conn.Conn B E) (unsent : U64) (persistDue : Bool) : Bool :=
  (((decide (unsent ≥ self9.incarnation.agreed.send_mss) || (match self9.settings.nagle with | .On => false | .Off => true)) ||
    decide (self9.incarnation.send.next = self9.incarnation.send.una)) || persistDue)
/-- Whether `Conn::sent` clears `owes` at the end of a transmission: no more
text to go, nothing else owed, no path retry pending, and no FIN still to go
(`finUnsent`). -/
def sentClearsOwes (self9 : conn.Conn B E) (moreText : Bool) : Bool :=
  (!moreText) &&
    ((!self9.incarnation.ack_owed) &&
      (!(self9.flight.retry_end != 0#u64)) &&
      (match self9.incarnation.resend with | .No => true | _ => false) &&
      (!(match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true)) &&
      (match self9.reset with | .None => true | _ => false) &&
      (self9.incarnation.send.next != self9.incarnation.send.iss) &&
      !finUnsent self9)
/-- Final row returned by `Conn::sent`. -/
def sentFinalRow (self9 : conn.Conn B E) (moreText : Bool) : conn.Conn B E :=
  if sentClearsOwes self9 moreText then { self9 with owes := false } else self9
/-- Timer settlement sub-step in the tail of `Conn::sent`. -/
inductive SentSettleRun (self8 : conn.Conn B E) (timerChanged3 : Bool) : conn.Conn B E → Prop
  | settle {timers : conn.Timers} (changed : timerChanged3 = true) (settle_ok : conn.Timers.settle self8.incarnation.timers = ok timers) :
      SentSettleRun self8 timerChanged3 { self8 with incarnation := { self8.incarnation with timers := timers } }
  | unchanged (not_changed : timerChanged3 = false) : SentSettleRun self8 timerChanged3 self8
/-- `more_text` sub-step in the tail of `Conn::sent`. -/
inductive SentMoreTextRun (self9 : conn.Conn B E) (unsent : U64) : Bool → Prop
  | has_unsent {persistDue : Bool} (pos : unsent > 0#u64) (persist_due_ok : seq.reached self9.incarnation.timers.persist self9.now = ok persistDue) :
      SentMoreTextRun self9 unsent (sentMoreText self9 unsent persistDue)
  | no_unsent (zero : ¬ (unsent > 0#u64)) : SentMoreTextRun self9 unsent false

end Helpers

section TranslationHelpers

variable {B E : Type}

private def sentPack (c : conn.Conn B E) (tc : Bool) :=
  (c.incarnation.state, c.incarnation.ack_owed, c.incarnation.idle, c.incarnation.resend,
   c.incarnation.keep_alive_owed, c.incarnation.ts_recent, c.incarnation.cold_mask,
   c.incarnation.has_rx_ack_window, c.incarnation.last_rx_ack_window, c.incarnation.last_ack_sent,
   c.incarnation.last_send, c.incarnation.ends, c.incarnation.tx_base_sum, c.incarnation.tx_max_len,
   c.incarnation.agreed, c.incarnation.timers.retransmit, c.incarnation.timers.persist,
   c.incarnation.timers.time_wait, c.incarnation.timers.ack, c.incarnation.timers.idle,
   c.incarnation.timers.wake, c.incarnation.send, c.incarnation.recv, c.incarnation.congestion,
   c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.rtt_config, c.incarnation.opened,
   c.incarnation.isn, c.incarnation.probes_unanswered, c.incarnation.probe_answered,
   c.incarnation.tw_at_far, c.incarnation.last_heard, c.incarnation.keep_alive_from,
   c.incarnation.last_keep_alive, c.incarnation.outstanding_since, c.incarnation.keep_alive_at,
   c.incarnation.user_timeout_at, c.incarnation.soft_error, c.incarnation.wait_v6, c.incarnation.retrans,
   c.incarnation.karn, c.incarnation.challenge, c.incarnation.ecn, c.incarnation.send_cold,
   c.incarnation.recv_cold, c.incarnation.cc, c.incarnation.isn_chosen_at, c.recovery_exit,
   c.settings, c.next_rtt_config, c.orphaned, c.owes, c.changed, c.now, c.bound, c.listener_port, c.reset, c.generation, c.reports, c.reopen,
   c.sacked, c.flight, c.send_buffer, c.recv_buffer, c.early, tc)

private theorem conn_eta (c : conn.Conn B E) :
    ({
      incarnation := {
        state := c.incarnation.state, ack_owed := c.incarnation.ack_owed, idle := c.incarnation.idle,
        resend := c.incarnation.resend, keep_alive_owed := c.incarnation.keep_alive_owed,
        ts_recent := c.incarnation.ts_recent, cold_mask := c.incarnation.cold_mask,
        has_rx_ack_window := c.incarnation.has_rx_ack_window, last_rx_ack_window := c.incarnation.last_rx_ack_window,
        last_ack_sent := c.incarnation.last_ack_sent, last_send := c.incarnation.last_send,
        ends := c.incarnation.ends, tx_base_sum := c.incarnation.tx_base_sum, tx_max_len := c.incarnation.tx_max_len,
        agreed := c.incarnation.agreed, timers := {
          retransmit := c.incarnation.timers.retransmit, persist := c.incarnation.timers.persist,
          time_wait := c.incarnation.timers.time_wait, ack := c.incarnation.timers.ack,
          idle := c.incarnation.timers.idle, wake := c.incarnation.timers.wake },
        send := c.incarnation.send, recv := c.incarnation.recv, congestion := c.incarnation.congestion,
        rtt := c.incarnation.rtt, min_rtt_sample := c.incarnation.min_rtt_sample, rtt_config := c.incarnation.rtt_config,
        opened := c.incarnation.opened, isn := c.incarnation.isn, probes_unanswered := c.incarnation.probes_unanswered,
        probe_answered := c.incarnation.probe_answered, tw_at_far := c.incarnation.tw_at_far,
        last_heard := c.incarnation.last_heard, keep_alive_from := c.incarnation.keep_alive_from,
        last_keep_alive := c.incarnation.last_keep_alive,
        outstanding_since := c.incarnation.outstanding_since, keep_alive_at := c.incarnation.keep_alive_at,
        user_timeout_at := c.incarnation.user_timeout_at, soft_error := c.incarnation.soft_error,
        wait_v6 := c.incarnation.wait_v6,
        retrans := c.incarnation.retrans, karn := c.incarnation.karn, challenge := c.incarnation.challenge,
        ecn := c.incarnation.ecn, send_cold := c.incarnation.send_cold, recv_cold := c.incarnation.recv_cold,
        cc := c.incarnation.cc, isn_chosen_at := c.incarnation.isn_chosen_at },
      recovery_exit := c.recovery_exit, settings := c.settings, next_rtt_config := c.next_rtt_config, orphaned := c.orphaned, owes := c.owes, changed := c.changed,
      now := c.now, bound := c.bound, listener_port := c.listener_port, reset := c.reset, generation := c.generation, reports := c.reports,
      reopen := c.reopen, sacked := c.sacked, flight := c.flight, send_buffer := c.send_buffer,
      recv_buffer := c.recv_buffer, early := c.early } : conn.Conn B E) = c := rfl

private def isNoResend : conn.Resend → Bool
  | .No => true
  | .First | .Lost => false

private theorem isNoResend_no : isNoResend .No = true := rfl

private theorem isNoResend_false {r : conn.Resend} (h : r ≠ .No) : isNoResend r = false := by
  cases r with | No => exact absurd rfl h | First | Lost => rfl

private theorem with_stage0_flight_eq (c : conn.Conn B E) (f : flight.Flight E) :
    { c with
      incarnation := { c.incarnation with
        resend := c.incarnation.resend, agreed := c.incarnation.agreed,
        congestion := c.incarnation.congestion },
      flight := f } = { c with flight := f } := rfl

private theorem next_seq_step_eq (self4 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) :
    (if (endSeq != plan.seq) && (endSeq > self4.incarnation.send.next) then ok endSeq else ok self4.incarnation.send.next) =
    ok (sentNextSeq self4 plan endSeq) := (apply_ite ok _ _ _).symm

private theorem ack_timer_step_eq (self4 : conn.Conn B E) (idle : Bool) :
    (if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)) =
    ok (seq.FAR, sentAckTimerChanged self4 idle) := by
  unfold sentAckTimerChanged
  by_cases h : self4.incarnation.timers.ack = seq.FAR <;> simp [h, bne_iff_ne]

private theorem needs_retrans_eq (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) :
    (((plan.text > 0#u64) || ((endSeq != plan.seq) &&
      ((self5.incarnation.timers.retransmit = seq.FAR) || (self.incarnation.send.max = self5.incarnation.send.una)))) ||
      (((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) && (plan.seq < self.incarnation.send.max))) =
      sentNeedsRetrans self self5 plan endSeq := rfl

private theorem text_persist_step_eq (selfCold : conn.Conn B E) (timerChanged : Bool) :
    (if selfCold.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
     else ok (selfCold.incarnation.timers.persist, timerChanged)) =
    ok (sentTextPersist selfCold, sentTextTimerChanged selfCold timerChanged) := by
  unfold sentTextPersist sentTextTimerChanged; cases selfCold.incarnation.timers.persist != seq.FAR <;> rfl

private theorem una_since_step_eq (c1 c2 : Prop) [Decidable c1] [Decidable c2] (a b : U64) :
    (if c1 then (if c2 then ok a else ok b) else ok b) =
    ok (if c1 then (if c2 then a else b) else b) := by by_cases h1 : c1 <;> by_cases h2 : c2 <;> simp [h1, h2]

private theorem none_retrans_step_eq {α β : Type} (c : Bool) (now r1 : U64) (r2 : U8) (r3 : Bool) (fh : α) (ecn : β) :
    (do
      let (i57, i58, b16) ← if c then ok (now, 0#u8, false) else ok (r1, r2, r3)
      ok (i57, i58, fh, b16, ecn)) =
    ok (if c then now else r1, if c then 0#u8 else r2, fh, if c then false else r3, ecn) := by
  cases c with
  | true => simp only [↓reduceIte, bind_ok]; rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl

private theorem sent_arm_true_step_eq (self self5 selfMid : conn.Conn B E) (plan : output.Plan)
    (endSeq now rto : U64) (timerMid : Bool)
    (hcond : ((endSeq != plan.seq) && (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
      decide (self.incarnation.send.max = self5.incarnation.send.una))) = true)
    (fh : conn.FirstHandoff) (firstDeferred : Bool)
    (hfh : (firstDeferred = false ∧ fh = .None ∧ selfMid.incarnation.retrans.first_handoff = .None) ∨
      (firstDeferred = true ∧ fh = .Deferred ∧ selfMid.incarnation.retrans.first_handoff = .Deferred)) :
    (do
      let i54 ← (if self.incarnation.send.max = selfMid.incarnation.send.una
        then (if endSeq > self.incarnation.send.max then ok now else ok selfMid.incarnation.retrans.una_since)
        else ok selfMid.incarnation.retrans.una_since)
      let (i55, i56, fh1, b15, es3) ← if firstDeferred then do
          let fh2 ← if endSeq > self.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
          ok (selfMid.incarnation.retrans.retry_since, selfMid.incarnation.retrans.retransmissions,
            fh2, selfMid.incarnation.retrans.r1_advised, selfMid.incarnation.ecn)
        else do
          let (i57, i58, b16) ←
            if ((selfMid.incarnation.timers.retransmit = seq.FAR) || selfMid.incarnation.ecn.timer_hold) &&
                (self.incarnation.send.max = selfMid.incarnation.send.una)
            then ok (now, 0#u8, false)
            else ok (selfMid.incarnation.retrans.retry_since,
              selfMid.incarnation.retrans.retransmissions, selfMid.incarnation.retrans.r1_advised)
          ok (i57, i58, fh, b16, selfMid.incarnation.ecn)
      let (es4, at1) ← if firstDeferred then do
          let i57 ← if es3.timer_hold then ok selfMid.incarnation.timers.retransmit
            else ok (core.num.U64.saturating_add now rto)
          ok (es3, i57)
        else ok (es3, core.num.U64.saturating_add now rto)
      let (i57, b16) ←
        if ((selfMid.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
            (at1 > selfMid.incarnation.timers.retransmit)
        then ok (at1, true) else ok (selfMid.incarnation.timers.retransmit, timerMid)
      ok (i57, selfMid.incarnation.send, { selfMid.incarnation.retrans with
        una_since := i54, retry_since := i55, retransmissions := i56, first_handoff := fh1, r1_advised := b15 }, es4, b16)) =
    ok ((sentArmFields self self5 selfMid plan endSeq now rto timerMid).retransAt, selfMid.incarnation.send,
      (sentArmFields self self5 selfMid plan endSeq now rto timerMid).retrans, selfMid.incarnation.ecn,
      (sentArmFields self self5 selfMid plan endSeq now rto timerMid).timerChanged) := by
  unfold sentArmFields; simp only [hcond, ↓reduceIte]
  rcases hfh with ⟨rfl, rfl, hfh_eq⟩ | ⟨rfl, rfl, hfh_eq⟩
  · simp only [hfh_eq, Bool.false_eq_true, ↓reduceIte]
    rw [una_since_step_eq, bind_ok, none_retrans_step_eq, bind_ok]
    simp only [uncurry_apply_pair, bind_ok, decide_not, Bool.decide_eq_true]; rw [← apply_ite ok, bind_ok]
    cases ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) || selfMid.incarnation.ecn.timer_hold) &&
        decide (self.incarnation.send.max = selfMid.incarnation.send.una)) <;>
      cases (decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
        decide (core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit) <;> rfl
  · simp only [hfh_eq, ↓reduceIte]
    rw [una_since_step_eq, bind_ok, ← apply_ite ok, bind_ok]; simp only [uncurry_apply_pair, bind_ok]
    rw [← apply_ite ok, bind_ok]; simp only [uncurry_apply_pair, bind_ok, decide_not, Bool.decide_eq_true]
    rw [← apply_ite ok, bind_ok]
    cases (decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
      decide ((if selfMid.incarnation.ecn.timer_hold then selfMid.incarnation.timers.retransmit
        else core.num.U64.saturating_add now rto) > selfMid.incarnation.timers.retransmit) <;> rfl

private theorem sent_arm_false_step_eq (self self5 selfMid : conn.Conn B E) (plan : output.Plan)
    (endSeq now rto : U64) (timerMid : Bool)
    (hcond : ((endSeq != plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (self.incarnation.send.max = self5.incarnation.send.una))) = false) :
    (do let (i54, b15) ←
          if ((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) && (plan.seq < self.incarnation.send.max) then
            if core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit
            then ok (core.num.U64.saturating_add now rto, true) else ok (selfMid.incarnation.timers.retransmit, timerMid)
          else ok (selfMid.incarnation.timers.retransmit, timerMid)
        ok (i54, selfMid.incarnation.send, selfMid.incarnation.retrans, selfMid.incarnation.ecn, b15)) =
    ok ((sentArmFields self self5 selfMid plan endSeq now rto timerMid).retransAt, selfMid.incarnation.send,
      (sentArmFields self self5 selfMid plan endSeq now rto timerMid).retrans, selfMid.incarnation.ecn,
      (sentArmFields self self5 selfMid plan endSeq now rto timerMid).timerChanged) := by
  unfold sentArmFields; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  cases ((endSeq != plan.seq) && decide (plan.seq = self5.incarnation.send.una)) && decide (plan.seq < self.incarnation.send.max) with
  | true => simp only [↓reduceIte]; by_cases hat : core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit <;>
              (simp only [hat, ↓reduceIte, bind_ok]; rfl)
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl

private theorem with_nagle_eq (c : conn.Conn B E) :
    { c with settings := { c.settings with nagle := c.settings.nagle } } = c := rfl

/-- The last step of `Conn::sent` with no more text to go, once the path
retry, resend, keep-alive and reset marks are read (`b8` to `b11`), as the
translation writes it: the row, with `owes` cleared when `sentClearsOwes`. -/
theorem sent_final_owes_after_matches (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self9 : conn.Conn B E) (b8 b9 b10 b11 : Bool)
    (hb8 : b8 = (self9.flight.retry_end != 0#u64))
    (hb9 : b9 = match self9.incarnation.resend with | .No => true | _ => false)
    (hb10 : b10 = match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true)
    (hb11 : b11 = match self9.reset with | .None => true | _ => false) :
    (if (((((¬ self9.incarnation.ack_owed) && (¬ b8)) && b9) && (¬ b10)) && b11) &&
        (self9.incarnation.send.next != self9.incarnation.send.iss)
      then do
        let b12 ← output.Conn.fin_unsent iR iM eR eM
          { self9 with
              incarnation := { self9.incarnation with
                resend := self9.incarnation.resend,
                keep_alive_owed := self9.incarnation.keep_alive_owed },
              reset := self9.reset }
        if b12 then ok { self9 with
            incarnation := { self9.incarnation with
              resend := self9.incarnation.resend,
              keep_alive_owed := self9.incarnation.keep_alive_owed },
            reset := self9.reset }
        else ok { self9 with
            incarnation := { self9.incarnation with
              resend := self9.incarnation.resend,
              keep_alive_owed := self9.incarnation.keep_alive_owed },
            owes := false,
            reset := self9.reset }
      else ok { self9 with
          incarnation := { self9.incarnation with
            resend := self9.incarnation.resend,
            keep_alive_owed := self9.incarnation.keep_alive_owed },
          reset := self9.reset }) =
    ok (sentFinalRow self9 false) := by
  subst hb8 hb9 hb10 hb11
  have eta : ({ self9 with
      incarnation := { self9.incarnation with
        resend := self9.incarnation.resend,
        keep_alive_owed := self9.incarnation.keep_alive_owed },
      reset := self9.reset } : conn.Conn B E) = self9 := rfl
  have etaOwes : ({ self9 with
      incarnation := { self9.incarnation with
        resend := self9.incarnation.resend,
        keep_alive_owed := self9.incarnation.keep_alive_owed },
      owes := false,
      reset := self9.reset } : conn.Conn B E) = { self9 with owes := false } := rfl
  rw [eta, etaOwes, TcpEffect.fin_unsent_eq]
  unfold sentFinalRow sentClearsOwes
  cases ha : self9.incarnation.ack_owed <;> cases hr : self9.incarnation.resend <;>
    cases hk : self9.incarnation.keep_alive_owed <;> cases hs : self9.reset <;>
    cases hf : finUnsent self9 <;>
    by_cases hn : self9.incarnation.send.next = self9.incarnation.send.iss <;>
    by_cases hq : self9.flight.retry_end = 0#u64 <;>
    simp [hn, hq, bind_ok]

private theorem persist_no_arm_step_eq (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self7 : conn.Conn B E) (unsent now : U64) (timerChanged2 : Bool)
    (hna : sentNeedsPersistArm self7 unsent = false) :
    (if (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una)
      then if self7.incarnation.timers.persist != seq.FAR
           then ok (seq.FAR, true)
           else ok (self7.incarnation.timers.persist, timerChanged2)
      else if self7.incarnation.timers.persist = seq.FAR
           then do
             let i30 ← output.Conn.persist_ms iR iM eR eM self7
             ok (core.num.U64.saturating_add now i30, true)
           else ok (self7.incarnation.timers.persist, timerChanged2)) =
    ok (sentPersistNoArm self7 unsent, sentPersistNoArmChanged self7 unsent timerChanged2) := by
  cases hc1 : decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una) with
  | true =>
    by_cases hpf : self7.incarnation.timers.persist = seq.FAR
    · simp [hc1, hpf, sentPersistNoArm, sentPersistNoArmChanged]
    · simp [hc1, bne_iff_ne.mpr hpf, sentPersistNoArm, sentPersistNoArmChanged]
  | false =>
    have hpf : self7.incarnation.timers.persist ≠ seq.FAR := by
      intro he; simp [sentNeedsPersistArm, hc1, he] at hna
    simp [hc1, hpf, sentPersistNoArm, sentPersistNoArmChanged]

end TranslationHelpers

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Stage 1 of `Conn::sent`: updating retransmission tracking for `plan`. -/
inductive SentResendRun (self : conn.Conn B E) (plan : output.Plan) : conn.Conn B E → Prop
  | no_resend (no_resend : self.incarnation.resend = .No) : SentResendRun self plan self
  | resent_text {self1 : conn.Conn B E} (has_resend : self.incarnation.resend ≠ .No)
      (has_text : plan.text > 0#u64) (resent_ok : output.Conn.resent iR iM eR eM self plan.seq plan.text self.incarnation.send.max = ok self1) :
      SentResendRun self plan self1
  | waits (has_resend : self.incarnation.resend ≠ .No) (no_text : ¬ (plan.text > 0#u64))
      (waits_ok : output.Conn.resend_waits iR iM eR eM self plan = ok true) : SentResendRun self plan self
  | resent_empty {self1 : conn.Conn B E} (has_resend : self.incarnation.resend ≠ .No)
      (no_text : ¬ (plan.text > 0#u64)) (not_waits : output.Conn.resend_waits iR iM eR eM self plan = ok false)
      (resent_ok : output.Conn.resent iR iM eR eM self plan.seq plan.text self.incarnation.send.max = ok self1) :
      SentResendRun self plan self1
/-- Stage 2 of `Conn::sent`: checking `idle_on` and calling `idle_sent` when active. -/
inductive SentIdleRun (self1 : conn.Conn B E) (plan : output.Plan) (now : U64) : Bool → conn.Conn B E → Prop
  | on {self2 : conn.Conn B E} (idle_ok : alive.Conn.idle_on iR iM eR eM self1 = ok true)
      (idle_sent_ok : alive.Conn.idle_sent iR iM eR eM self1 plan now = ok self2) : SentIdleRun self1 plan now true self2
  | off (idle_ok : alive.Conn.idle_on iR iM eR eM self1 = ok false) : SentIdleRun self1 plan now false self1
/-- Stage 3 of `Conn::sent`: advancing `dataEnd` and `endSeq` across payload, `SYN`, and `FIN`, calling `after_fin_sent` on `FIN`. -/
inductive SentEndRun (self2 : conn.Conn B E) (plan : output.Plan) (header : Usize)
    (repairsFin : Bool) : conn.Conn B E → U64 → U64 → Prop
  | plain {dataEnd : U64} (no_syn_fin : sentSynFin plan = 0#u8) (text_end_ok : plan.seq + plan.text = ok dataEnd) :
      SentEndRun self2 plan header repairsFin self2 dataEnd dataEnd
  | syn_only {dataEnd synEnd endSeq : U64} (has_syn_fin : sentSynFin plan ≠ 0#u8) (no_fin : sentHasFin plan = 0#u64)
      (text_end_ok : plan.seq + plan.text = ok dataEnd) (syn_end_ok : dataEnd + sentHasSyn plan = ok synEnd)
      (end_ok : synEnd + sentHasFin plan = ok endSeq) : SentEndRun self2 plan header repairsFin self2 dataEnd endSeq
  | with_fin {dataEnd synEnd endSeq packetLen : U64} {f : flight.Flight E} {self3 : conn.Conn B E}
      (has_syn_fin : sentSynFin plan ≠ 0#u8) (has_fin : sentHasFin plan ≠ 0#u64)
      (text_end_ok : plan.seq + plan.text = ok dataEnd)
      (packet_len_ok : plan.text + UScalar.cast .U64 header = ok packetLen)
      (record_fin_ok : flight.Flight.record_fin eR eM self2.flight packetLen repairsFin = ok f)
      (after_fin_ok : output.Conn.after_fin_sent iR iM eR eM
        { self2 with incarnation.send.fin := .Sent dataEnd, flight := f } = ok self3)
      (syn_end_ok : dataEnd + sentHasSyn plan = ok synEnd) (end_ok : synEnd + sentHasFin plan = ok endSeq) :
      SentEndRun self2 plan header repairsFin self3 dataEnd endSeq
/-- Stage 4 of `Conn::sent`: updating Karn RTT tracking when sequence space advances. -/
inductive SentKarnRun (self3 : conn.Conn B E) (plan : output.Plan) (endSeq prevMax now : U64) : conn.Conn B E → Prop
  | karn {self4 : conn.Conn B E} (advances : endSeq ≠ plan.seq)
      (karn_ok : output.Conn.sent_karn iR iM eR eM self3 plan.seq endSeq prevMax now = ok self4) :
      SentKarnRun self3 plan endSeq prevMax now self4
  | skip (skip : endSeq = plan.seq) : SentKarnRun self3 plan endSeq prevMax now self3
/-- Stage 6 of `Conn::sent`: advancing `send.next`/`send.max`/`flight` and calling `offered_syn` or `offered` on `ACK`. -/
inductive SentAckRun (self4 : conn.Conn B E) (plan : output.Plan) (window : U16) (endSeq prevMax : U64)
    (f1 : flight.Flight E) (idle : Bool) : conn.Conn B E → Bool → Prop
  | no_ack (no_ack : (plan.flags &&& arrive.ACK) = 0#u8) :
      SentAckRun self4 plan window endSeq prevMax f1 idle (sentWithSend self4 plan endSeq f1) idle
  | ack_syn {self5 : conn.Conn B E} (has_ack : (plan.flags &&& arrive.ACK) ≠ 0#u8)
      (has_syn : (sentSynFin plan &&& arrive.SYN) ≠ 0#u8)
      (offered_ok : arrive.Conn.offered_syn iR iM eR eM (sentPreOfferedSyn self4 plan endSeq prevMax f1) window = ok self5) :
      SentAckRun self4 plan window endSeq prevMax f1 idle self5 (sentAckTimerChanged self4 idle)
  | ack {self5 : conn.Conn B E} (has_ack : (plan.flags &&& arrive.ACK) ≠ 0#u8)
      (no_syn : (sentSynFin plan &&& arrive.SYN) = 0#u8)
      (offered_ok : arrive.Conn.offered iR iM eR eM (sentPreOffered self4 plan endSeq f1) window = ok self5) :
      SentAckRun self4 plan window endSeq prevMax f1 idle self5 (sentAckTimerChanged self4 idle)
/-- Stage 6 of `Conn::sent`: updating cold-flight tracking, `last_send`, and the retransmission timer and limits. -/
inductive SentRetransRun (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq now : U64) (timerChanged : Bool) :
    conn.Conn B E → Bool → Prop
  | skip (no_retrans : sentNeedsRetrans self self5 plan endSeq = false) :
      SentRetransRun self self5 plan endSeq now timerChanged self5 timerChanged
  | empty {rto : U64} (needs_retrans : sentNeedsRetrans self self5 plan endSeq = true)
      (no_text : ¬ (plan.text > 0#u64)) (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto) :
      SentRetransRun self self5 plan endSeq now timerChanged (sentArmRow self self5 self5 plan endSeq now rto timerChanged)
        (sentArmFields self self5 self5 plan endSeq now rto timerChanged).timerChanged
  | text_hot {rto largest : U64} (has_text : plan.text > 0#u64) (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto)
      (largest_ok : seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text = ok largest)
      (not_cold : (self5.incarnation.cold_mask &&& sentColdPayloadMask) = 0#u8) :
      SentRetransRun self self5 plan endSeq now timerChanged
        (sentArmRow self self5 (sentTextRow (sentWithLargest self5 largest) now) plan endSeq now rto
          (sentTextTimerChanged (sentWithLargest self5 largest) timerChanged))
        (sentArmFields self self5 (sentTextRow (sentWithLargest self5 largest) now) plan endSeq now rto
          (sentTextTimerChanged (sentWithLargest self5 largest) timerChanged)).timerChanged
  | text_cold {rto largest : U64} {selfCold : conn.Conn B E}
      (has_text : plan.text > 0#u64) (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto)
      (largest_ok : seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text = ok largest)
      (is_cold : (self5.incarnation.cold_mask &&& sentColdPayloadMask) ≠ 0#u8)
      (cold_ok : output.Conn.sent_cold iR iM eR eM (sentWithLargest self5 largest) plan
        self.incarnation.send.max endSeq now = ok selfCold) :
      SentRetransRun self self5 plan endSeq now timerChanged
        (sentArmRow self self5 (sentTextRow selfCold now) plan endSeq now rto (sentTextTimerChanged selfCold timerChanged))
        (sentArmFields self self5 (sentTextRow selfCold now) plan endSeq now rto (sentTextTimerChanged selfCold timerChanged)).timerChanged
/-- Stage 7 of `Conn::sent`: calling `sent_cold` for pure control `SYN`/`FIN` segments when `COLD_TX` is set. -/
inductive SentSynFinColdRun (self6 : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64) : conn.Conn B E → Prop
  | cold {self7 : conn.Conn B E} (has_syn_fin : sentSynFin plan ≠ 0#u8) (no_text : plan.text = 0#u64)
      (cold_tx : (self6.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
      (cold_ok : output.Conn.sent_cold iR iM eR eM self6 plan prevMax endSeq now = ok self7) :
      SentSynFinColdRun self6 plan prevMax endSeq now self7
  | skip (skip : sentSynFin plan = 0#u8 ∨ plan.text ≠ 0#u64 ∨ (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
      SentSynFinColdRun self6 plan prevMax endSeq now self6
/-- Persist-timer sub-step in the tail of `Conn::sent`. -/
inductive SentPersistRun (self7 : conn.Conn B E) (unsent now : U64) (timerChanged2 : Bool) : U64 → Bool → Prop
  | no_arm (no_arm : sentNeedsPersistArm self7 unsent = false) :
      SentPersistRun self7 unsent now timerChanged2 (sentPersistNoArm self7 unsent) (sentPersistNoArmChanged self7 unsent timerChanged2)
  | arm {persistMs : U64} (needs_arm : sentNeedsPersistArm self7 unsent = true)
      (persist_ok : output.Conn.persist_ms iR iM eR eM self7 = ok persistMs) :
      SentPersistRun self7 unsent now timerChanged2 (core.num.U64.saturating_add now persistMs) true
/-- Idle-rearm sub-step in the tail of `Conn::sent`. -/
inductive SentIdleArmRun (self : conn.Conn B E) (idle : Bool) : conn.Conn B E → Prop
  | on {out : conn.Conn B E} (is_idle : idle = true) (arm_ok : alive.Conn.arm_idle iR iM eR eM self = ok out) :
      SentIdleArmRun self idle out
  | off (not_idle : idle = false) : SentIdleArmRun self idle self
/-- Stage 8 of `Conn::sent`: updating the persist timer, rearming idle, settling timers, `more_text`, and `owes`. -/
inductive SentTailRun (self7 : conn.Conn B E) (now : U64) (idle timerChanged2 : Bool) : conn.Conn B E → Prop
  | mk {unsent persistTimer : U64} {timerChanged3 moreText : Bool} {self8 self9 : conn.Conn B E}
      (unsent_ok : conn.Conn.unsent iR iM eR eM self7 = ok unsent)
      (persist_run : SentPersistRun iR iM eR eM self7 unsent now timerChanged2 persistTimer timerChanged3)
      (arm_idle_run : SentIdleArmRun iR iM eR eM
        { self7 with incarnation := { self7.incarnation with timers := { self7.incarnation.timers with persist := persistTimer } } }
        idle self8)
      (settle_run : SentSettleRun self8 timerChanged3 self9) (more_text_run : SentMoreTextRun self9 unsent moreText) :
      SentTailRun self7 now idle timerChanged2 (sentFinalRow self9 moreText)
/-- What a run of `Conn::sent` on `self` after transmitting `built` at `now` answers. -/
inductive SentRun (self : conn.Conn B E) (built : output.Built) (now : U64) : conn.Conn B E → Prop
  | mk {f0 f1 : flight.Flight E} {self1 self2 self3 self4 self5 self6 self7 out : conn.Conn B E}
      {dataEnd endSeq : U64} {idle timerChanged1 timerChanged2 : Bool}
      (repair_run : SentRepairRun eR eM self built.plan f0)
      (resend_run : SentResendRun iR iM eR eM { self with flight := f0 } built.plan self1)
      (idle_run : SentIdleRun iR iM eR eM self1 built.plan now idle self2)
      (end_run : SentEndRun iR iM eR eM self2 built.plan built.header
        (sentRepairsFin self built.plan) self3 dataEnd endSeq)
      (karn_run : SentKarnRun iR iM eR eM self3 built.plan endSeq self.incarnation.send.max now self4)
      (flight_record_run : SentFlightRecordRun eR eM self self4 built.plan dataEnd endSeq f1)
      (ack_run : SentAckRun iR iM eR eM self4 built.plan built.window endSeq self.incarnation.send.max f1 idle self5 timerChanged1)
      (retrans_run : SentRetransRun iR iM eR eM self self5 built.plan endSeq now timerChanged1 self6 timerChanged2)
      (syn_fin_cold_run : SentSynFinColdRun iR iM eR eM self6 built.plan self.incarnation.send.max endSeq now self7)
      (tail_run : SentTailRun iR iM eR eM self7 now idle timerChanged2 out) :
      SentRun self built now out

theorem sent_to_run {self : conn.Conn B E} {built : output.Built} {now : U64}
    {out : conn.Conn B E} (h : output.Conn.sent iR iM eR eM self built now = ok out) :
    SentRun iR iM eR eM self built now out := by
  unfold output.Conn.sent at h
  obtain ⟨dataEnd, hdata_end, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨r, a, cg, f0, repairsFin⟩, hrep, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl, rfl, hrep_run, rfl⟩ := sent_repair_step_to_run eR eM hdata_end hrep
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, hb1_eq, h⟩ := Library.bind_ok_inv h
  have hb1 : b1 = isNoResend self.incarnation.resend := by
    cases hres : self.incarnation.resend <;> (rw [hres, Result.ok.injEq] at hb1_eq; exact hb1_eq.symm)
  rw [hb1, with_stage0_flight_eq self f0] at h
  obtain ⟨self1, h1, h⟩ := Library.bind_ok_inv h
  have hres_run : SentResendRun iR iM eR eM { self with flight := f0 } built.plan self1 := by
    by_cases hno : self.incarnation.resend = .No
    · simp only [hno, isNoResend_no, ↓reduceIte, Result.ok.injEq] at h1
      subst h1; exact .no_resend hno
    · simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte] at h1
      by_cases htxt : built.plan.text > 0#u64
      · simp only [htxt, ↓reduceIte] at h1; exact .resent_text hno htxt h1
      · simp only [htxt, ↓reduceIte] at h1
        obtain ⟨b2, hb2, hc1⟩ := Library.bind_ok_inv h1
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hc1; exact .resent_empty hno htxt hb2 hc1
        | true => simp only [↓reduceIte, Result.ok.injEq] at hc1; subst hc1; exact .waits hno htxt hb2
  simp only [lift, bind_ok] at h
  obtain ⟨idle, hidle, h⟩ := Library.bind_ok_inv h
  obtain ⟨self2, hidle_sent, h⟩ := Library.bind_ok_inv h
  have hidle_run : SentIdleRun iR iM eR eM self1 built.plan now idle self2 := by
    cases idle with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hidle_sent; subst hidle_sent; exact .off hidle
    | true => simp only [↓reduceIte] at hidle_sent; exact .on hidle hidle_sent
  obtain ⟨⟨self3, endSeq⟩, hend, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hend_run : SentEndRun iR iM eR eM self2 built.plan built.header
        (sentRepairsFin self built.plan) self3 dataEnd endSeq := by
    by_cases hsf : sentSynFin built.plan = 0#u8
    · simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 from hsf, ↓reduceIte,
        Result.ok.injEq, Prod.mk.injEq] at hend
      obtain ⟨rfl, rfl⟩ := hend; exact .plain hsf hdata_end
    · simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) ≠ 0#u8 from hsf, ↓reduceIte] at hend
      obtain ⟨self4, hfin_step, hend1⟩ := Library.bind_ok_inv hend
      obtain ⟨i3, hi3, hend2⟩ := Library.bind_ok_inv hend1
      obtain ⟨end1, he1, hok⟩ := Library.bind_ok_inv hend2
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      by_cases hfin : sentHasFin built.plan = 0#u64
      · have hne := bne_eq_false_iff_eq.mpr hfin; simp only [sentHasFin, sentSynFin] at hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hfin_step
        subst hfin_step; exact .syn_only hsf hfin hdata_end hi3 he1
      · have hne := bne_iff_ne.mpr hfin; simp only [sentHasFin, sentSynFin] at hne
        simp only [hne, ↓reduceIte] at hfin_step
        obtain ⟨packetLen, hlen, hfin_step⟩ := Library.bind_ok_inv hfin_step
        obtain ⟨f, hrecord, hafter⟩ := Library.bind_ok_inv hfin_step
        exact .with_fin hsf hfin hdata_end hlen hrecord hafter hi3 he1
  obtain ⟨self4, hkarn, h⟩ := Library.bind_ok_inv h
  have hkarn_run : SentKarnRun iR iM eR eM self3 built.plan endSeq self.incarnation.send.max now self4 := by
    by_cases hadv : endSeq = built.plan.seq
    · simp only [hadv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hkarn
      subst hkarn; exact .skip hadv
    · simp only [bne_iff_ne.mpr hadv, ↓reduceIte] at hkarn; exact .karn hadv hkarn
  rw [next_seq_step_eq self4 built.plan endSeq, bind_ok] at h
  obtain ⟨⟨maxOut, f1⟩, hfrec, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, hfrec_run⟩ := sent_flight_record_to_run eR eM hfrec
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨self5, timerChanged1⟩, hack, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hack_run : SentAckRun iR iM eR eM self4 built.plan built.window endSeq self.incarnation.send.max f1 idle self5 timerChanged1 := by
    by_cases haf : (built.plan.flags &&& arrive.ACK) = 0#u8
    · simp only [bne_eq_false_iff_eq.mpr haf, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hack
      obtain ⟨rfl, rfl⟩ := hack; exact .no_ack haf
    · simp only [bne_iff_ne.mpr haf, ↓reduceIte] at hack
      rw [ack_timer_step_eq self4 idle, bind_ok] at hack; simp only [uncurry_apply_pair] at hack
      obtain ⟨c, hc, hok⟩ := Library.bind_ok_inv hack; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      by_cases hsf : (sentSynFin built.plan &&& arrive.SYN) = 0#u8
      · have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc; exact .ack haf hsf hc
      · have hne := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hne
        simp only [hne, ↓reduceIte] at hc
        rw [sentSynAckFields_eq iR iM eR eM (sentPreOffered self4 built.plan endSeq f1)
          built.plan.seq self.incarnation.send.max, bind_ok] at hc
        exact .ack_syn haf hsf hc
  obtain ⟨tuple, hretrans, h⟩ := Library.bind_ok_inv h
  have ⟨self6, timerChanged2, htuple, hretrans_run⟩ :
      ∃ self6 timerChanged2, tuple = sentPack self6 timerChanged2 ∧
        SentRetransRun iR iM eR eM self self5 built.plan endSeq now timerChanged1 self6 timerChanged2 := by
    rw [needs_retrans_eq] at hretrans
    cases hneed : sentNeedsRetrans self self5 built.plan endSeq with
    | false => simp only [hneed, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hretrans
               exact ⟨self5, timerChanged1, hretrans.symm, .skip hneed⟩
    | true =>
      simp only [hneed, ↓reduceIte] at hretrans
      obtain ⟨rto, hrto, hretrans1⟩ := Library.bind_ok_inv hretrans
      obtain ⟨tupleMid, hmid, hretrans2⟩ := Library.bind_ok_inv hretrans1
      have ⟨selfMid, timerMid, hmid_eq, harm_mk⟩ : ∃ selfMid timerMid,
          tupleMid = sentPack selfMid timerMid ∧
            SentRetransRun iR iM eR eM self self5 built.plan endSeq now timerChanged1
              (sentArmRow self self5 selfMid built.plan endSeq now rto timerMid)
              (sentArmFields self self5 selfMid built.plan endSeq now rto timerMid).timerChanged := by
        by_cases htxt : built.plan.text > 0#u64
        · simp only [htxt, ↓reduceIte] at hmid
          obtain ⟨largest, hlargest, hmid1⟩ := Library.bind_ok_inv hmid
          obtain ⟨selfCold, hcold, hmid2⟩ := Library.bind_ok_inv hmid1
          rw [text_persist_step_eq selfCold timerChanged1, bind_ok] at hmid2
          simp only [uncurry_apply_pair, Result.ok.injEq] at hmid2
          by_cases hc : (self5.incarnation.cold_mask &&& sentColdPayloadMask) = 0#u8
          · have hne := bne_eq_false_iff_eq.mpr hc; simp only [sentColdPayloadMask] at hne
            simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hcold; subst hcold
            have hm_eq : tupleMid = sentPack (sentTextRow (sentWithLargest self5 largest) now)
                (sentTextTimerChanged (sentWithLargest self5 largest) timerChanged1) := hmid2.symm
            exact ⟨_, _, hm_eq, .text_hot htxt hrto hlargest hc⟩
          · have hne := bne_iff_ne.mpr hc; simp only [sentColdPayloadMask] at hne
            simp only [hne, ↓reduceIte] at hcold
            have hm_eq : tupleMid = sentPack (sentTextRow selfCold now)
                (sentTextTimerChanged selfCold timerChanged1) := hmid2.symm
            exact ⟨_, _, hm_eq, .text_cold htxt hrto hlargest hc hcold⟩
        · simp only [htxt, ↓reduceIte, Result.ok.injEq] at hmid
          have hm_eq : tupleMid = sentPack self5 timerChanged1 := hmid.symm
          exact ⟨self5, timerChanged1, hm_eq, .empty hneed htxt hrto⟩
      subst hmid_eq; simp only [sentPack, uncurry_apply_pair] at hretrans2
      cases hcond : ((endSeq != built.plan.seq) &&
          (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
            decide (self.incarnation.send.max = self5.incarnation.send.una))) with
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hretrans2
        rw [sent_arm_false_step_eq self self5 selfMid built.plan endSeq now rto timerMid hcond,
          bind_ok] at hretrans2
        simp only [uncurry_apply_pair, Result.ok.injEq] at hretrans2
        have hr_eq : tuple = sentPack (sentArmRow self self5 selfMid built.plan endSeq now rto timerMid)
            (sentArmFields self self5 selfMid built.plan endSeq now rto timerMid).timerChanged := hretrans2.symm
        exact ⟨_, _, hr_eq, harm_mk⟩
      | true =>
        simp only [hcond, ↓reduceIte] at hretrans2
        cases hfh : selfMid.incarnation.retrans.first_handoff with
        | None =>
          rw [hfh, bind_ok, uncurry_apply_pair] at hretrans2
          rw [sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerMid hcond
            .None false (Or.inl ⟨rfl, rfl, hfh⟩), bind_ok] at hretrans2
          simp only [uncurry_apply_pair, Result.ok.injEq] at hretrans2
          have hr_eq : tuple = sentPack (sentArmRow self self5 selfMid built.plan endSeq now rto timerMid)
              (sentArmFields self self5 selfMid built.plan endSeq now rto timerMid).timerChanged := hretrans2.symm
          exact ⟨_, _, hr_eq, harm_mk⟩
        | Deferred =>
          rw [hfh, bind_ok, uncurry_apply_pair] at hretrans2
          rw [sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerMid hcond
            .Deferred true (Or.inr ⟨rfl, rfl, hfh⟩), bind_ok] at hretrans2
          simp only [uncurry_apply_pair, Result.ok.injEq] at hretrans2
          have hr_eq : tuple = sentPack (sentArmRow self self5 selfMid built.plan endSeq now rto timerMid)
              (sentArmFields self self5 selfMid built.plan endSeq now rto timerMid).timerChanged := hretrans2.symm
          exact ⟨_, _, hr_eq, harm_mk⟩
  subst htuple; simp only [sentPack, uncurry_apply_pair] at h; rw [conn_eta self6] at h
  obtain ⟨self7, hsf_cold, h⟩ := Library.bind_ok_inv h
  have hsf_cold_run :
      SentSynFinColdRun iR iM eR eM self6 built.plan self.incarnation.send.max endSeq now self7 := by
    by_cases hsf : sentSynFin built.plan = 0#u8
    · have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsf_cold
      subst hsf_cold; exact .skip (Or.inl hsf)
    · have hne := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hne
      simp only [hne, ↓reduceIte] at hsf_cold
      by_cases htxt0 : built.plan.text = 0#u64
      · simp only [htxt0, ↓reduceIte] at hsf_cold
        by_cases hctx : (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
        · simp only [bne_eq_false_iff_eq.mpr hctx, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsf_cold
          subst hsf_cold; exact .skip (Or.inr (Or.inr hctx))
        · simp only [bne_iff_ne.mpr hctx, ↓reduceIte] at hsf_cold; exact .cold hsf htxt0 hctx hsf_cold
      · simp only [htxt0, ↓reduceIte, Result.ok.injEq] at hsf_cold; subst hsf_cold; exact .skip (Or.inr (Or.inl htxt0))
  obtain ⟨unsent, hunsent, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨persistTimer, timerChanged3⟩, hpersist, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hpersist_run :
      SentPersistRun iR iM eR eM self7 unsent now timerChanged2 persistTimer timerChanged3 := by
    cases hpa : sentNeedsPersistArm self7 unsent with
    | true =>
      have hpa' := hpa
      simp only [sentNeedsPersistArm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpa
      obtain ⟨hc1, hc2⟩ := hpa; simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2] at hpersist
      obtain ⟨pMs, hpMs, hok⟩ := Library.bind_ok_inv hpersist
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok; exact .arm hpa' hpMs
    | false =>
      rw [persist_no_arm_step_eq iR iM eR eM self7 unsent now timerChanged2 hpa,
        Result.ok.injEq, Prod.mk.injEq] at hpersist
      obtain ⟨rfl, rfl⟩ := hpersist; exact .no_arm hpa
  obtain ⟨self8, harm, h⟩ := Library.bind_ok_inv h
  have harm_run : SentIdleArmRun iR iM eR eM
      { self7 with incarnation := { self7.incarnation with
          timers := { self7.incarnation.timers with persist := persistTimer } } } idle self8 := by
    cases idle with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at harm; subst harm; exact .off rfl
    | true => simp only [↓reduceIte] at harm; exact .on rfl harm
  obtain ⟨self9, hsettle, h⟩ := Library.bind_ok_inv h
  have hsettle_run : SentSettleRun self8 timerChanged3 self9 := by
    cases timerChanged3 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsettle; subst hsettle; exact .unchanged rfl
    | true =>
      simp only [↓reduceIte] at hsettle; obtain ⟨t1, ht1, hok⟩ := Library.bind_ok_inv hsettle
      have hok' := Library.ok_inj hok; subst hok'; exact .settle rfl ht1
  obtain ⟨⟨self10, moreText⟩, hmore, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have ⟨hmore_run, hself10⟩ : SentMoreTextRun self9 unsent moreText ∧ self10 = self9 := by
    by_cases hpos : unsent > 0#u64
    · simp only [hpos, ↓reduceIte] at hmore
      obtain ⟨⟨nag, bnag⟩, hnag_eq, hmore⟩ := Library.bind_ok_inv hmore
      simp only [uncurry_apply_pair] at hmore
      have ⟨hnag, hbnag⟩ : nag = self9.settings.nagle ∧
          bnag = (match self9.settings.nagle with | .On => false | .Off => true) := by
        cases hnag_v : self9.settings.nagle <;>
          · rw [hnag_v] at hnag_eq; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hnag_eq; exact ⟨h1.symm, h2.symm⟩
      rw [hnag, hbnag] at hmore
      obtain ⟨b9, hb9, hok⟩ := Library.bind_ok_inv hmore; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      rw [with_nagle_eq self9]; exact ⟨.has_unsent hpos hb9, rfl⟩
    · simp only [hpos, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hmore
      obtain ⟨rfl, rfl⟩ := hmore; exact ⟨.no_unsent hpos, rfl⟩
  rw [hself10] at h
  cases moreText with
  | true =>
    simp only [↓reduceIte] at h
    have hout : sentFinalRow self9 true = out := by
      rw [← Library.ok_inj h]
      simp [sentFinalRow, sentClearsOwes]
    subst hout
    exact .mk hrep_run hres_run hidle_run hend_run hkarn_run hfrec_run hack_run hretrans_run hsf_cold_run
      (.mk hunsent hpersist_run harm_run hsettle_run hmore_run)
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [flight_has_retry_eq, bind_ok] at h
  obtain ⟨⟨r9, b9⟩, hrm, h⟩ := Library.bind_ok_inv h
  have ⟨hr9, hb9⟩ : r9 = self9.incarnation.resend ∧
      b9 = (match self9.incarnation.resend with | .No => true | _ => false) := by
    cases hr_v : self9.incarnation.resend <;> (rw [hr_v] at hrm; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hrm; exact ⟨h1.symm, h2.symm⟩)
  obtain ⟨⟨ka1, b10⟩, hkam, h⟩ := Library.bind_ok_inv h
  have ⟨hka1, hb10⟩ : ka1 = self9.incarnation.keep_alive_owed ∧
      b10 = (match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
    cases hka_v : self9.incarnation.keep_alive_owed <;> (rw [hka_v] at hkam; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hkam; exact ⟨h1.symm, h2.symm⟩)
  obtain ⟨⟨r10, b11⟩, hrsm, h⟩ := Library.bind_ok_inv h
  have ⟨hr10, hb11⟩ : r10 = self9.reset ∧
      b11 = (match self9.reset with | .None => true | _ => false) := by
    cases hrs_v : self9.reset <;> (rw [hrs_v] at hrsm; obtain ⟨h1, h2⟩ := Library.ok_pair_inj hrsm; exact ⟨h1.symm, h2.symm⟩)
  simp only [uncurry_apply_pair] at h
  rw [hr9, hka1, hr10, sent_final_owes_after_matches iR iM eR eM self9 _ b9 b10 b11 rfl hb9 hb10 hb11] at h
  have hout := Library.ok_inj h; subst hout
  exact .mk hrep_run hres_run hidle_run hend_run hkarn_run hfrec_run hack_run hretrans_run hsf_cold_run
    (.mk hunsent hpersist_run harm_run hsettle_run hmore_run)

private inductive SentRetransMid {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self self5 self6 : conn.Conn B E) (plan : output.Plan) (endSeq now : U64)
    (timerChanged1 timerChanged2 : Bool) : Prop where
  | mk {rto : U64} {selfMid : conn.Conn B E} {timerMid : Bool}
      (rto_ok : conn.Conn.rto_ms iR iM eR eM self5 = ok rto)
      (mid_eq : (if plan.text > 0#u64 then do
          let i53 ← seq.max64 self5.incarnation.send_cold.largest_flight_segment plan.text
          let self6 ←
            if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8
            then output.Conn.sent_cold iR iM eR eM (sentWithLargest self5 i53) plan self.incarnation.send.max endSeq now
            else ok (sentWithLargest self5 i53)
          let (i57, b14) ← if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
            else ok (self6.incarnation.timers.persist, timerChanged1)
          ok (sentPack { self6 with incarnation := { self6.incarnation with
              last_send := now, timers := { self6.incarnation.timers with persist := i57 } } } b14)
        else ok (sentPack self5 timerChanged1)) = ok (sentPack selfMid timerMid))
      (self6_eq : self6 = sentArmRow self self5 selfMid plan endSeq now rto timerMid)
      (tc2_eq : timerChanged2 = (sentArmFields self self5 selfMid plan endSeq now rto timerMid).timerChanged) :
      SentRetransMid iR iM eR eM self self5 self6 plan endSeq now timerChanged1 timerChanged2

private theorem sent_retrans_mid_of_run {self self5 self6 : conn.Conn B E} {plan : output.Plan}
    {endSeq now : U64} {timerChanged1 timerChanged2 : Bool}
    (hretrans : SentRetransRun iR iM eR eM self self5 plan endSeq now timerChanged1 self6 timerChanged2)
    (hnot_skip : sentNeedsRetrans self self5 plan endSeq = true) :
    SentRetransMid iR iM eR eM self self5 self6 plan endSeq now timerChanged1 timerChanged2 := by
  cases hretrans with
  | skip hnr => rw [hnr] at hnot_skip; cases hnot_skip
  | empty _ htxt hrto => exact .mk hrto (by simp only [htxt, ↓reduceIte]) rfl rfl
  | text_hot htxt hrto hlargest hc =>
    have hne := bne_eq_false_iff_eq.mpr hc; simp only [sentColdPayloadMask] at hne
    exact .mk hrto (by simp only [htxt, ↓reduceIte, hlargest, bind_ok, hne, Bool.false_eq_true, text_persist_step_eq, uncurry_apply_pair]) rfl rfl
  | text_cold htxt hrto hlargest hc hcold =>
    have hne := bne_iff_ne.mpr hc; simp only [sentColdPayloadMask] at hne
    exact .mk hrto (by simp only [htxt, ↓reduceIte, hlargest, bind_ok, hne, hcold, text_persist_step_eq, uncurry_apply_pair]) rfl rfl

theorem sent_of_run {self : conn.Conn B E} {built : output.Built} {now : U64}
    {out : conn.Conn B E} (run : SentRun iR iM eR eM self built now out) :
    output.Conn.sent iR iM eR eM self built now = ok out := by
  unfold output.Conn.sent
  match run with
  | .mk (f0 := f0) (f1 := f1) (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4)
      (self5 := self5) (self6 := self6) (self7 := self7) (dataEnd := dataEnd) (endSeq := endSeq)
      (idle := idle) (timerChanged1 := timerChanged1) (timerChanged2 := timerChanged2)
      hrep hres hidle hend hkarn hfrec hack hretrans hsf_cold
      (.mk (unsent := unsent) (persistTimer := persistTimer) (timerChanged3 := timerChanged3)
        (moreText := moreText) (self8 := self8) (self9 := self9)
        hunsent hpersist harm hsettle hmore) =>
    have hde : built.plan.seq + built.plan.text = ok dataEnd := by
      match hend with | .plain _ hde | .syn_only _ _ hde _ _ | .with_fin _ _ hde _ _ _ _ _ => exact hde
    rw [hde, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (sent_repair_step_of_run eR eM hde hrep)).trans ?_
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (isNoResend self.incarnation.resend))).trans ?_
    · cases self.incarnation.resend <;> rfl
    rw [bind_ok, with_stage0_flight_eq self f0]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self1)).trans ?_
    · match hres with
      | .no_resend hno =>
        have hno' : self.incarnation.resend = .No := hno
        simp only [hno', isNoResend_no, ↓reduceIte]
      | .resent_text hno htxt hrc => simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte, htxt, hrc]
      | .waits hno htxt hw => simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte, htxt, hw, bind_ok]
      | .resent_empty hno htxt hnw hrc => simp only [isNoResend_false hno, Bool.false_eq_true, ↓reduceIte, htxt, hnw, bind_ok, hrc]
    rw [bind_ok]; simp only [lift, bind_ok]
    have ⟨hidle_eq, his_eq⟩ : alive.Conn.idle_on iR iM eR eM self1 = ok idle ∧
        (if idle = true then alive.Conn.idle_sent iR iM eR eM self1 built.plan now else ok self1) = ok self2 := by
      match hidle with | .on hi hsent => exact ⟨hi, by simp [hsent]⟩ | .off hi => exact ⟨hi, by simp⟩
    rw [hidle_eq, bind_ok, his_eq, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self3, endSeq))).trans ?_
    · match hend with
      | .plain hsf _ => simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) = 0#u8 from hsf, ↓reduceIte]
      | .syn_only hsf hfin _ hse he =>
        have hne := bne_eq_false_iff_eq.mpr hfin; simp only [sentHasFin, sentSynFin] at hne he; simp only [sentHasSyn, sentSynFin] at hse
        simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) ≠ 0#u8 from hsf, ↓reduceIte, bind_ok, hne, Bool.false_eq_true, hse, he]
      | .with_fin hsf hfin _ plen hrecord haf hse he =>
        have hne := bne_iff_ne.mpr hfin; simp only [sentHasFin, sentSynFin] at hne he; simp only [sentHasSyn, sentSynFin] at hse
        simp only [show built.plan.flags &&& (arrive.SYN ||| arrive.FIN) ≠ 0#u8 from hsf, ↓reduceIte, bind_ok, hne, plen, hrecord, haf, hse, he]
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self4)).trans ?_
    · match hkarn with
      | .karn hadv hk => simp only [bne_iff_ne.mpr hadv, ↓reduceIte, hk]
      | .skip heq => simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok, next_seq_step_eq self4 built.plan endSeq, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (sent_flight_record_of_run eR eM hfrec)).trans ?_
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self5, timerChanged1))).trans ?_
    · match hack with
      | .no_ack haf => simp only [bne_eq_false_iff_eq.mpr haf, Bool.false_eq_true, ↓reduceIte]
      | .ack_syn haf hsf hof =>
        have hne := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hne
        simp only [bne_iff_ne.mpr haf, ↓reduceIte, ack_timer_step_eq, bind_ok, uncurry_apply_pair, hne]
        rw [sentSynAckFields_eq iR iM eR eM (sentPreOffered self4 built.plan endSeq f1)
          built.plan.seq self.incarnation.send.max, bind_ok]
        simp only [uncurry_apply_pair, hof, bind_ok]
      | .ack haf hsf hof =>
        have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne
        simp only [bne_iff_ne.mpr haf, ↓reduceIte, ack_timer_step_eq, bind_ok, uncurry_apply_pair, hne, Bool.false_eq_true, hof]
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (sentPack self6 timerChanged2))).trans ?_
    · rw [needs_retrans_eq]
      by_cases hneed : sentNeedsRetrans self self5 built.plan endSeq = true
      · cases sent_retrans_mid_of_run iR iM eR eM hretrans hneed with
        | @mk rto selfMid timerMid hrto_ok hmid_eq hself6_eq htc2_eq =>
          dsimp only [sentPack] at hmid_eq
          simp only [hneed, ↓reduceIte, hrto_ok, bind_ok, hmid_eq, uncurry_apply_pair]; rw [hself6_eq, htc2_eq]
          cases hcond : ((endSeq != built.plan.seq) &&
              (decide (self5.incarnation.timers.retransmit = seq.FAR) || decide (self.incarnation.send.max = self5.incarnation.send.una))) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [sent_arm_false_step_eq self self5 selfMid built.plan endSeq now rto timerMid hcond, bind_ok]; rfl
          | true =>
            simp only [↓reduceIte]
            cases hfh : selfMid.incarnation.retrans.first_handoff with
            | None =>
              rw [bind_ok, uncurry_apply_pair, sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerMid hcond .None false (Or.inl ⟨rfl, rfl, hfh⟩), bind_ok]; rfl
            | Deferred =>
              rw [bind_ok, uncurry_apply_pair, sent_arm_true_step_eq self self5 selfMid built.plan endSeq now rto timerMid hcond .Deferred true (Or.inr ⟨rfl, rfl, hfh⟩), bind_ok]; rfl
      · have hnr := Bool.eq_false_iff.mpr hneed
        cases hretrans with
        | skip _ => simp only [hnr, Bool.false_eq_true, ↓reduceIte]; rfl
        | empty h1 _ _ => rw [h1] at hnr; cases hnr
        | text_hot htxt _ _ _ | text_cold htxt _ _ _ _ =>
          have h1 : sentNeedsRetrans self self5 built.plan endSeq = true := by simp [sentNeedsRetrans, htxt]
          rw [h1] at hnr; cases hnr
    rw [bind_ok]; simp only [sentPack, uncurry_apply_pair]; rw [conn_eta self6]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self7)).trans ?_
    · match hsf_cold with
      | .cold hsf htxt0 hctx hcold =>
        have hsf' := bne_iff_ne.mpr hsf; simp only [sentSynFin] at hsf'
        simp only [hsf', ↓reduceIte, htxt0, bne_iff_ne.mpr hctx, hcold]
      | .skip (Or.inl hsf) =>
        have hne := bne_eq_false_iff_eq.mpr hsf; simp only [sentSynFin] at hne; simp only [hne, Bool.false_eq_true, ↓reduceIte]
      | .skip (Or.inr (Or.inl htxt0)) =>
        cases (built.plan.flags &&& (arrive.SYN ||| arrive.FIN) != 0#u8) <;> simp only [Bool.false_eq_true, ↓reduceIte, htxt0]
      | .skip (Or.inr (Or.inr hctx)) =>
        cases (built.plan.flags &&& (arrive.SYN ||| arrive.FIN) != 0#u8) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true => simp only [↓reduceIte]; by_cases htxt0 : built.plan.text = 0#u64
                  · simp only [htxt0, ↓reduceIte, bne_eq_false_iff_eq.mpr hctx, Bool.false_eq_true]
                  · simp only [htxt0, ↓reduceIte]
    rw [bind_ok, hunsent, bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (persistTimer, timerChanged3))).trans ?_
    · match hpersist with
      | .arm hpa hpMs =>
        simp only [sentNeedsPersistArm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpa
        obtain ⟨hc1, hc2⟩ := hpa; simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2, hpMs, bind_ok]
      | .no_arm hna => exact persist_no_arm_step_eq iR iM eR eM self7 unsent now timerChanged2 hna
    rw [bind_ok]; simp only [uncurry_apply_pair]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self8)).trans ?_
    · match harm with | .on hi ha => simp only [hi, ↓reduceIte, ha] | .off hni => simp only [hni, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok self9)).trans ?_
    · match hsettle with | .settle hc hs => simp only [hc, ↓reduceIte, hs, bind_ok] | .unchanged hnc => simp only [hnc, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok]
    refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9, moreText))).trans ?_
    · match hmore with
      | .has_unsent hpos hpd =>
        simp only [hpos, ↓reduceIte]
        refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.settings.nagle, match self9.settings.nagle with | .On => false | .Off => true))).trans ?_
        · cases self9.settings.nagle <;> rfl
        rw [bind_ok]; simp only [uncurry_apply_pair]; rw [with_nagle_eq self9, hpd, bind_ok]; rfl
      | .no_unsent hzero => simp only [hzero, ↓reduceIte]
    rw [bind_ok]; simp only [uncurry_apply_pair]
    cases moreText with
    | true => simp [sentFinalRow, sentClearsOwes]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [flight_has_retry_eq, bind_ok]
      refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.incarnation.resend, match self9.incarnation.resend with | .No => true | _ => false))).trans ?_
      · cases self9.incarnation.resend <;> rfl
      rw [bind_ok]; simp only [uncurry_apply_pair]
      refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.incarnation.keep_alive_owed, match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true))).trans ?_
      · cases self9.incarnation.keep_alive_owed <;> rfl
      rw [bind_ok]; simp only [uncurry_apply_pair]
      refine (congrArg (fun r => Aeneas.Std.bind r _) (?_ : _ = ok (self9.reset, match self9.reset with | .None => true | _ => false))).trans ?_
      · cases self9.reset <;> rfl
      rw [bind_ok]; simp only [uncurry_apply_pair]
      exact sent_final_owes_after_matches iR iM eR eM self9 _ _ _ _ rfl rfl rfl rfl

/-- The effect lemma of `Conn::sent`, the only proof that unfolds it. -/
theorem sent_effect (self : conn.Conn B E) (built : output.Built) (now : U64)
    (out : conn.Conn B E) :
    output.Conn.sent iR iM eR eM self built now = ok out ↔
      SentRun iR iM eR eM self built now out :=
  ⟨sent_to_run iR iM eR eM, sent_of_run iR iM eR eM⟩

/-- `SentRun` is deterministic. -/
theorem SentRun.det {self : conn.Conn B E} {built : output.Built} {now : U64}
    {r1 r2 : conn.Conn B E}
    (h1 : SentRun iR iM eR eM self built now r1)
    (h2 : SentRun iR iM eR eM self built now r2) : r1 = r2 := by
  have e1 := sent_of_run iR iM eR eM h1
  have e2 := sent_of_run iR iM eR eM h2
  rw [e1, Result.ok.injEq] at e2
  exact e2

end TcpEffect
