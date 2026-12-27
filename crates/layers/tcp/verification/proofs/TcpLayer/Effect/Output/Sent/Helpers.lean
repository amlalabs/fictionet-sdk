import TcpLayer.Effect.Output.FinUnsent
import TcpLayer.Effect.Output.SentSynAck
import TcpLayer.CoreProofs.SentFlight

/-! # Helper definitions and translation lemmas for `Conn::sent` -/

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
  (!(!waitsWith self7 unsent || (self7.incarnation.send.max != self7.incarnation.send.una))) && decide (self7.incarnation.timers.persist = seq.FAR)
/-- With no text left and the FIN gone or not asked for, the persist timer stays off. -/
theorem sentNeedsPersistArm_of_done {self7 : conn.Conn B E} (done : finUnsent self7 = false) :
    sentNeedsPersistArm self7 0#u64 = false := by
  rw [sentNeedsPersistArm, waitsWith_eq_false.mpr ⟨rfl, done⟩]
  rfl
/-- Updated `timers.persist` when `sentNeedsPersistArm` is false. -/
def sentPersistNoArm (self7 : conn.Conn B E) (unsent : U64) : U64 :=
  if (!waitsWith self7 unsent || (self7.incarnation.send.max != self7.incarnation.send.una)) && (self7.incarnation.timers.persist != seq.FAR) then seq.FAR
  else self7.incarnation.timers.persist
/-- Updated `timer_changed` when `sentNeedsPersistArm` is false. -/
def sentPersistNoArmChanged (self7 : conn.Conn B E) (unsent : U64) (timerChanged2 : Bool) : Bool :=
  if (!waitsWith self7 unsent || (self7.incarnation.send.max != self7.incarnation.send.una)) && (self7.incarnation.timers.persist != seq.FAR) then true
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

def sentPack (c : conn.Conn B E) (tc : Bool) :=
  (c.incarnation.state, c.incarnation.ack_owed, c.incarnation.idle, c.incarnation.resend,
   c.incarnation.keep_alive_owed, c.incarnation.ts_recent, c.incarnation.cold_mask,
   c.incarnation.has_rx_ack_window, c.incarnation.last_rx_ack_window, c.incarnation.last_ack_sent,
   c.incarnation.last_send, c.incarnation.ends, c.incarnation.tx_base_sum, c.incarnation.tx_max_len,
   c.incarnation.agreed, c.incarnation.timers.retransmit, c.incarnation.timers.persist,
   c.incarnation.timers.time_wait, c.incarnation.timers.ack, c.incarnation.timers.idle,
   c.incarnation.timers.wake, c.incarnation.send, c.incarnation.recv, c.incarnation.congestion,
   c.incarnation.wait_v6,
   c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.rtt_config, c.incarnation.opened,
   c.incarnation.isn, c.incarnation.probes_unanswered, c.incarnation.probe_answered,
   c.incarnation.tw_at_far, c.incarnation.last_heard, c.incarnation.idle_timeout_from,
   c.incarnation.keep_alive_from,
   c.incarnation.last_keep_alive, c.incarnation.keep_alive_at,
   c.incarnation.user_timeout_at, c.incarnation.ended, c.incarnation.soft_error, c.incarnation.retrans,
   c.incarnation.karn, c.incarnation.challenge, c.incarnation.ecn, c.incarnation.send_cold,
   c.incarnation.recv_cold, c.incarnation.cc, c.incarnation.isn_chosen_at, c.recovery_exit,
   c.settings, c.next_rtt_config, c.orphaned, c.owes, c.changed, c.now, c.bound, c.listener_port, c.reset, c.generation, c.reports, c.reopen,
   c.sacked, c.flight, c.send_buffer, c.recv_buffer, c.early, tc)

theorem conn_eta (c : conn.Conn B E) :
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
        wait_v6 := c.incarnation.wait_v6,
        rtt := c.incarnation.rtt, min_rtt_sample := c.incarnation.min_rtt_sample, rtt_config := c.incarnation.rtt_config,
        opened := c.incarnation.opened, isn := c.incarnation.isn, probes_unanswered := c.incarnation.probes_unanswered,
        probe_answered := c.incarnation.probe_answered, tw_at_far := c.incarnation.tw_at_far,
        last_heard := c.incarnation.last_heard, idle_timeout_from := c.incarnation.idle_timeout_from,
        keep_alive_from := c.incarnation.keep_alive_from,
        last_keep_alive := c.incarnation.last_keep_alive,
        keep_alive_at := c.incarnation.keep_alive_at,
        user_timeout_at := c.incarnation.user_timeout_at, ended := c.incarnation.ended, soft_error := c.incarnation.soft_error,
        retrans := c.incarnation.retrans, karn := c.incarnation.karn, challenge := c.incarnation.challenge,
        ecn := c.incarnation.ecn, send_cold := c.incarnation.send_cold, recv_cold := c.incarnation.recv_cold,
        cc := c.incarnation.cc, isn_chosen_at := c.incarnation.isn_chosen_at },
      recovery_exit := c.recovery_exit, settings := c.settings, next_rtt_config := c.next_rtt_config, orphaned := c.orphaned, owes := c.owes, changed := c.changed,
      now := c.now, bound := c.bound, listener_port := c.listener_port, reset := c.reset, generation := c.generation, reports := c.reports,
      reopen := c.reopen, sacked := c.sacked, flight := c.flight, send_buffer := c.send_buffer,
      recv_buffer := c.recv_buffer, early := c.early } : conn.Conn B E) = c := rfl

def isNoResend : conn.Resend → Bool
  | .No => true
  | .First | .Lost => false

theorem isNoResend_no : isNoResend .No = true := rfl

theorem isNoResend_false {r : conn.Resend} (h : r ≠ .No) : isNoResend r = false := by
  cases r with | No => exact absurd rfl h | First | Lost => rfl

theorem with_stage0_flight_eq (c : conn.Conn B E) (f : flight.Flight E) :
    { c with
      incarnation := { c.incarnation with
        resend := c.incarnation.resend, agreed := c.incarnation.agreed,
        congestion := c.incarnation.congestion, wait_v6 := 0#u128 },
      flight := f } = { c with flight := f, incarnation.wait_v6 := 0#u128 } := rfl

theorem next_seq_step_eq (self4 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) :
    (if (endSeq != plan.seq) && (endSeq > self4.incarnation.send.next) then ok endSeq else ok self4.incarnation.send.next) =
    ok (sentNextSeq self4 plan endSeq) := (apply_ite ok _ _ _).symm

theorem ack_timer_step_eq (self4 : conn.Conn B E) (idle : Bool) :
    (if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true) else ok (self4.incarnation.timers.ack, idle)) =
    ok (seq.FAR, sentAckTimerChanged self4 idle) := by
  unfold sentAckTimerChanged
  by_cases h : self4.incarnation.timers.ack = seq.FAR <;> simp [h, bne_iff_ne]

theorem needs_retrans_eq (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) :
    (((plan.text > 0#u64) || ((endSeq != plan.seq) &&
      ((self5.incarnation.timers.retransmit = seq.FAR) || (self.incarnation.send.max = self5.incarnation.send.una)))) ||
      (((endSeq != plan.seq) && (plan.seq = self5.incarnation.send.una)) && (plan.seq < self.incarnation.send.max))) =
      sentNeedsRetrans self self5 plan endSeq := rfl

theorem text_persist_step_eq (selfCold : conn.Conn B E) (timerChanged : Bool) :
    (if selfCold.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
     else ok (selfCold.incarnation.timers.persist, timerChanged)) =
    ok (sentTextPersist selfCold, sentTextTimerChanged selfCold timerChanged) := by
  unfold sentTextPersist sentTextTimerChanged; cases selfCold.incarnation.timers.persist != seq.FAR <;> rfl

theorem una_since_step_eq (c1 c2 : Prop) [Decidable c1] [Decidable c2] (a b : U64) :
    (if c1 then (if c2 then ok a else ok b) else ok b) =
    ok (if c1 then (if c2 then a else b) else b) := by by_cases h1 : c1 <;> by_cases h2 : c2 <;> simp [h1, h2]

theorem none_retrans_step_eq {α β : Type} (c : Bool) (now r1 : U64) (r2 : U8) (r3 : Bool) (fh : α) (ecn : β) :
    (do
      let (i57, i58, b16) ← if c then ok (now, 0#u8, false) else ok (r1, r2, r3)
      ok (i57, i58, fh, b16, ecn)) =
    ok (if c then now else r1, if c then 0#u8 else r2, fh, if c then false else r3, ecn) := by
  cases c with
  | true => simp only [↓reduceIte, bind_ok]; rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]; rfl

theorem sent_arm_true_step_eq (self self5 selfMid : conn.Conn B E) (plan : output.Plan)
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

theorem sent_arm_false_step_eq (self self5 selfMid : conn.Conn B E) (plan : output.Plan)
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

theorem with_nagle_eq (c : conn.Conn B E) :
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

/-- The translated test that nothing waits, as a `Bool`. -/
theorem not_waits_or_eq (waits other : Bool) : ((¬ waits) || other) = (!waits || other) := by
  cases waits <;> rfl

theorem persist_no_arm_step_eq (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self7 : conn.Conn B E) (unsent now : U64) (timerChanged2 : Bool)
    (hna : sentNeedsPersistArm self7 unsent = false) :
    (if (¬ waitsWith self7 unsent) || (self7.incarnation.send.max != self7.incarnation.send.una)
      then if self7.incarnation.timers.persist != seq.FAR
           then ok (seq.FAR, true)
           else ok (self7.incarnation.timers.persist, timerChanged2)
      else if self7.incarnation.timers.persist = seq.FAR
           then do
             let i30 ← output.Conn.persist_ms iR iM eR eM self7
             ok (core.num.U64.saturating_add now i30, true)
           else ok (self7.incarnation.timers.persist, timerChanged2)) =
    ok (sentPersistNoArm self7 unsent, sentPersistNoArmChanged self7 unsent timerChanged2) := by
  rw [not_waits_or_eq]
  cases hc1 : !waitsWith self7 unsent || (self7.incarnation.send.max != self7.incarnation.send.una) with
  | true =>
    by_cases hpf : self7.incarnation.timers.persist = seq.FAR
    · simp [hc1, hpf, sentPersistNoArm, sentPersistNoArmChanged]
    · simp [hc1, bne_iff_ne.mpr hpf, sentPersistNoArm, sentPersistNoArmChanged]
  | false =>
    have hpf : self7.incarnation.timers.persist ≠ seq.FAR := by
      intro he; simp [sentNeedsPersistArm, hc1, he] at hna
    simp [hc1, hpf, sentPersistNoArm, sentPersistNoArmChanged]

end TranslationHelpers

end TcpEffect
