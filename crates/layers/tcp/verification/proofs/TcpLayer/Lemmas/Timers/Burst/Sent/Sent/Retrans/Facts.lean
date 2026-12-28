import TcpLayer.Effect.Output.Sent.ArmHandoff
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Retrans.Mid

/-! # The text and timer step of `sent`: the fields it keeps, its timer and the sender cursor -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {self row sent : conn.Conn B E} {plan : output.Plan} {endSeq now : U64} {changed changed' : Bool}

/-- The fields the text and timer step writes; every other field is the row's. -/
theorem sent_retrans_frame
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent = { row with
      incarnation.cold_mask := sent.incarnation.cold_mask
      incarnation.last_send := sent.incarnation.last_send
      incarnation.timers.retransmit := sent.incarnation.timers.retransmit
      incarnation.probe_answered := sent.incarnation.probe_answered
      incarnation.retrans := sent.incarnation.retrans
      incarnation.ecn := sent.incarnation.ecn
      incarnation.send_cold := sent.incarnation.send_cold } := by
  rcases sent_mid run with ⟨_, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · rfl
  · rw [kept.frame]

/-- A send with text stamps the time of the last text. -/
theorem sent_retrans_last_send
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent.incarnation.last_send =
      if plan.text > 0#u64 then now else row.incarnation.last_send := by
  rcases sent_mid run with ⟨skipped, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · rw [ite_eq_right]
    intro text
    exact Bool.noConfusion (skipped.symm.trans
      ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inl text)))
  · exact kept.last_send

open Classical in
/-- What the written deadline is, from the test that picks it. -/
private theorem written_deadline {start una max next old midAt written : U64}
    {mark midMark : conn.FirstHandoff} {held midHeld : Bool} {arms head : Prop}
    (arming : arms ↔ endSeq ≠ start ∧ (old = seq.FAR ∨ max = una))
    (resending : head ↔ endSeq ≠ start ∧ start = una ∧ start < max)
    (picked : written =
      if arms then
        let next := if midMark = .Deferred ∧ midHeld = true then midAt else next
        if (midAt = seq.FAR ∧ midHeld = false) ∨ next > midAt then next else midAt
      else if head ∧ next > midAt then next
      else midAt)
    (sameAt : midAt = old) (sameMark : midMark = mark) (sameHold : midHeld = held)
    (unreached : timerReached next now = 0) :
    timerReached written now ≤ timerReached old now ∧
    (written = old ∨ written.val = next.val) ∧
    (endSeq ≠ start → old = seq.FAR → held = false → written.val = next.val) ∧
    (held = true → old.val ≤ written.val) ∧
    (old ≠ seq.FAR → old.val ≤ written.val) ∧
    (endSeq ≠ start → start = una → una.val ≤ max.val →
      (held = true → mark = .Deferred → start.val < max.val) →
      written ≠ seq.FAR → next.val ≤ written.val) := by
  subst sameAt sameMark sameHold
  have lt : ∀ a b : U64, a < b ↔ a.val < b.val := fun a b => UScalar.lt_equiv a b
  have same : max.val = una.val → max = una := UScalar.eq_of_val_eq
  simp only [gt_iff_lt, lt] at picked resending
  grind

/-- The retransmission deadline after the step, over the row's own fields. -/
theorem sent_retrans_deadline (rto : 1000 ≤ row.incarnation.rtt.rto.val)
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    timerReached sent.incarnation.timers.retransmit now ≤
      timerReached row.incarnation.timers.retransmit now ∧
    (sent.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∨
      sent.incarnation.timers.retransmit.val =
        min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
    (endSeq ≠ plan.seq → row.incarnation.timers.retransmit = seq.FAR →
      row.ecn.timer_hold = false →
      sent.incarnation.timers.retransmit.val =
        min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) U64.max) ∧
    (row.ecn.timer_hold = true → row.timers.retransmit.val ≤ sent.timers.retransmit.val) ∧
    (row.incarnation.timers.retransmit ≠ seq.FAR →
      row.incarnation.timers.retransmit.val ≤ sent.incarnation.timers.retransmit.val) ∧
    (endSeq ≠ plan.seq → plan.seq = row.incarnation.send.una →
      row.incarnation.send.una.val ≤ self.incarnation.send.max.val →
      (row.ecn.timer_hold = true → row.retrans.first_handoff = .Deferred →
        plan.seq.val < self.incarnation.send.max.val) →
      sent.incarnation.timers.retransmit ≠ seq.FAR →
      min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) U64.max ≤
        sent.incarnation.timers.retransmit.val) := by
  have needs := TcpEffect.sentNeedsRetrans_iff self row plan endSeq
  rcases sent_mid run with ⟨skipped, rfl⟩ | ⟨wait, mid, changedMid, waitRun, kept, rfl⟩
  · have idle : ¬ (plan.text > 0#u64 ∨ TcpEffect.SentArms self sent plan endSeq ∨
        TcpEffect.SentHead self sent plan endSeq) := fun some =>
      Bool.noConfusion (skipped.symm.trans (needs.mpr some))
    simp only [TcpEffect.SentArms, TcpEffect.SentHead, not_or, not_and] at idle
    refine ⟨Nat.le_refl _, .inl rfl, fun used far _ => absurd far (idle.2.1 used).1,
      fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun used atUna below _ _ => ?_⟩
    have notMax := (idle.2.1 used).2
    refine absurd ?_ (idle.2.2 used atUna)
    rw [atUna]
    exact Nat.lt_of_le_of_ne below fun same => notMax (UScalar.eq_of_val_eq same.symm)
  · have waitVal := TcpEffect.rto_ms_val iR iM eR eM row wait waitRun
    have waits : 0 < wait.val := by
      have far : 1000 ≤ seq.FAR.val := by rw [seq.FAR_val]; decide
      omega
    have next : (core.num.U64.saturating_add now wait).val =
        min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) U64.max := by
      rw [sat_add_val, waitVal]
    have unreached := timerReached_sat_add_pos now wait waits
    have deadline : mid.incarnation.timers.retransmit = row.incarnation.timers.retransmit := by
      rw [kept.frame]
    have written := TcpEffect.sentArmFields_retransAt self row mid plan endSeq now wait changedMid
    rw [← next]
    exact written_deadline .rfl .rfl written deadline kept.first_handoff kept.timer_hold unreached

/-- The step keeps the ECN hold on the timer. -/
theorem sent_retrans_hold
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold := by
  rcases sent_mid run with ⟨_, rfl⟩ | ⟨_, _, _, _, kept, rfl⟩
  · rfl
  · exact kept.timer_hold

/-- The step starts the probe clock only for sequence space, where no clock of a segment sent again runs. -/
theorem sent_retrans_since
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent.incarnation.retrans.probe_since = row.incarnation.retrans.probe_since ∨
      plan.seq.val < endSeq.val ∧ TcpEffect.NoResendClock row ∧ sent.incarnation.retrans.probe_since = now := by
  rcases sent_mid run with ⟨_, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · exact .inl rfl
  · have clock := (TcpEffect.sentArmFields_probe self row mid plan endSeq now rto changedMid).1
    exact kept.probe_since.imp clock.trans (And.imp_right (And.imp_right clock.trans))

/-- New sequence space takes the first handover's mark away. -/
theorem sent_retrans_handoff
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff ∨
      self.incarnation.send.max < endSeq ∧ sent.incarnation.retrans.first_handoff = .None := by
  rcases sent_mid run with ⟨_, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · exact .inl rfl
  · have mark := TcpEffect.sentArmFields_handoff self row mid plan endSeq now rto changedMid
    by_cases arms : TcpEffect.SentArms self row plan endSeq ∧ endSeq > self.incarnation.send.max
    · exact .inr ⟨arms.2, mark.trans (ite_eq_left arms)⟩
    · exact .inl ((mark.trans (ite_eq_right arms)).trans kept.first_handoff)

/-- The step keeps an owed probe owed. -/
theorem sent_retrans_owed
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent.incarnation.retrans.probe_owed = row.incarnation.retrans.probe_owed := by
  rcases sent_mid run with ⟨_, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · rfl
  · exact (TcpEffect.sentArmFields_probe self row mid plan endSeq now rto changedMid).2.2.2.trans (congrArg (·.probe_owed) kept.retrans)

/-- The text step's own fields after the step. -/
theorem sent_retrans_cold_fields
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt ∧
    (sent.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (sent.incarnation.probe_answered = row.incarnation.probe_answered ∨
      (row.incarnation.probe_answered = conn.Answered.Yes ∧
        sent.incarnation.probe_answered = conn.Answered.No)) ∧
    sent.incarnation.send_cold.iw_sent = if plan.text > 0#u64 then
      if (row.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
        if (row.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
        then (TcpLayerTopTimersEmitSent.scIW row plan self.incarnation.send.max endSeq).iw_sent
        else row.incarnation.send_cold.iw_sent
      else row.incarnation.send_cold.iw_sent
    else row.incarnation.send_cold.iw_sent := by
  rcases sent_mid run with ⟨skipped, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · refine ⟨rfl, rfl, .inl rfl, (ite_eq_right fun text => ?_).symm⟩
    exact Bool.noConfusion (skipped.symm.trans
      ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inl text)))
  · exact ⟨kept.rxt, kept.deferred_bit, kept.probe_answered, kept.initial_window_count⟩

private theorem not_arms (skipped : TcpEffect.sentNeedsRetrans self row plan endSeq = false) :
    ¬ TcpEffect.SentArms self row plan endSeq := fun arms =>
  Bool.noConfusion (skipped.symm.trans
    ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inr (.inl arms))))

open Classical in
/-- The wire clock starts again when a send arms the timer with nothing outstanding and goes past
SND.MAX. -/
theorem sent_retrans_una_since
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    sent.incarnation.retrans.una_since =
      if TcpEffect.SentArms self row plan endSeq ∧
          self.incarnation.send.max = row.incarnation.send.una ∧
          endSeq > self.incarnation.send.max then now
      else row.incarnation.retrans.una_since := by
  rcases sent_mid run with ⟨skipped, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · exact (ite_eq_right fun arms => not_arms skipped arms.1).symm
  · have una : mid.incarnation.send.una = row.incarnation.send.una := by rw [kept.frame]
    have clock : mid.incarnation.retrans.una_since = row.incarnation.retrans.una_since := by
      rw [kept.retrans]
    rw [← una, ← clock]
    exact TcpEffect.sentArmFields_unaSince self row mid plan endSeq now rto changedMid

open Classical in
/-- The retry clock, its count and the R1 mark start again when a send arms the timer, nothing
was outstanding, the timer was stopped or held, and the first segment was not deferred. -/
theorem sent_retrans_retry
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    (sent.incarnation.retrans.retry_since, sent.incarnation.retrans.retransmissions,
        sent.incarnation.retrans.r1_advised) =
      if TcpEffect.SentArms self row plan endSeq ∧
          row.incarnation.retrans.first_handoff = .None ∧
          (row.incarnation.timers.retransmit = seq.FAR ∨ row.incarnation.ecn.timer_hold = true) ∧
          self.incarnation.send.max = row.incarnation.send.una then (now, 0#u8, false)
      else (row.incarnation.retrans.retry_since, row.incarnation.retrans.retransmissions,
        row.incarnation.retrans.r1_advised) := by
  rcases sent_mid run with ⟨skipped, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · exact (ite_eq_right fun arms => not_arms skipped arms.1).symm
  · have una : mid.incarnation.send.una = row.incarnation.send.una := by rw [kept.frame]
    have deadline : mid.incarnation.timers.retransmit = row.incarnation.timers.retransmit := by
      rw [kept.frame]
    have clocks : (mid.incarnation.retrans.retry_since, mid.incarnation.retrans.retransmissions,
          mid.incarnation.retrans.r1_advised) =
        (row.incarnation.retrans.retry_since, row.incarnation.retrans.retransmissions,
          row.incarnation.retrans.r1_advised) := by rw [kept.retrans]
    have retry := TcpEffect.sentArmFields_retry self row mid plan endSeq now rto changedMid
    have advised := TcpEffect.sentArmFields_advised self row mid plan endSeq now rto changedMid
    rw [← una, ← deadline, ← kept.first_handoff, ← kept.timer_hold, ← clocks]
    split
    · rename_i fresh
      rw [ite_eq_left fresh] at retry advised
      exact congr (congrArg _ (Prod.mk.inj retry).1)
        (congr (congrArg _ (Prod.mk.inj retry).2) advised)
    · rename_i kept
      rw [ite_eq_right kept] at retry advised
      exact congr (congrArg _ (Prod.mk.inj retry).1)
        (congr (congrArg _ (Prod.mk.inj retry).2) advised)

/-- The sender cursor and the timer resend end after the step, with Limited Transmit and the
early return of the initial window. -/
theorem sent_retrans_cursor
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    (plan.text = 0#u64 → sent.incarnation.cold_mask = row.incarnation.cold_mask) ∧
    sent.incarnation.send_cold.timer_resent =
      (if 0 < plan.text.val ∧ textColdTail row.incarnation.cold_mask then
        TcpLayerTopTimersEmitSent.timerResentAfter row.incarnation.send_cold
          row.incarnation.send.una row.incarnation.send.iss plan.seq self.incarnation.send.max
          endSeq row.incarnation.send.window (plan.flags &&& arrive.SYN)
          (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false)
      else row.incarnation.send_cold.timer_resent) := by
  rcases sent_mid run with ⟨skipped, rfl⟩ | ⟨rto, mid, changedMid, _, kept, rfl⟩
  · refine ⟨fun _ => rfl, (ite_eq_right fun live => ?_).symm⟩
    exact Bool.noConfusion (skipped.symm.trans
      ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inl live.1)))
  · refine ⟨fun noText => ?_, kept.timer_resent⟩
    obtain rfl := kept.no_text (by rw [noText]; decide)
    rfl

end TcpLayerTopTimersBurstSent
