import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.Sent.ArmFields
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields

/-! # The text step of `sent`: the row before its retransmission timer is armed

`TcpEffect.SentRetransRun` first records the text sent and then arms the timer.
`sent_mid` names the row between the two, and says what the text step kept. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What the text step of `sent` keeps of `row`, and what it writes to the
initial-window count, the timer resend end and the time of the last text. -/
structure SentMidKept (row mid : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64) :
    Prop where
  frame : mid = { row with
    incarnation.cold_mask := mid.incarnation.cold_mask
    incarnation.last_send := mid.incarnation.last_send
    incarnation.probe_answered := mid.incarnation.probe_answered
    incarnation.retrans := mid.incarnation.retrans
    incarnation.ecn := mid.incarnation.ecn
    incarnation.send_cold := mid.incarnation.send_cold }
  last_send : mid.incarnation.last_send = if plan.text > 0#u64 then now else row.incarnation.last_send
  rxt : mid.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt
  deferred_bit : (mid.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  probe_answered : mid.incarnation.probe_answered = row.incarnation.probe_answered ∨
    (row.incarnation.probe_answered = conn.Answered.Yes ∧
      mid.incarnation.probe_answered = conn.Answered.No)
  retrans : mid.incarnation.retrans = { row.incarnation.retrans with
    probe_since := mid.incarnation.retrans.probe_since
    probe_seen := mid.incarnation.retrans.probe_seen }
  probe_since : mid.incarnation.retrans.probe_since = row.incarnation.retrans.probe_since ∨
    plan.seq.val < endSeq.val ∧ TcpEffect.NoResendClock row ∧ mid.incarnation.retrans.probe_since = now
  first_handoff : mid.incarnation.retrans.first_handoff = row.incarnation.retrans.first_handoff
  timer_hold : mid.incarnation.ecn.timer_hold = row.incarnation.ecn.timer_hold
  no_text : ¬ plan.text > 0#u64 → mid = row
  initial_window_count : mid.incarnation.send_cold.iw_sent =
    if plan.text > 0#u64 then
      if (row.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
        if (row.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8
        then (TcpLayerTopTimersEmitSent.scIW row plan prevMax endSeq).iw_sent
        else row.incarnation.send_cold.iw_sent
      else row.incarnation.send_cold.iw_sent
    else row.incarnation.send_cold.iw_sent
  timer_resent : mid.incarnation.send_cold.timer_resent =
    if 0 < plan.text.val ∧ textColdTail row.incarnation.cold_mask then
      TcpLayerTopTimersEmitSent.timerResentAfter row.incarnation.send_cold
        row.incarnation.send.una row.incarnation.send.iss plan.seq prevMax endSeq
        row.incarnation.send.window (plan.flags &&& arrive.SYN)
        (match row.incarnation.congestion.recovery with | .Timeout => true | _ => false)
    else row.incarnation.send_cold.timer_resent

private theorem sent_mid_none (row : conn.Conn B E) (plan : output.Plan) (prevMax endSeq now : U64)
    (noText : ¬ plan.text > 0#u64) : SentMidKept row row plan prevMax endSeq now where
  frame := rfl
  last_send := (ite_eq_right noText).symm
  rxt := rfl
  deferred_bit := rfl
  probe_answered := .inl rfl
  retrans := rfl
  probe_since := .inl rfl
  first_handoff := rfl
  timer_hold := rfl
  no_text := fun _ => rfl
  initial_window_count := (ite_eq_right noText).symm
  timer_resent := (ite_eq_right (fun live => noText live.1)).symm

private theorem sent_mid_hot (row : conn.Conn B E) (plan : output.Plan)
    (prevMax endSeq now largest : U64) (text : plan.text > 0#u64)
    (hot : (row.incarnation.cold_mask &&& TcpEffect.sentColdPayloadMask) = 0#u8) :
    SentMidKept row (TcpEffect.sentTextRow (TcpEffect.sentWithLargest row largest) now)
      plan prevMax endSeq now where
  frame := rfl
  last_send := (ite_eq_left text).symm
  rxt := rfl
  deferred_bit := rfl
  probe_answered := .inl rfl
  retrans := rfl
  probe_since := .inl rfl
  first_handoff := rfl
  timer_hold := rfl
  no_text := fun none => absurd text none
  initial_window_count := by
    exact ((ite_eq_left text).trans (ite_eq_right (fun cold => bne_iff_ne.mp cold hot))).symm
  timer_resent := (ite_eq_right (fun live => bne_iff_ne.mp live.2.1 hot)).symm

private theorem sent_mid_cold {row cold : conn.Conn B E} {plan : output.Plan}
    {prevMax endSeq now largest : U64} (text : plan.text > 0#u64)
    (mask : (row.incarnation.cold_mask &&& TcpEffect.sentColdPayloadMask) ≠ 0#u8)
    (run : output.Conn.sent_cold iR iM eR eM (TcpEffect.sentWithLargest row largest) plan
      prevMax endSeq now = ok cold) :
    SentMidKept row (TcpEffect.sentTextRow cold now) plan prevMax endSeq now := by
  obtain ⟨frame, rxt, deferred, answered, marker, hold⟩ :=
    sent_cold_fields iR iM eR eM _ _ plan prevMax endSeq now run
  have masked : (row.incarnation.cold_mask &&&
      ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED) != 0#u8) = true :=
    bne_iff_ne.mpr mask
  refine ⟨by rw [frame], (ite_eq_left text).symm, rxt, deferred, answered,
    (sent_cold_retrans run).trans rfl,
    (TcpLayerTopTimersEmitSent.sent_cold_probe iR iM eR eM _ _ _ _ _ _ run).1, marker, hold,
    fun none => absurd text none, ?_, ?_⟩
  · rw [ite_eq_left text, ite_eq_left masked]
    refine (sent_cold_count iR iM eR eM _ _ plan prevMax endSeq now run).trans ?_
    split
    · exact scIW_count_congr _ _ plan prevMax endSeq rfl
    · rfl
  · refine (TcpLayerTopTimersEmitSent.sent_cold_timer_end_readback iR iM eR eM _ _ plan prevMax
      endSeq now run).trans ?_
    rw [TcpLayerTopTimersEmitSent.timerResentAfter_congr
      (rfl : (TcpEffect.sentWithLargest row largest).incarnation.send_cold.timer_resent =
        row.incarnation.send_cold.timer_resent)]
    by_cases early : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 ∧
        row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
    · rw [ite_eq_left early, ite_eq_right (fun live => live.2.2 early)]
    · rw [ite_eq_right early, ite_eq_left ⟨text, masked, early⟩]
      rfl

/-- The two ways the text and timer step of `sent` ends: neither ran, or the timer fields were
written over the row the text step left. -/
theorem sent_mid {self row sent : conn.Conn B E} {plan : output.Plan} {endSeq now : U64}
    {changed changed' : Bool}
    (run : TcpEffect.SentRetransRun iR iM eR eM self row plan endSeq now changed sent changed') :
    (TcpEffect.sentNeedsRetrans self row plan endSeq = false ∧ sent = row) ∨
    ∃ rto mid changedMid, conn.Conn.rto_ms iR iM eR eM row = ok rto ∧
      SentMidKept row mid plan self.incarnation.send.max endSeq now ∧
      sent = TcpEffect.sentArmRow self row mid plan endSeq now rto changedMid := by
  cases run with
  | skip none => exact .inl ⟨none, rfl⟩
  | empty _ noText rto => exact .inr ⟨_, _, _, rto, sent_mid_none row plan _ _ _ noText, rfl⟩
  | text_hot text rto _ hot =>
    exact .inr ⟨_, _, _, rto, sent_mid_hot row plan _ _ _ _ text hot, rfl⟩
  | text_cold text rto _ cold ran =>
    exact .inr ⟨_, _, _, rto, sent_mid_cold text cold ran, rfl⟩

end TcpLayerTopTimersBurstSent
