import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.EpHoldsNew
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Lemmas.PathRetry.PlanFacts

/-! # TcpLayerTopTimersRowEmitResidualCongGatePlan: what `output.Conn.plan` sends in fast recovery

The budget gate of `cong_sync_after_emit_of_gate` (`hgate`) asks that a send the round counts
goes only below the round's budget. This module walks `output.Conn.plan` (output.rs) on a row in
fast recovery (`FastRow`) and finds that a planned segment with sequence space is one of:

* a segment planned while the round's budget has room (`ep_seg_sent < ep_seg_budget`): new text
  or a FIN (`plan_new_tx`: `ep_capped` holds new text back once the budget is spent, and
  `empty_fin_credit` lets a FIN alone use one remaining segment), a lost segment owed again
  (`plan_lost`, owed only while the round has room), or the first unacknowledged segment owed
  while the round has room;
* the first unacknowledged segment owed again (`plan_first`) after a partial acknowledgment of
  this episode without SACK (`repair = Partial`, `ep_partial = Seen`), RFC 6582 section 3.2
  step 3, which the round does not count.

Nothing else with sequence space goes in fast recovery: Limited Transmit needs credit, which
fast recovery has none of; the hot planner runs only with no cold bit, and fast recovery sets
`COLD_TX`; the ECN timer hold sends text only below SND.MAX and a FIN only at or below the FIN,
and in fast recovery SND.NXT = SND.MAX lies past both; a persist probe goes only while the
round has room; and the SYN goes only at SND.NXT = ISS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section GatePlan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A plan with no sequence space: no text, no SYN and no FIN. -/
def PlanQuiet (pl : output.Plan) : Prop :=
  pl.text = 0#u64 ∧ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8

/-- What a plan on a row in fast recovery is: quiet, planned while the round's budget has room,
or the first unacknowledged segment owed again after a partial acknowledgment without SACK. -/
def FastPlanGate (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  PlanQuiet pl ∨
  c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∨
  (c.incarnation.resend = .First ∧ c.incarnation.congestion.repair = .Partial ∧
    c.incarnation.send_cold.ep_partial = .Seen ∧
    output.Conn.plan_first iR iM eR eM c = ok (some pl))

/-- The row facts the walk reads: fast recovery with SND.NXT = SND.MAX and no Limited Transmit
credit, the owed resends' budget facts, the `COLD_TX` bit and a sent FIN below SND.MAX. -/
structure FastRow (c : conn.Conn B E) : Prop where
  fast : c.incarnation.congestion.recovery = .Fast
  nxt : c.incarnation.send.next = c.incarnation.send.max
  limited : c.incarnation.send_cold.limited_credit = 0#u8
  lost : c.incarnation.resend = .Lost →
    c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val
  first : c.incarnation.resend = .First →
    c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∨
    (c.incarnation.congestion.repair = .Partial ∧ c.incarnation.send_cold.ep_partial = .Seen)
  cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
  fin_lt : ∀ at0 : U64, c.incarnation.send.fin = .Sent at0 → at0.val < c.incarnation.send.max.val

theorem planQuiet_of_ack (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : PlanQuiet pl :=
  TcpLayerTopTimersBurstSent.plan_ack_quiet iR iM eR eM c pl h

theorem planQuiet_ka (seq : U64) : PlanQuiet { seq := seq, text := 0#u64, flags := arrive.ACK } :=
  ⟨rfl, show (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 by
    rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; decide⟩

/-- `plan_ask`'s empty ACK at SND.NXT - 1 uses no sequence space. -/
theorem planQuiet_ask (c : conn.Conn B E) (p : output.Plan)
    (h : output.Conn.plan_ask iR iM eR eM c = ok (some p)) : PlanQuiet p := by
  obtain ⟨-, -, ht, hf⟩ := TcpEffect.plan_ask_some iR iM eR eM h
  exact ⟨ht, by rw [hf]; rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; decide⟩

/-- The ECN timer hold plans no sequence space at SND.NXT = SND.MAX past a sent FIN. -/
theorem ecn_hold_quiet (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hnxt : c.incarnation.send.next = c.incarnation.send.max)
    (hfin : ∀ at0 : U64, c.incarnation.send.fin = .Sent at0 → at0.val < c.incarnation.send.max.val)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : PlanQuiet pl := by
  have handle_tail : ∀ {out : output.Planned},
      TcpEffect.PlanEcnHoldTail iR iM eR eM c u out → out = .Segment pl → PlanQuiet pl := by
    intro out ht heq
    match ht with
    | .bare_fin (fin_ok := hb) (send_fin := hsf) =>
      exfalso
      simp only [Bool.and_eq_true] at hsf
      cases hfc : c.incarnation.send.fin with
      | None | Queued => simp [TcpEffect.finAlreadySent, hfc] at hsf
      | Sent at0 =>
        rw [hsf.2] at hb
        have hle := TcpEffect.fin_goes_sent_le iR iM eR eM c 0#u64 u at0 hb hfc
        have := hfin at0 hfc
        rw [hnxt] at hle
        omega
    | .ask (ask_ok := hk) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact planQuiet_ask iR iM eR eM c _ hk
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact planQuiet_of_ack iR iM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | .data (retransmitRoom := room) (room_ok := hroom) (can_send := hc) ..
  | .zero_text (retransmitRoom := room) (room_ok := hroom) (can_send := hc) .. =>
    exfalso
    obtain ⟨r0, hr0, hv⟩ := TcpLayerScoreboard.ok_of_spec
      (TcpLayerAcceptable.sub0_spec c.incarnation.send.max c.incarnation.send.next)
    have hroom0 : room.val = 0 := by rw [ok_inj (hroom.symm.trans hr0), hv, hnxt]; omega
    simp only [TcpEffect.ecnHoldCanSend, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hgt := hc.1.1.1
    simp only [gt_iff_lt, UScalar.lt_equiv] at hgt
    have z : (0#u64 : U64).val = 0 := rfl
    omega
  | .no_room (tail_run := ht) .. => exact handle_tail ht rfl

/-- The `COLD_TX` planner in fast recovery: what it sends with sequence space goes while the
round's budget has room. -/
theorem new_tx_gate (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (F : FastRow c)
    (h : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
  have budget_of_can : ∀ {epHolds epRepairing : Bool},
      output.Conn.ep_holds_new iR iM eR eM c = ok epHolds →
      TcpEffect.planNewTxCanSend c u epHolds epRepairing = true →
      c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val := by
    intro epHolds epRepairing heph hcan
    have hfast : TcpEffect.planNewTxInFast c = true := by
      simp [TcpEffect.planNewTxInFast, F.fast]
    cases epHolds with
    | false =>
      rw [TcpEffect.ep_holds_new_spec, Result.ok.injEq] at heph
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at heph
      exact Nat.lt_of_not_le (fun hle => heph.1 hle)
    | true =>
      simp [TcpEffect.planNewTxCanSend, hfast] at hcan
      obtain ⟨_, _, budget⟩ := hcan
      exact budget
  have handle_tail : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      epHolds = true →
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → FastPlanGate iR iM eR eM c pl := by
    intro mss tsRoom epHolds out heph htail heq
    match htail with
    | .persist_text (persist_guard := hp) .. =>
      exfalso
      have hfast : TcpEffect.planNewTxInFast c = true := by
        simp [TcpEffect.planNewTxInFast, F.fast]
      simp [TcpEffect.planNewTxPersistGuard, hfast, heph] at hp
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact Or.inl (planQuiet_ask iR iM eR eM c _ hk)
    | .ack (ack_ok := ho) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact Or.inl (planQuiet_of_ack iR iM eR eM c _ ho)
    | .no_ack .. =>
      exfalso
      split at heq <;> cases heq
  match (TcpEffect.plan_new_tx_effect iR iM eR eM c u counted (.Segment pl)).mp h with
  | .ecn_hold (ecn_ok := hecn) .. =>
    exact Or.inl (ecn_hold_quiet iR iM eR eM c u pl F.nxt F.fin_lt hecn)
  | .send (ep_holds_ok := heph) (can_send := hcan) .. =>
    exact Or.inr (Or.inl (budget_of_can heph hcan))
  | .zero_text (ep_holds_ok := heph) (can_send := hcan) .. =>
    exact Or.inr (Or.inl (budget_of_can heph hcan))
  | .held_by_ep (epHolds := epHolds) (cannot_send := hcannot) (tail_run := htail) .. =>
    have hfast : TcpEffect.planNewTxInFast c = true := by
      simp [TcpEffect.planNewTxInFast, F.fast]
    have hholds : epHolds = true := by
      cases epHolds with
      | true => rfl
      | false => simp [TcpEffect.planNewTxCanSend, hfast] at hcannot
    exact handle_tail hholds htail rfl

/-- The cold planner of new text in fast recovery. -/
theorem new_cold_gate (c : conn.Conn B E) (u : U64) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
  match (TcpEffect.plan_new_cold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | .awaits_ack (ack_ok := ack) .. => exact Or.inl (planQuiet_of_ack iR iM eR eM c pl ack)
  | .limited_transmit (lt_ok := limitedRun) .. =>
    exfalso
    obtain ⟨⟨_, credit, _⟩, _, _⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u pl limitedRun
    exact credit F.limited
  | .initial (iw_set := hiw) (initial_ok := hinit) .. =>
    match (TcpEffect.plan_new_initial_effect iR iM eR eM c u (.Segment pl)).mp hinit with
    | .cold_tx (tx_ok := htx) .. =>
      exact new_tx_gate iR iM eR eM c u true pl F htx
    | .hot_pos (clear := hclear) ..
    | .hot_zero (clear := hclear) .. =>
      exfalso
      have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
      exact tail.2 ⟨hiw, hclear⟩
  | .tx (tx_ok := htx) .. =>
    exact new_tx_gate iR iM eR eM c u false pl F htx

/-- `plan_no_resend` in fast recovery: `COLD_TX` is set, so the cold planner runs. -/
theorem new_gate (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
  have hisCold : (c.incarnation.cold_mask &&& TcpEffect.planNewColdMask) ≠ 0#u8 :=
    bne_iff_ne.mp tail.1
  match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp h with
  | .ack_only (o := o) (ack_ok := ho) (seg_ok := hseg) .. =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    cases o with
    | none => cases (ok_inj hseg)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hseg)
      exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
  | .cold (unsent := u) (cold_ok := hcold) .. =>
    exact new_cold_gate iR iM eR eM c u pl F hcold
  | .warm_zero (not_cold := hnc) .. =>
    exact absurd hnc hisCold
  | .warm_pos (not_cold := hnc) .. =>
    exact absurd hnc hisCold

/-- `plan_owed` in fast recovery, a resend owed. -/
theorem owed_gate (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hres : c.incarnation.resend ≠ .No)
    (h : output.Conn.plan_owed iR iM eR eM c = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
  match (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp h with
  | .none (new_ok := hn) .. =>
    exact new_gate iR iM eR eM c pl F hn
  | .direct (resend_some := ho) .. =>
    match (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp ho with
    | .lost (is_lost := hl) .. => exact Or.inr (Or.inl (F.lost hl))
    | .first (not_lost := hnl) (first_ok := hfirst) =>
      have hfst : c.incarnation.resend = .First := by
        cases hr : c.incarnation.resend with
        | No => exact absurd hr hres
        | First => rfl
        | Lost => exact absurd hr hnl
      rcases F.first hfst with hlt | ⟨hrep, hpa⟩
      · exact Or.inr (Or.inl hlt)
      · exact Or.inr (Or.inr ⟨hfst, hrep, hpa, hfirst⟩)
  | .held_ack (ack_some := ho1) .. =>
    exact Or.inl (planQuiet_of_ack iR iM eR eM c pl ho1)

/-- **What `output.Conn.plan` sends in fast recovery.** On a row with `FastRow`, out of
SYN-RECEIVED and with SND.NXT past ISS, a planned segment is quiet, goes while the round's
budget has room, or is `plan_first`'s segment after a partial acknowledgment without SACK. -/
theorem plan_fast_gate (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hsr : c.incarnation.state ≠ .SynReceived)
    (hni : c.incarnation.send.next ≠ c.incarnation.send.iss)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
  have ack_or_nothing : ∀ o : Option output.Plan,
      output.Conn.plan_ack iR iM eR eM c = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanGate iR iM eR eM c pl := by
    intro o ho h
    rw [TcpEffect.segment_or_nothing_eq] at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
  have syn_ack : ∀ (fl : U8) (o : Option output.Plan),
      output.Conn.plan_syn iR iM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanGate iR iM eR eM c pl := by
    intro fl o ho h
    cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp ho with
    | syn heq =>
      exact absurd heq hni
    | ack _ ho =>
      exact ack_or_nothing o ho h
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack _ ack seg => exact ack_or_nothing _ ack seg
  | syn _ planned seg => exact syn_ack _ _ planned seg
  | synReceived state _ => exact absurd state hsr
  | opened _ run =>
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp run with
    | syn atIss _ _ => exact absurd atIss hni
    | pathRetry _ _ _ retry _ => exact absurd F.fast (TcpLayerFlight.plan_path_retry_not_fast retry)
    | pathRetryAck _ _ _ _ _ ack => exact Or.inl (planQuiet_of_ack iR iM eR eM c pl ack)
    | fresh _ _ _ h => exact new_gate iR iM eR eM c pl F h
    | owed _ resend h => exact owed_gate iR iM eR eM c pl F resend h

end GatePlan

end TcpLayerTopTimersRowEmitResidual
