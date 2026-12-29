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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Plan
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Output.PlanOwed

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersRowEmitResidual (PlanQuiet FastRow planQuiet_of_ack planQuiet_ka
  ecn_hold_quiet)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRoundPlan

section Kind
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # TcpLayerTopRoundPlan: what `output.Conn.plan` sends in fast recovery, by kind

`TcpLayerTopTimersRowEmitResidualCongGatePlan.plan_fast_gate` says a plan in fast recovery is
quiet, went while the round's budget had room, or is `plan_first`'s segment after a partial
acknowledgment. The recovery round's invariant needs more: which planner made the segment and
where it starts. `plan_fast_kind` sorts a plan on a row in fast recovery (`FastRow`) into

* a plan with no sequence space (`PlanQuiet`);
* the first unacknowledged segment owed again: `plan_first`'s segment (`plan_first_shape`: it
  has sequence space, and with an empty scoreboard it starts at SND.UNA);
* a lost segment owed again, which is owed only while the round's budget has room;
* a segment of `plan_no_resend`: it starts at SND.NXT, goes only while the round's budget has room
  and no partial acknowledgment is being repaired without SACK, and only with no resend owed
  or with `plan_resend` giving nothing.

`plan_resend` can give nothing with the first resend owed: `plan_first` gives none when no
octet fits (a closed send window, or a data MSS of zero) and no FIN starts there.
`plan_resend_first_some` proves it gives a segment with an empty scoreboard, an open window, a
positive data MSS, and text held or our FIN at SND.UNA. -/

/-- Without SACK, the recovery round is reserved for owed repairs. -/
def Repairing (c : conn.Conn B E) : Prop :=
  c.incarnation.congestion.repair = .Partial ∧
    (c.incarnation.send_cold.ep_partial = .Seen ∨ c.incarnation.resend = .First)

/-- A plan of `plan_no_resend` in fast recovery: quiet, or at SND.NXT while the round's budget has
room and no partial acknowledgment is being repaired. -/
def NewPlanKind (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  PlanQuiet pl ∨
  (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
    ¬ Repairing c ∧ pl.seq = c.incarnation.send.next)

/-- A plan in fast recovery, by the planner that made it. -/
def FastPlanKind (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  PlanQuiet pl ∨
  (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
  (c.incarnation.resend = .Lost ∧
    c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val) ∨
  (c.incarnation.send_cold.ep_seg_sent.val < c.incarnation.send_cold.ep_seg_budget.val ∧
    ¬ Repairing c ∧ pl.seq = c.incarnation.send.next)

/-- The `COLD_TX` planner in fast recovery. -/
theorem new_tx_kind (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (F : FastRow c)
    (h : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    NewPlanKind c pl := by
  have tail_kind : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      output.Conn.ep_holds_new iR iM eR eM c = ok epHolds →
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → NewPlanKind c pl := by
    intro mss tsRoom epHolds out hepholds htail heq
    match htail with
    | .persist_text (persist_guard := hpg) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      rw [TcpLayerSegmentOut.ep_holds_new_spec] at hepholds
      have hhold_eq := (ok_inj hepholds).symm
      unfold TcpEffect.planNewTxPersistGuard TcpEffect.planNewTxInFast at hpg
      rw [F.fast] at hpg
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hpg
      obtain ⟨⟨hep_false, _⟩, _⟩ := hpg
      have hlt : c.incarnation.send_cold.ep_seg_sent.val <
          c.incarnation.send_cold.ep_seg_budget.val := by
        have hn2 : ¬ (c.incarnation.send_cold.ep_seg_sent ≥
            c.incarnation.send_cold.ep_seg_budget) := by
          intro hge
          rw [hhold_eq] at hep_false
          simp [hge] at hep_false
        exact Nat.lt_of_not_le (fun hle => hn2 hle)
      have hnot_rep : ¬ Repairing c := by
        intro repairing
        have on := (TcpLayerSegmentOut.episodeRepairing_eq_true c).mpr repairing
        rw [hhold_eq, on, Bool.or_true] at hep_false
        cases hep_false
      exact Or.inr ⟨hlt, hnot_rep, rfl⟩
    | .ask (ask_ok := hk) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact Or.inl (TcpLayerTopTimersRowEmitResidual.planQuiet_ask iR iM eR eM c _ hk)
    | .ack (ack_ok := hack) .. =>
      obtain rfl := output.Planned.Segment.inj heq
      exact Or.inl (planQuiet_of_ack iR iM eR eM c _ hack)
    | .no_ack .. =>
      exact absurd heq TcpEffect.held_or_nothing_ne_segment
  have go : ∀ out, TcpEffect.PlanNewTxRun iR iM eR eM c u counted out →
      out = .Segment pl → NewPlanKind c pl := by
    intro out run heq
    match run with
    | .ecn_hold _ hecn =>
      rw [heq] at hecn
      exact Or.inl (ecn_hold_quiet iR iM eR eM c u pl F.nxt F.fin_lt hecn)
    | .send _ _ _ hepholds heprep hcan _ _ _ =>
      obtain rfl := output.Planned.Segment.inj heq
      rw [TcpLayerSegmentOut.ep_holds_new_spec] at hepholds
      have hhold_eq := (ok_inj hepholds).symm
      rw [TcpLayerSegmentOut.ep_repairing_spec] at heprep
      have hb1_eq := (ok_inj heprep).symm
      unfold TcpEffect.planNewTxCanSend TcpEffect.planNewTxInFast at hcan
      rw [F.fast] at hcan
      simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
        decide_eq_true_eq] at hcan
      rcases hcan with hno | ⟨⟨-, hb1f⟩, hlt⟩
      · refine Or.inr ⟨?_, ?_, rfl⟩
        · have hn2 : ¬ (c.incarnation.send_cold.ep_seg_sent ≥
              c.incarnation.send_cold.ep_seg_budget) := by
            intro hge; rw [hhold_eq] at hno; simp [hge] at hno
          exact Nat.lt_of_not_le (fun hle => hn2 hle)
        · intro repairing
          have on := (TcpLayerSegmentOut.episodeRepairing_eq_true c).mpr repairing
          rw [hhold_eq, on, Bool.or_true] at hno
          exact hno rfl
      · refine Or.inr ⟨?_, ?_, rfl⟩
        · rw [UScalar.lt_equiv] at hlt
          exact hlt
        · intro repairing
          have on := (TcpLayerSegmentOut.episodeRepairing_eq_true c).mpr repairing
          rw [hb1_eq, on] at hb1f
          exact hb1f rfl
    | .zero_text _ _ _ hepholds _ _ _ _ _ htail =>
      exact tail_kind hepholds htail heq
    | .held_by_ep _ _ _ hepholds _ _ htail =>
      exact tail_kind hepholds htail heq
  exact go _ ((TcpEffect.plan_new_tx_effect iR iM eR eM c u counted (.Segment pl)).mp h) rfl

/-- The cold planner of new text in fast recovery. -/
theorem new_cold_kind (c : conn.Conn B E) (u : U64) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    NewPlanKind c pl := by
  cases (TcpEffect.plan_new_cold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | awaits_ack _ ack => exact Or.inl (planQuiet_of_ack iR iM eR eM c pl ack)
  | limited_transmit _ hlt =>
    exfalso
    obtain ⟨⟨_, credit, _⟩, _, _⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u pl hlt
    exact credit F.limited
  | initial _ _ hiw hinit =>
    cases (TcpEffect.plan_new_initial_effect iR iM eR eM c u (.Segment pl)).mp hinit with
    | cold_tx _ htx => exact new_tx_kind iR iM eR eM c u true pl F htx
    | hot_pos hclear _ _ _ =>
      exfalso
      have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
      exact tail.right ⟨hiw, hclear⟩
    | hot_zero hclear _ _ =>
      exfalso
      have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
      exact tail.right ⟨hiw, hclear⟩
  | tx _ _ _ htx => exact new_tx_kind iR iM eR eM c u false pl F htx

/-- `plan_no_resend` in fast recovery: `COLD_TX` is set, so the cold planner runs. -/
theorem new_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl)) :
    NewPlanKind c pl := by
  match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp h with
  | .ack_only (o := o) _ _ _ ho hseg =>
    rw [TcpEffect.segment_or_nothing_eq] at hseg
    cases o with
    | none => cases (ok_inj hseg)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hseg)
      exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
  | .cold _ _ _ hcold => exact new_cold_kind iR iM eR eM c _ pl F hcold
  | .warm_zero _ _ hnc _ =>
    exfalso
    have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
    exact absurd hnc (bne_iff_ne.mp tail.left)
  | .warm_pos _ _ hnc _ _ =>
    exfalso
    have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
    exact absurd hnc (bne_iff_ne.mp tail.left)

/-- `plan_owed` in fast recovery, a resend owed. -/
theorem owed_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hres : c.incarnation.resend ≠ .No)
    (h : output.Conn.plan_owed iR iM eR eM c = ok (.Segment pl)) :
    FastPlanKind iR iM eR eM c pl := by
  have go : ∀ out, TcpEffect.PlanOwedRun iR iM eR eM c out → out = .Segment pl →
      FastPlanKind iR iM eR eM c pl := by
    intro out run heq
    match run with
    | .none _ hnew =>
      rw [heq] at hnew
      rcases new_kind iR iM eR eM c pl F hnew with hq | ⟨h1, h2, h3⟩
      · exact Or.inl hq
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    | .direct hres_some _ =>
      obtain rfl := output.Planned.Segment.inj heq
      cases (TcpEffect.plan_resend_effect iR iM eR eM c (some _)).mp hres_some with
      | lost hlost _ => exact Or.inr (Or.inr (Or.inl ⟨hlost, F.lost hlost⟩))
      | first hnl hfirst =>
        cases hr : c.incarnation.resend with
        | No => exact absurd hr hres
        | Lost => exact absurd hr hnl
        | First => exact Or.inr (Or.inl ⟨hr, hfirst⟩)
    | .held .. => cases heq
    | .held_ack _ _ hack =>
      obtain rfl := output.Planned.Segment.inj heq
      exact Or.inl (planQuiet_of_ack iR iM eR eM c _ hack)
  exact go _ ((TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp h) rfl

/-- **What `output.Conn.plan` sends in fast recovery, by kind.** -/
theorem plan_fast_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hsr : c.incarnation.state ≠ .SynReceived)
    (hni : c.incarnation.send.next ≠ c.incarnation.send.iss)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    FastPlanKind iR iM eR eM c pl := by
  have ack_or_nothing : ∀ o : Option output.Plan,
      output.Conn.plan_ack iR iM eR eM c = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanKind iR iM eR eM c pl := by
    intro o ho h
    rw [TcpEffect.segment_or_nothing_eq] at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
  have syn_ack : ∀ (fl : U8) (o : Option output.Plan),
      output.Conn.plan_syn iR iM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanKind iR iM eR eM c pl := by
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
    | fresh _ _ _ h =>
      rcases new_kind iR iM eR eM c pl F h with hq | ⟨h1, h2, h3⟩
      · exact Or.inl hq
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    | owed _ resend h => exact owed_kind iR iM eR eM c pl F resend h

end Kind
end TcpLayerTopRoundPlan
