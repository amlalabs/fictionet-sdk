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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv)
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
* a segment of `plan_new`: it starts at SND.NXT, goes only while the round's budget has room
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

/-- A plan of `plan_new` in fast recovery: quiet, or at SND.NXT while the round's budget has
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
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact Or.inl (ecn_hold_quiet iR iM eR eM c u pl F.nxt F.fin_lt h)
  · obtain ⟨mss, -, h⟩ := bind_ok_inv h
    obtain ⟨ts_room, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, in_fast⟩, hr, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    rw [F.fast] at hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr)
    have hc_eq : ({ c with incarnation := { c.incarnation with
        congestion := { c.incarnation.congestion with recovery := congestion.Recovery.Fast } } } :
        conn.Conn B E) = c := by rw [← F.fast]
    rw [hc_eq] at h
    obtain ⟨hold, hhold, h⟩ := bind_ok_inv h
    rw [TcpLayerSegmentOut.ep_holds_new_spec] at hhold
    have hhold_eq := (ok_inj hhold).symm
    obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
    rw [TcpLayerSegmentOut.ep_repairing_spec] at hb1
    have hb1_eq := (ok_inj hb1).symm
    split at h
    · rename_i hgo
      have hroom : c.incarnation.send_cold.ep_seg_sent.val <
          c.incarnation.send_cold.ep_seg_budget.val ∧ ¬ Repairing c := by
        simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
          decide_eq_true_eq] at hgo
        rcases hgo with hno | ⟨⟨-, hb1f⟩, hlt⟩
        · refine ⟨?_, ?_⟩
          · have hn2 : ¬ (c.incarnation.send_cold.ep_seg_sent ≥
                c.incarnation.send_cold.ep_seg_budget) := by
              intro hge; rw [hhold_eq] at hno; simp [hge] at hno
            exact Nat.lt_of_not_le (fun h => hn2 h)
          · intro repairing
            have on := (TcpLayerSegmentOut.episodeRepairing_eq_true c).mpr repairing
            rw [hhold_eq, on, Bool.or_true] at hno
            exact hno rfl
        · refine ⟨?_, ?_⟩
          · rw [UScalar.lt_equiv] at hlt
            exact hlt
          · intro repairing
            have on := (TcpLayerSegmentOut.episodeRepairing_eq_true c).mpr repairing
            rw [hb1_eq, on] at hb1f
            exact hb1f rfl
      obtain ⟨⟨s, r1, text⟩, hst, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have hs : s = c.incarnation.send := by
        split at hst
        · obtain ⟨_, -, hst⟩ := bind_ok_inv hst
          obtain ⟨_, -, hst⟩ := bind_ok_inv hst
          obtain ⟨⟨r2, b2'⟩, -, hst⟩ := bind_ok_inv hst
          simp only [uncurry_apply_pair] at hst
          obtain ⟨⟨s1, i⟩, hsi, hst⟩ := bind_ok_inv hst
          simp only [uncurry_apply_pair] at hst
          have h1 : s1 = c.incarnation.send := by
            split at hsi
            · simp only [lift, bind_ok] at hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              obtain ⟨_, -, hsi⟩ := bind_ok_inv hsi
              exact (Prod.mk.inj (ok_inj hsi)).1.symm
            · exact (Prod.mk.inj (ok_inj hsi)).1.symm
          rw [← h1]; exact (Prod.mk.inj (ok_inj hst)).1.symm
        · exact (Prod.mk.inj (ok_inj hst)).1.symm
      obtain ⟨fin, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨flags, -, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
        · obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
      · obtain ⟨b2, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨i, -, h⟩ := bind_ok_inv h
          obtain ⟨fits, -, h⟩ := bind_ok_inv h
          simp only [lift, bind_ok] at h
          split at h
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
          · obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inr ⟨hroom.1, hroom.2, by rw [hs]⟩
        · obtain ⟨b3, -, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨i, -, h⟩ := bind_ok_inv h
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inl (planQuiet_ka i)
          · obtain ⟨o, ho, h⟩ := bind_ok_inv h
            cases o with
            | none => by_cases hu : u > 0#u64 <;> simp only [hu, ↓reduceIte] at h <;> cases ok_inj h
            | some p =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl (planQuiet_of_ack iR iM eR eM _ p ho)
    · rename_i hstop
      left
      have hhold_t : hold = true := by
        simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
          decide_eq_true_eq, not_or] at hstop
        exact Classical.not_not.mp hstop.1
      obtain ⟨b2, -, h⟩ := bind_ok_inv h
      split at h
      · rename_i hp
        exfalso
        rw [hhold_t] at hp
        simp at hp
      · obtain ⟨b3, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨i, -, h⟩ := bind_ok_inv h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact planQuiet_ka i
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          cases o with
          | none => by_cases hu : u > 0#u64 <;> simp only [hu, ↓reduceIte] at h <;> cases ok_inj h
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact planQuiet_of_ack iR iM eR eM c p ho

/-- The cold planner of new text in fast recovery. -/
theorem new_cold_kind (c : conn.Conn B E) (u : U64) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    NewPlanKind c pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨limited, limitedRun, h⟩ := bind_ok_inv h
  cases limited with
  | some selected =>
    exfalso
    obtain ⟨⟨_, credit, _⟩, _, _⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u selected limitedRun
    exact credit F.limited
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact new_tx_kind iR iM eR eM c u true pl F h
      · rename_i hiw htx
        exfalso
        have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
        exact tail.2 ⟨bne_iff_ne.mp hiw, by by_contra hne; exact htx (bne_iff_ne.mpr hne)⟩
    · exact new_tx_kind iR iM eR eM c u false pl F h

/-- `plan_new` in fast recovery: `COLD_TX` is set, so the cold planner runs. -/
theorem new_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    NewPlanKind c pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
  have hbody : ∀ c' : conn.Conn B E, c' = c →
      (do
        let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
        let i1 ← lift (i ||| conn.COLD_LIMITED)
        let i2 ← lift (c'.incarnation.cold_mask &&& i1)
        if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM c' u
        else do
          let (a, text) ← if u > 0#u64 then do
              let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c'.incarnation.agreed.send_mss
              ok (c'.incarnation.agreed, text1)
            else ok (c'.incarnation.agreed, 0#u64)
          output.Conn.plan_new_text iR iM eR eM { c' with incarnation.agreed := a } u text) =
        ok (.Segment pl) →
      NewPlanKind c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · exact new_cold_kind iR iM eR eM c u pl F hb
    · rename_i hcold
      exact absurd tail.1 hcold
  split at h
  · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hf_eq : f = c.incarnation.send.fin := by
      cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have ho_eq : owed = c.incarnation.keep_alive_owed := by
      cases ho : c.incarnation.keep_alive_owed <;> rw [ho] at hob <;>
        exact (Prod.mk.inj (ok_inj hob)).1.symm
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [ho_eq, hf_eq] at ho
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
    · rw [ho_eq, hf_eq] at h
      exact hbody c rfl h
  · exact hbody c rfl h

/-- `plan_owed` in fast recovery, a resend owed. -/
theorem owed_kind (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hres : c.incarnation.resend ≠ .No)
    (h : output.Conn.plan_owed iR iM eR eM c = ok (.Segment pl)) :
    FastPlanKind iR iM eR eM c pl := by
  unfold output.Conn.plan_owed at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    rcases new_kind iR iM eR eM c pl F h with hq | ⟨h1, h2, h3⟩
    · exact Or.inl hq
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  | some p =>
    obtain ⟨held, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
      cases o1 with
      | none => cases (ok_inj h)
      | some a =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl (planQuiet_of_ack iR iM eR eM c a ho1)
    · obtain rfl := output.Planned.Segment.inj (ok_inj h)
      unfold output.Conn.plan_resend at ho
      cases hr : c.incarnation.resend with
      | No => exact absurd hr hres
      | Lost => exact Or.inr (Or.inr (Or.inl ⟨hr, F.lost hr⟩))
      | First =>
        rw [hr] at ho
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ho
        refine Or.inr (Or.inl ⟨hr, ?_⟩)
        have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.First } } :
            conn.Conn B E) = c := by rw [← hr]
        rw [hc_eq] at ho
        exact ho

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
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
  have syn_ack : ∀ (fl : U8) (o : Option output.Plan),
      output.Conn.plan_syn iR iM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanKind iR iM eR eM c pl := by
    intro fl o ho h
    unfold output.Conn.plan_syn at ho
    split at ho
    · rename_i heq; exact absurd heq hni
    · exact ack_or_nothing o ho h
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing o ho h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing o ho h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact syn_ack _ o ho h
  · exact absurd hst hsr
  all_goals first
  | (
    unfold output.Conn.plan_open at h
    split at h
    · rename_i heq; exact absurd heq hni
    · obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases hr : c.incarnation.resend <;> rw [hr] at hrb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;>
        simp only [↓reduceIte, Bool.false_eq_true] at h <;>
        (have hc_eq : ({ c with incarnation := { c.incarnation with resend := c.incarnation.resend } } :
            conn.Conn B E) = c := rfl
         rw [← hr] at h
         rw [hc_eq] at h)
      · rcases new_kind iR iM eR eM c pl F h with hq | ⟨h1, h2, h3⟩
        · exact Or.inl hq
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
      · exact owed_kind iR iM eR eM c pl F (by rw [hr]; intro h0; cases h0) h
      · exact owed_kind iR iM eR eM c pl F (by rw [hr]; intro h0; cases h0) h)
  | (obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing o ho h)

end Kind
end TcpLayerTopRoundPlan
