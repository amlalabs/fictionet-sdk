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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

private theorem plan_new_cold_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (hcold : (c.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) ≠ 0#u8)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧ PlanRespectsInitialWindow c pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨limited, limitedRun, h⟩ := bind_ok_inv h
  cases limited with
  | some selected =>
    have same := output.Planned.Segment.inj (ok_inj h)
    subst pl
    obtain ⟨bounds, atNext, _⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u selected limitedRun
    have positive : 0 < selected.text.val := by
      obtain ⟨_, _, _, _, positive, _, _, _, _⟩ := bounds
      exact positive
    refine ⟨⟨⟨Or.inl (by rw [atNext]; exact hiss_next), by rw [atNext]; exact hnext_max, Or.inl ?_,
      fun hlt _ _ => absurd hlt (by rw [atNext]; exact Nat.lt_irrefl _)⟩,
      fun _ => ⟨atNext, Or.inr (Or.inr (Or.inr (Or.inr ⟨bounds, hcold⟩)))⟩⟩,
      fun _ _ => Or.inr ⟨atNext, bounds⟩⟩
    rw [atNext]
    constructor <;> omega
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨facts, limit⟩ := plan_new_tx_facts iR iM eR eM c u true pl
          hiss_una huna_max hiss_next hnext_max hntw h
        exact ⟨facts, fun _ exhausted => Or.inl (limit rfl exhausted)⟩
      · obtain ⟨⟨a, text⟩, ha, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have ha_eq : a = c.incarnation.agreed := by
          split at ha
          · obtain ⟨_, _, ha⟩ := bind_ok_inv ha
            exact (Prod.mk.inj (ok_inj ha)).1.symm
          · exact (Prod.mk.inj (ok_inj ha)).1.symm
        rw [ha_eq] at h
        have ⟨textBound, countBound⟩ :
            (text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
              c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val) ∧
            (InitialWindowExhausted c →
              text.val ≤ c.incarnation.send.max.val - c.incarnation.send.next.val) := by
          split at ha
          · obtain ⟨t, counted, ha⟩ := bind_ok_inv ha
            obtain ⟨_, same⟩ := Prod.mk.inj (ok_inj ha)
            subst same
            have bounds := sendable_pick_bound iR iM eR eM c true u c.incarnation.agreed.send_mss t t
              (by simpa only [↓reduceIte] using counted) (Nat.le_refl _)
            obtain ⟨_, _, _, cap⟩ := TcpLayerSegmentOut.sendable_counted_bounds
              iR iM eR eM c u c.incarnation.agreed.send_mss t counted
            exact ⟨bounds, fun ⟨outside, initial, spent⟩ => cap outside initial spent⟩
          · obtain ⟨_, same⟩ := Prod.mk.inj (ok_inj ha)
            subst same
            exact ⟨Or.inl rfl, fun _ => Nat.zero_le _⟩
        obtain ⟨facts, limit⟩ := plan_new_text_facts iR iM eR eM c u text pl
          hiss_una huna_max hiss_next hnext_max hntw textBound h
        exact ⟨facts, fun _ exhausted => Or.inl (limit (countBound exhausted))⟩
    · rename_i initialOff
      refine ⟨(plan_new_tx_facts iR iM eR eM c u false pl
        hiss_una huna_max hiss_next hnext_max hntw h).1, ?_⟩
      intro initialOn _
      exact (initialOff (bne_iff_ne.mpr initialOn)).elim

theorem plan_new_counted_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    (PlanFacts c pl ∧ PlanNew c pl) ∧ PlanRespectsInitialWindow c pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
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
          output.Conn.plan_new_text iR iM eR eM { c' with incarnation.agreed := a } u text) = ok (.Segment pl) →
      (PlanFacts c pl ∧ PlanNew c pl) ∧ PlanRespectsInitialWindow c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · rename_i hcold
      exact plan_new_cold_facts iR iM eR eM c u pl hiss_una huna_max hiss_next hnext_max hntw
        (bne_iff_ne.mp hcold) hb
    · rename_i coldOff
      obtain ⟨⟨a, text⟩, ha, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      have ha_eq : a = c.incarnation.agreed := by
        split at ha
        · obtain ⟨_, _, ha⟩ := bind_ok_inv ha; exact (Prod.mk.inj (ok_inj ha)).1.symm
        · exact (Prod.mk.inj (ok_inj ha)).1.symm
      have htext_b : text.val = 0 ∨ c.incarnation.send.next.val + text.val ≤
          c.incarnation.send.una.val + min c.incarnation.send.window.val c.incarnation.congestion.cwnd.val := by
        split at ha
        · obtain ⟨t1, ht1, ha⟩ := bind_ok_inv ha
          obtain ⟨-, e2⟩ := Prod.mk.inj (ok_inj ha)
          subst e2
          exact sendable_bound iR iM eR eM c u _ t1 t1 ht1 (le_refl _)
        · obtain ⟨-, e2⟩ := Prod.mk.inj (ok_inj ha)
          subst e2
          exact Or.inl rfl
      have hca : ({ c with incarnation.agreed := a } : conn.Conn B E) = c := by rw [ha_eq]
      rw [hca] at hb
      refine ⟨(plan_new_text_facts iR iM eR eM c u text pl
        hiss_una huna_max hiss_next hnext_max hntw htext_b hb).1, ?_⟩
      intro initialOn _
      have masked : c.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) |||
          conn.COLD_LIMITED) = 0#u8 := by
        by_contra nonzero
        exact coldOff (bne_iff_ne.mpr nonzero)
      apply (initialOn ?_).elim
      have bit : ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
          conn.COLD_IW.val = conn.COLD_IW.val := by
        unfold conn.COLD_TX conn.COLD_IW conn.COLD_LIMITED
        decide
      have zero := congrArg UScalar.val masked
      rw [UScalar.val_and] at zero
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, ← bit, ← Nat.and_assoc, zero]
      exact Nat.zero_and _
  split at h
  · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hf_eq : f = c.incarnation.send.fin := by
      cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have ho_eq : owed = c.incarnation.keep_alive_owed := by
      cases ho : c.incarnation.keep_alive_owed <;> rw [ho] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [ho_eq, hf_eq] at ho
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have facts := plan_ack_facts iR iM eR eM c p hiss_una huna_max hiss_next hnext_max ho
        exact ⟨facts, plan_initial_of_quiet facts.1.seq_le_max
          (plan_ack_quiet iR iM eR eM c p ho).1⟩
    · rw [ho_eq, hf_eq] at h
      exact hbody c rfl h
  · exact hbody c rfl h

theorem plan_new_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hiss_next : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hntw : c.incarnation.state ≠ .TimeWait)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl ∧ PlanNew c pl :=
  (plan_new_counted_facts iR iM eR eM c pl hiss_una huna_max hiss_next hnext_max hntw h).1

/-- One walk of `output.Conn.plan` for `PlanFacts` and `PlanCursor`. -/
private theorem plan_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl ∧ PlanAtMax c pl := by
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · -- Closed
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- Listen
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- SynSent
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact planAtMax_of_new <| plan_syn_facts iR iM eR eM c arrive.SYN p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
        (by unfold arrive.SYN arrive.FIN; decide) ho
  · -- SynReceived
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact planAtMax_of_new <| plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      have hc_eq : { c with incarnation.send := { c.incarnation.send with fin := f } } = c := by rw [hf_eq]
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          have hsynb : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          refine ⟨⟨Or.inl (hiss_next hft), hnext_max hft, Or.inl ?_, fun hlt _ _ => absurd hlt (Nat.lt_irrefl _)⟩,
            fun _ _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, this, hsynb⟩))⟩⟩
          dsimp only
          rw [this]; simp
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
          unfold output.segment_or_nothing at h
          cases o with
          | none => cases (ok_inj h)
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
        unfold output.segment_or_nothing at h
        cases o with
        | none => cases (ok_inj h)
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho
  -- Established, FinWait1, FinWait2, CloseWait, Closing, LastAck
  any_goals (
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    have hntw : c.incarnation.state ≠ .TimeWait := by rw [hst]; intro hc; cases hc
    have hns : c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived := by
      rw [hst]; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc)⟩
    have hiss_nx : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val := hiss_next hft
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact planAtMax_of_new <| plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft)
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      cases hres : c.incarnation.resend with
      | No =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [↓reduceIte, hc_id] at h
        exact planAtMax_of_new <| plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
      | First =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact planAtMax_of_new <| plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [Bool.false_eq_true, ↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.First } = c := by cases c; simp_all
          rw [hc2] at hop
          have hok := TcpLayerSegmentOut.plan_first_ok iR iM eR eM c p hop
          have hle_m : p.seq.val ≤ c.incarnation.send.max.val := by
            rcases hok.2.2.2 with h1 | h1
            · rw [h1]; exact huna_max hft
            · omega
          exact ⟨⟨Or.inl (le_trans (hiss hft) hok.1), hle_m, Or.inr (Or.inl hres),
            fun _ ht hf => absurd (plan_first_occupies iR iM eR eM c p hop) (by rw [ht]; simp [hf])⟩,
            fun _ hd => by
              rcases hd with hno | ⟨hpos, hsm⟩
              · rw [hres] at hno; cases hno
              · exfalso
                have e := congrArg UScalar.val hsm
                have := hok.2.1
                omega⟩
      | Lost =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact planAtMax_of_new <| plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.Lost } = c := by cases c; simp_all
          rw [hc2] at hop
          obtain ⟨lw, hap, hle_max⟩ := hlost hft hns hres
          have hpl := TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c p hop hap hle_max
          have hrxt_lt : c.incarnation.send_cold.rxt.val < p.seq.val + p.text.val ∧ 0 < p.text.val := by
            unfold output.Conn.plan_lost at hop
            obtain ⟨frm, hfrm, hop⟩ := bind_ok_inv hop
            have hfrm_v : frm.val = max c.incarnation.send.una.val c.incarnation.send_cold.rxt.val := by
              unfold seq.max64 at hfrm
              split at hfrm
              · rename_i hlt; obtain rfl := ok_inj hfrm
                have hlt' : c.incarnation.send.una.val < c.incarnation.send_cold.rxt.val := hlt; omega
              · rename_i hge; obtain rfl := ok_inj hfrm
                have hge' : ¬ c.incarnation.send.una.val < c.incarnation.send_cold.rxt.val := hge; omega
            obtain ⟨edge, _, hop⟩ := bind_ok_inv hop
            obtain ⟨⟨hs, he⟩, hhole, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
            split at hop
            · cases ok_inj hop
            · obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨text, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              obtain ⟨_, _, hop⟩ := bind_ok_inv hop
              split at hop
              · cases ok_inj hop
              · rename_i hpos_txt
                obtain ⟨p1, hp1, hop⟩ := bind_ok_inv hop
                obtain rfl := Option.some.inj (ok_inj hop)
                have hpa := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text p1 hp1
                have hfb : frm.val ≤ hs.val := by
                  unfold assemble.Runs.first_hole at hhole
                  obtain ⟨sl, _, hhole⟩ := bind_ok_inv hhole
                  exact (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole).1
                have ht_pos : 0 < text.val := by
                  have hne : text ≠ 0#u64 := fun h0 => hpos_txt (by simp [h0])
                  have h0v : (0#u64 : U64).val = 0 := rfl
                  by_contra hle; apply hne; apply UScalar.eq_of_val_eq; omega
                rw [hpa.1, hpa.2]; exact ⟨by omega, ht_pos⟩
          simp only [conn.Conn.send, conn.Conn.agreed] at hpl
          exact ⟨⟨Or.inl (le_trans (hiss hft) hpl.1), by omega, Or.inr (Or.inr (Or.inl ⟨hres, hrxt_lt.1, le_of_lt hpl.2.1⟩)),
            fun _ ht _ => absurd hrxt_lt.2 (by rw [ht]; exact Nat.lt_irrefl 0)⟩,
            fun _ hd => by
              rcases hd with hno | ⟨_, hsm⟩
              · rw [hres] at hno; cases hno
              · exfalso
                have e := congrArg UScalar.val hsm
                have := hpl.2.1
                omega⟩)
  · -- TimeWait
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact planAtMax_of_new <| plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho

theorem plan_gives_facts {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanFacts c pl :=
  (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).1

/-- **The planner side of a send** (`output.Conn.plan`): with no resend owed, a planned
segment that uses sequence space starts at SND.NXT and is a SYN, window-bounded text, a FIN
alone, or a persist probe (`PlanKind`). -/
theorem plan_gives_cursor {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    PlanCursor c pl :=
  fun noResend occupied =>
    (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).2 occupied
      (Or.inl noResend)

/-- **A planned segment with text at SND.MAX** (`output.Conn.plan`), whatever resend is owed,
starts at SND.NXT and is a SYN, window-bounded text, a FIN alone, a persist probe or Limited
Transmit (`PlanKind`): a resend owed plans its segment below SND.MAX (`plan_first_ok`,
`plan_lost_within`) or falls back to `plan_new`. -/
theorem plan_text_at_max {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hlost : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (positive : 0 < pl.text.val) (atMax : pl.seq = c.incarnation.send.max) :
    pl.seq = c.incarnation.send.next ∧ PlanKind c pl :=
  (plan_walk iR iM eR eM c pl hiss hiss_next huna_next hnext_max huna_max hlost h).2
    (Or.inl positive) (Or.inr ⟨positive, atMax⟩)

/-- **Where an occupying planned segment starts** (`output.Conn.plan`): at SND.NXT, or it is the
segment `plan_first` gives with the first segment owed again, or the one `plan_lost` gives with the
lost segments owed again. -/
theorem plan_owed_origin {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (huna_next : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent ∧ c.incarnation.state ≠ .SynReceived → c.incarnation.send.una.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (occ : 0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    pl.seq = c.incarnation.send.next ∨
      (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
      (c.incarnation.resend = .Lost ∧ output.Conn.plan_lost iR iM eR eM c = ok (some pl)) := by
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · -- Closed
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- Listen
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.Conn.plan_ack at ho; simp [hst] at ho; subst ho
    unfold output.segment_or_nothing at h; cases (ok_inj h)
  · -- SynSent
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl ((plan_syn_facts iR iM eR eM c arrive.SYN p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by unfold arrive.SYN arrive.FIN; decide) ho).2 occ).1
  · -- SynReceived
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl ((plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho).2 occ).1
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c.incarnation.send.fin := by
        cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      have hc_eq : { c with incarnation.send := { c.incarnation.send with fin := f } } = c := by rw [hf_eq]
      split at h
      · split at h
        · simp only [lift, bind_ok] at h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          have hsynb : ((((arrive.FIN ||| arrive.ACK) &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = false := by
            unfold arrive.SYN arrive.ACK arrive.FIN; decide
          exact Or.inl rfl
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
          unfold output.segment_or_nothing at h
          cases o with
          | none => cases (ok_inj h)
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inl ((plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
        unfold output.segment_or_nothing at h
        cases o with
        | none => cases (ok_inj h)
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inl ((plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1
  -- Established, FinWait1, FinWait2, CloseWait, Closing, LastAck
  any_goals (
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    have hntw : c.incarnation.state ≠ .TimeWait := by rw [hst]; intro hc; cases hc
    have hiss_nx : c.incarnation.send.iss.val ≤ c.incarnation.send.next.val := hiss_next hft
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl ((plan_syn_facts iR iM eR eM c (arrive.SYN ||| arrive.ACK) p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho).2 occ).1
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      cases hres : c.incarnation.resend with
      | No =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [↓reduceIte, hc_id] at h
        exact Or.inl ((plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h).2 occ).1
      | First =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact Or.inl ((plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h).2 occ).1
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl ((plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1).2 occ).1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [Bool.false_eq_true, ↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.First } = c := by cases c; simp_all
          rw [hc2] at hop
          exact Or.inr (Or.inl ⟨rfl, hop⟩)
      | Lost =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact Or.inl ((plan_new_facts iR iM eR eM c pl (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) hntw h).2 occ).1
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl ((plan_ack_facts iR iM eR eM c _ (hiss hft) (huna_max hft) hiss_nx (hnext_max hft) ho1).2 occ).1
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          unfold output.Conn.plan_resend at hop
          obtain ⟨⟨r2, b2⟩, hrb2, hop⟩ := bind_ok_inv hop; simp only [uncurry_apply_pair] at hop
          rw [hres] at hrb2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb2)
          simp only [↓reduceIte] at hop
          have hc2 : { c with incarnation.resend := conn.Resend.Lost } = c := by cases c; simp_all
          rw [hc2] at hop
          exact Or.inr (Or.inr ⟨rfl, hop⟩))
  · -- TimeWait
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl ((plan_ack_facts iR iM eR eM c p (hiss hft) (huna_max hft) (hiss_next hft) (hnext_max hft) ho).2 occ).1

#print axioms plan_owed_origin

#print axioms plan_gives_facts

#print axioms plan_gives_cursor

#print axioms plan_text_at_max

end TcpLayerTopTimersBurstSent
