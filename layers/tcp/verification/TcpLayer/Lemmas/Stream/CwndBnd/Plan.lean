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
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax

/-! # TcpLayerTopStreamCwndBndPlan: where a planned segment comes from, for `cwndBnd_new`

`plan_cwnd_walk`: a segment `output.Conn.plan` gives is one `PlanNew` describes (it starts at
SND.NXT and is a SYN, text within the send window and cwnd from SND.UNA, a FIN alone, a persist
probe or Limited Transmit), or the segment `plan_first` owes again (a fast retransmit, a partial
acknowledgment's retransmission, or the one-octet resend into a zero window), or the lost segment
`plan_lost` gives (RFC 6675 section 4, `NextSeg` rule 1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
open TcpLayerTopTimersWake (far_val)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
open TcpLayerTopTimersBurstSent
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamCwndBnd

theorem plan_cwnd_walk {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hiss : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hiss_next : HasFourTuple c.incarnation.state → c.incarnation.send.iss.val ≤ c.incarnation.send.next.val)
    (hnext_max : HasFourTuple c.incarnation.state → c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (huna_max : HasFourTuple c.incarnation.state → c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    (PlanNew c pl ∧ PlanRespectsInitialWindow c pl) ∨
      (c.incarnation.resend = .First ∧ output.Conn.plan_first iR iM eR eM c = ok (some pl)) ∨
      (c.incarnation.resend = .Lost ∧ output.Conn.plan_lost iR iM eR eM c = ok (some pl)) := by
  have ack {p : output.Plan} (four : HasFourTuple c.incarnation.state)
      (run : output.Conn.plan_ack iR iM eR eM c = ok (some p)) :
      PlanNew c p ∧ PlanRespectsInitialWindow c p := by
    obtain ⟨facts, new⟩ := plan_ack_facts iR iM eR eM c p (hiss four) (huna_max four)
      (hiss_next four) (hnext_max four) run
    exact ⟨new, plan_initial_of_quiet facts.seq_le_max (plan_ack_quiet iR iM eR eM c p run).1⟩
  have syn {flags : U8} {p : output.Plan} (four : HasFourTuple c.incarnation.state)
      (bit : (((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true)
      (run : output.Conn.plan_syn iR iM eR eM c flags = ok (some p)) :
      PlanNew c p ∧ PlanRespectsInitialWindow c p := by
    obtain ⟨facts, new⟩ := plan_syn_facts iR iM eR eM c flags p (hiss four) (huna_max four)
      (hiss_next four) (hnext_max four) bit run
    refine ⟨new, plan_initial_of_quiet facts.seq_le_max ?_⟩
    unfold output.Conn.plan_syn at run
    split at run
    · obtain rfl := Option.some.inj (ok_inj run)
      rfl
    · exact (plan_ack_quiet iR iM eR eM c p run).1
  have newPlan {p : output.Plan} (four : HasFourTuple c.incarnation.state)
      (openState : c.incarnation.state ≠ .TimeWait)
      (run : output.Conn.plan_new iR iM eR eM c = ok (.Segment p)) :
      PlanNew c p ∧ PlanRespectsInitialWindow c p := by
    obtain ⟨⟨_, new⟩, count⟩ := plan_new_counted_facts iR iM eR eM c p (hiss four)
      (huna_max four) (hiss_next four) (hnext_max four) openState run
    exact ⟨new, count⟩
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
      exact Or.inl <| syn hft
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
        exact Or.inl <| syn hft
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
          exact Or.inl ⟨fun _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, this, hsynb⟩))⟩,
            plan_initial_of_quiet (hnext_max hft) rfl⟩
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
          unfold output.segment_or_nothing at h
          cases o with
          | none => cases (ok_inj h)
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact Or.inl (ack hft ho)
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h; rw [hc_eq] at ho
        unfold output.segment_or_nothing at h
        cases o with
        | none => cases (ok_inj h)
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inl (ack hft ho)
  -- Established, FinWait1, FinWait2, CloseWait, Closing, LastAck
  any_goals (
    have hft : HasFourTuple c.incarnation.state := by rw [hst]; trivial
    have hntw : c.incarnation.state ≠ .TimeWait := by rw [hst]; intro hc; cases hc
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl <| syn hft
          (by unfold arrive.SYN arrive.ACK arrive.FIN; decide) ho
    · obtain ⟨⟨r_res, b_res⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hr_eq : r_res = c.incarnation.resend := by
        cases hr : c.incarnation.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hc_id : { c with incarnation.resend := r_res } = c := by rw [hr_eq]
      cases hres : c.incarnation.resend with
      | No =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [↓reduceIte, hc_id] at h
        exact Or.inl (newPlan hft hntw h)
      | First =>
        rw [hres] at hrb; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrb)
        simp only [Bool.false_eq_true, ↓reduceIte, hc_id] at h
        unfold output.Conn.plan_owed at h
        obtain ⟨op, hop, h⟩ := bind_ok_inv h
        cases op with
        | none =>
          exact Or.inl (newPlan hft hntw h)
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl (ack hft ho1)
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
          exact Or.inl (newPlan hft hntw h)
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              exact Or.inl (ack hft ho1)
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
      exact Or.inl (ack hft ho)

section Resends
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `plan_first`'s segment: the one-octet resend at SND.UNA into a zero window outside recovery,
or a segment from SND.UNA or past it that ends by SND.UNA + SND.WND (RFC 9293 section 3.8.6.2.1). -/
theorem plan_first_room (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) (htext : 0 < pl.text.val) :
    (c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.next = c.incarnation.send.una ∧
      c.incarnation.congestion.recovery = .None ∧ pl.seq = c.incarnation.send.una ∧
      pl.text.val = 1 ∧ 0 < c.incarnation.agreed.send_mss.val) ∨
    (c.incarnation.send.una.val ≤ pl.seq.val ∧
      pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
      pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
      (c.incarnation.send.una.val < pl.seq.val →
        min (UScalar.max .U64) (pl.seq.val + pl.text.val) ≤
          min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val))) := by
  unfold output.Conn.plan_first at h
  obtain ⟨⟨r0, b0⟩, hr0, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨dm0, hdm0, h⟩ := bind_ok_inv h
  have hdm0v := TcpLayerSegmentOut.data_mss_le iR iM eR eM _ dm0 hdm0
  split at h
  · rename_i hc
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := Option.some.inj (ok_inj h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨hw, hn⟩, _⟩, hb0⟩, _⟩, hdmpos⟩ := hc
    have hdmpos' : 0 < dm0.val := hdmpos
    have hrec : c.incarnation.congestion.recovery = .None := by
      cases hrc : c.incarnation.congestion.recovery
      · rfl
      all_goals (rw [hrc] at hr0; simp at hr0; obtain ⟨_, hb⟩ := hr0; subst hb; cases hb0)
    exact Or.inl ⟨hw, hn, hrec, rfl, rfl, by simp only at hdm0v; omega⟩
  · right
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
    have hfrmv := TcpLayerCongestion.max64_val hfrm
    obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
    obtain ⟨⟨start, avail⟩, hsa, h⟩ := bind_ok_inv h
    obtain ⟨w, hw, h⟩ := bind_ok_inv h
    have hwv : w.val = min (UScalar.max .U64)
        (c.incarnation.send.una.val + c.incarnation.send.window.val) := by
      rw [← ok_inj hw, core.num.U64.saturating_add_val_eq]
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    have hroomv := TcpLayerCongestion.sub0_val hroom
    obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
    have hdmv := TcpLayerSegmentOut.data_mss_le iR iM eR eM _ dm hdm
    obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
    have hi0v := TcpLayerCongestion.min64_val hi0
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    have hi1v := TcpLayerCongestion.min64_val hi1
    obtain ⟨p, hp, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i8, hi8, h⟩ := bind_ok_inv h
    have hi8v : i8.val = min (UScalar.max .U64) (start.val + p.text.val) := by
      rw [← ok_inj hi8, core.num.U64.saturating_add_val_eq]
    obtain ⟨i9, hi9, h⟩ := bind_ok_inv h
    have hi9v : i9.val = min (UScalar.max .U64)
        (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) := by
      rw [← ok_inj hi9, core.num.U64.saturating_add_val_eq]
    split at h
    · cases ok_inj h
    · rename_i hc
      obtain rfl := Option.some.inj (ok_inj h)
      obtain ⟨hseq, htxt⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c start i1 p hp
      have hcw : c.incarnation.send.una.val < start.val →
          min (UScalar.max .U64) (start.val + p.text.val) ≤
            min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) := by
        intro hlt
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at hc
        have hgt : ¬ (i9.val < i8.val) := hc.2 (show c.incarnation.send.una < start from hlt)
        omega
      have hstart : c.incarnation.send.una.val ≤ start.val := by
        split at hsa
        · obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hsa)
          unfold assemble.Runs.first_hole at hhole
          obtain ⟨_, _, hhole⟩ := bind_ok_inv hhole
          have := (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole).1
          omega
        · obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨_, _, hsa⟩ := bind_ok_inv hsa
          obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hsa)
          exact le_refl _
      rw [htxt] at htext hcw
      rw [hseq, htxt]
      simp only at hdmv
      refine ⟨hstart, by omega, by omega, hcw⟩

/-- `plan_lost`'s segment ends within cwnd and the send window from SND.UNA (RFC 5681 section 2,
RFC 9293 section 3.8.6.2.1). -/
theorem plan_lost_room (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) :
    c.incarnation.send.una.val ≤ pl.seq.val ∧
    min (UScalar.max .U64) (pl.seq.val + pl.text.val) ≤
      min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) ∧
    pl.seq.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
    pl.text.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.plan_lost at h
  obtain ⟨frm, hfrm, h⟩ := bind_ok_inv h
  have hfrmv := TcpLayerCongestion.max64_val hfrm
  obtain ⟨edge, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨hs, he⟩, hhole, h⟩ := bind_ok_inv h
  have hfb : frm.val ≤ hs.val := by
    unfold assemble.Runs.first_hole at hhole
    obtain ⟨_, _, hhole⟩ := bind_ok_inv hhole
    exact (TcpLayerSegmentOut.first_hole_bounds _ _ _ _ _ _ hhole).1
  simp only [uncurry_apply_pair] at h
  split at h
  · cases ok_inj h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨w, hw, h⟩ := bind_ok_inv h
    have hwv : w.val = min (UScalar.max .U64)
        (c.incarnation.send.una.val + c.incarnation.send.window.val) := by
      rw [← ok_inj hw, core.num.U64.saturating_add_val_eq]
    obtain ⟨room, hroom, h⟩ := bind_ok_inv h
    have hroomv := TcpLayerCongestion.sub0_val hroom
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨i4, hi4', h⟩ := bind_ok_inv h
    obtain ⟨dm, hdm, h⟩ := bind_ok_inv h
    have hdmv := TcpLayerSegmentOut.data_mss_le iR iM eR eM _ dm hdm
    obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
    have hi6v := TcpLayerCongestion.min64_val hi6
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have htextv := TcpLayerCongestion.min64_val htext
    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
    have hi4v : i4.val = min (UScalar.max .U64) (hs.val + text.val) := by
      rw [← ok_inj hi4, core.num.U64.saturating_add_val_eq]
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    have hi5v : i5.val = min (UScalar.max .U64)
        (c.incarnation.send.una.val + c.incarnation.congestion.cwnd.val) := by
      rw [← ok_inj hi5, core.num.U64.saturating_add_val_eq]
    split at h
    · cases ok_inj h
    · rename_i hcw
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcw
      have hcwv : ¬ (i5.val < i4.val) := hcw.2
      obtain ⟨p, hp, h⟩ := bind_ok_inv h
      obtain rfl := Option.some.inj (ok_inj h)
      obtain ⟨hseq, htxt⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM c hs text p hp
      rw [hseq, htxt]
      refine ⟨by omega, by omega, ?_, by omega⟩
      have htz : text.val ≠ 0 := fun hz => hcw.1 (UScalar.eq_of_val_eq hz)
      omega

end Resends

end TcpLayerTopStreamCwndBnd
