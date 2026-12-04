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

private theorem fin_goes_sent_le' (c : conn.Conn B E) (text unsent : U64) (at0 : U64)
    (h : output.Conn.fin_goes iR iM eR eM c text unsent = ok true)
    (hs : c.incarnation.send.fin = conn.Fin.Sent at0) :
    c.incarnation.send.next.val ≤ at0.val := by
  unfold output.Conn.fin_goes at h
  rw [hs] at h
  have h1 := ok_inj h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1

theorem planQuiet_of_ack (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : PlanQuiet pl :=
  TcpLayerTopTimersBurstSent.plan_ack_quiet iR iM eR eM c pl h

theorem planQuiet_ka (seq : U64) : PlanQuiet { seq := seq, text := 0#u64, flags := arrive.ACK } :=
  ⟨rfl, show (arrive.ACK &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 by
    unfold arrive.ACK arrive.SYN arrive.FIN; decide⟩

/-- The ECN timer hold plans no sequence space at SND.NXT = SND.MAX past a sent FIN. -/
theorem ecn_hold_quiet (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hnxt : c.incarnation.send.next = c.incarnation.send.max)
    (hfin : ∀ at0 : U64, c.incarnation.send.fin = .Sent at0 → at0.val < c.incarnation.send.max.val)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : PlanQuiet pl := by
  unfold output.Conn.plan_ecn_hold at h
  obtain ⟨mss, -, h⟩ := bind_ok_inv h
  obtain ⟨ts, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨f, fs⟩, hf, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hf_eq : f = c.incarnation.send.fin := by
    cases hfc : c.incarnation.send.fin <;> rw [hfc] at hf <;> exact (Prod.mk.inj (ok_inj hf)).1.symm
  have hfs : fs = true → ∃ at0, c.incarnation.send.fin = .Sent at0 := by
    intro hs
    cases hfc : c.incarnation.send.fin with
    | None => rw [hfc] at hf; rw [(Prod.mk.inj (ok_inj hf)).2.symm] at hs; cases hs
    | Queued => rw [hfc] at hf; rw [(Prod.mk.inj (ok_inj hf)).2.symm] at hs; cases hs
    | Sent at0 => exact ⟨at0, rfl⟩
  have hc_eq : ({ c with incarnation := { c.incarnation with
      send := { c.incarnation.send with fin := f } } } : conn.Conn B E) = c := by rw [hf_eq]
  rw [hc_eq] at h
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨r0, hr0, hv⟩ := TcpLayerScoreboard.ok_of_spec
    (TcpLayerAcceptable.sub0_spec c.incarnation.send.max c.incarnation.send.next)
  have hroom0 : room.val = 0 := by
    rw [ok_inj (hroom.symm.trans hr0), hv, hnxt]; omega
  split at h
  · rename_i hc
    exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have := hc.1.1.1
    simp only [gt_iff_lt, UScalar.lt_equiv] at this
    have z : (0#u64 : U64).val = 0 := rfl
    omega
  · obtain ⟨b, hb, h⟩ := bind_ok_inv h
    split at h
    · rename_i hc
      exfalso
      simp only [Bool.and_eq_true] at hc
      obtain ⟨at0, hat⟩ := hfs hc.1
      rw [hc.2] at hb
      have hle := fin_goes_sent_le' iR iM eR eM c 0#u64 u at0 hb hat
      have := hfin at0 hat
      rw [hnxt] at hle
      omega
    · obtain ⟨b1, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨i2, -, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact planQuiet_ka i2
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp only [hu, ↓reduceIte] at h <;> cases ok_inj h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact planQuiet_of_ack iR iM eR eM c p ho

/-- The `COLD_TX` planner in fast recovery: what it sends with sequence space goes while the
round's budget has room. -/
theorem new_tx_gate (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (F : FastRow c)
    (h : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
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
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · rename_i hgo
      right; left
      simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
        decide_eq_true_eq] at hgo
      rcases hgo with hno | ⟨-, hlt⟩
      · have hn2 : ¬ (c.incarnation.send_cold.ep_seg_sent ≥ c.incarnation.send_cold.ep_seg_budget) := by
          intro hge; rw [hhold_eq] at hno; simp [hge] at hno
        exact Nat.lt_of_not_le (fun h => hn2 h)
      · rw [UScalar.lt_equiv] at hlt
        exact hlt
    · rename_i hstop
      left
      have hhold_t : hold = true := by
        simp only [Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
          decide_eq_true_eq, not_or] at hstop
        exact Classical.not_not.mp hstop.1
      obtain ⟨b1, -, h⟩ := bind_ok_inv h
      split at h
      · rename_i hp
        exfalso
        rw [hhold_t] at hp
        simp at hp
      · obtain ⟨b2, -, h⟩ := bind_ok_inv h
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
theorem new_cold_gate (c : conn.Conn B E) (u : U64) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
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
      · exact new_tx_gate iR iM eR eM c u true pl F h
      · rename_i hiw htx
        exfalso
        have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask F.cold
        exact tail.2 ⟨bne_iff_ne.mp hiw, by by_contra hne; exact htx (bne_iff_ne.mpr hne)⟩
    · exact new_tx_gate iR iM eR eM c u false pl F h

/-- `plan_new` in fast recovery: `COLD_TX` is set, so the cold planner runs. -/
theorem new_gate (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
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
      FastPlanGate iR iM eR eM c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · exact new_cold_gate iR iM eR eM c u pl F hb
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
theorem owed_gate (c : conn.Conn B E) (pl : output.Plan) (F : FastRow c)
    (hres : c.incarnation.resend ≠ .No)
    (h : output.Conn.plan_owed iR iM eR eM c = ok (.Segment pl)) :
    FastPlanGate iR iM eR eM c pl := by
  unfold output.Conn.plan_owed at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | none => exact new_gate iR iM eR eM c pl F h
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
      | Lost => exact Or.inr (Or.inl (F.lost hr))
      | First =>
        rw [hr] at ho
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ho
        rcases F.first hr with hlt | ⟨hrep, hpa⟩
        · exact Or.inr (Or.inl hlt)
        · refine Or.inr (Or.inr ⟨hr, hrep, hpa, ?_⟩)
          have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.First } } :
              conn.Conn B E) = c := by rw [← hr]
          rw [hc_eq] at ho
          exact ho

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
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl (planQuiet_of_ack iR iM eR eM c p ho)
  have syn_ack : ∀ (fl : U8) (o : Option output.Plan),
      output.Conn.plan_syn iR iM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → FastPlanGate iR iM eR eM c pl := by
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
      · exact new_gate iR iM eR eM c pl F h
      · exact owed_gate iR iM eR eM c pl F (by rw [hr]; intro h0; cases h0) h
      · exact owed_gate iR iM eR eM c pl F (by rw [hr]; intro h0; cases h0) h)
  | (obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing o ho h)

end GatePlan

end TcpLayerTopTimersRowEmitResidual
