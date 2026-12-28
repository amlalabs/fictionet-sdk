import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import CodecMeaning.Copy
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.DataMss
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Effect.Output.PlanLimitedTransmit
import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Effect.Output.PlanNewTx
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanNewInitial
import TcpLayer.Effect.Output.PlanNewCold
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanOwed
import TcpLayer.Effect.Output.PlanResend
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Lemmas.PathRetry.PlanFacts

/-! # The text a plan carries fits the effective send MSS (`plan_text_fits`)

Every segment `output.Conn.plan` chooses carries at most `data_mss` octets of text
(RFC 9293 section 3.7.1, MUST-16: Eff.snd.MSS less the SACK option octets the segment
carries): new text and retransmissions take at most `data_mss` (or `data_mss_cold`, which is
`data_mss` whenever `COLD_TX` is set and at most SendMSS otherwise), a zero-window or persist
probe of one octet goes only when that bound is positive, and the hot planner, which takes
`agreed.send_mss`, runs only with `COLD_TX` clear, where `data_mss` is `agreed.send_mss`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopEmitPlanText

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerSegmentOut (fits_bounds sendable_unsent_val sendable_counted_val sendable_pick_val
  plan_again_fields)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The plan's text, when it has any, fits `data_mss` of the row. -/
def TextFits (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  0 < pl.text.val → ∃ dm, output.Conn.data_mss iR iM eR eM c = ok dm ∧ pl.text.val ≤ dm.val

export TcpLayerSegmentOut (data_mss_cold_le)
export TcpEffect (data_mss_hot data_mss_cold_eq)

theorem fits_of_le_dm (c : conn.Conn B E) (pl : output.Plan) (d : U64)
    (hd : output.Conn.data_mss iR iM eR eM c = ok d) (h : pl.text.val ≤ d.val) :
    TextFits iR iM eR eM c pl :=
  fun _ => ⟨d, hd, h⟩

theorem fits_of_zero (c : conn.Conn B E) (pl : output.Plan) (h : pl.text.val = 0) :
    TextFits iR iM eR eM c pl := by
  intro hp
  omega

/-- Text within `data_mss_cold` fits `data_mss`: with `COLD_TX` set the two are one, and
with it clear `data_mss` is SendMSS, which bounds `data_mss_cold`. -/
theorem fits_of_le_cold (c : conn.Conn B E) (pl : output.Plan) (m : U64)
    (hm : output.Conn.data_mss_cold iR iM eR eM c = ok m) (h : pl.text.val ≤ m.val) :
    TextFits iR iM eR eM c pl := by
  intro _
  by_cases h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · exact ⟨_, data_mss_hot iR iM eR eM c h0, Nat.le_trans h (data_mss_cold_le iR iM eR eM c m hm)⟩
  · exact ⟨m, by rw [data_mss_cold_eq iR iM eR eM c h0]; exact hm, h⟩

/-- Text within SendMSS fits `data_mss` while `COLD_TX` is clear. -/
theorem fits_of_hot (c : conn.Conn B E) (pl : output.Plan)
    (h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (h : pl.text.val ≤ c.incarnation.agreed.send_mss.val) :
    TextFits iR iM eR eM c pl :=
  fits_of_le_dm iR iM eR eM c pl _ (data_mss_hot iR iM eR eM c h0) h

/-- The masked cold bits clear clear `COLD_TX`. -/
theorem cold_tx_clear_of_mask (m : U8)
    (h : (m &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) = 0#u8) :
    (m &&& conn.COLD_TX) = 0#u8 := by
  have hv := congrArg UScalar.val h
  rw [UScalar.val_and, UScalar.val_or, UScalar.val_or] at hv
  have htx : conn.COLD_TX.val = 1 := conn.COLD_TX_val
  have hiw : conn.COLD_IW.val = 8 := conn.COLD_IW_val
  have hli : conn.COLD_LIMITED.val = 16 := conn.COLD_LIMITED_val
  rw [htx, hiw, hli] at hv
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, htx]
  have h25 : ((1 ||| 8) ||| 16 : Nat) = 25 := by decide
  rw [h25] at hv
  have hone : (1 : Nat) = 25 &&& 1 := by decide
  show m.val &&& 1 = (0#u8 : U8).val
  rw [hone, ← Nat.and_assoc, hv]
  simp

theorem eq_zero_of_not_bne (x : U8) (h : ¬ ((x != 0#u8) = true)) : x = 0#u8 :=
  Classical.byContradiction fun hne => h (bne_iff_ne.mpr hne)

private theorem plan_ack_text (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : pl.text.val = 0 := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  rfl

theorem plan_ack_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl :=
  fits_of_zero iR iM eR eM c pl (plan_ack_text iR iM eR eM c pl h)

/-- `plan_lost` takes at most `data_mss`. -/
theorem plan_lost_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl := by
  match (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp h with
  | .planned (mss := d) (mss_ok := hd) (min_mss_ok := hi6) (text_ok := ht) (plan_ok := hp) .. =>
    have hi6v := TcpEffect.min64_val hi6
    have htv := TcpEffect.min64_val ht
    obtain ⟨-, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    refine fits_of_le_dm iR iM eR eM c _ d hd ?_
    rw [e2]; omega

/-- `plan_first` takes at most `data_mss`, and its one-octet probe needs it positive. -/
theorem plan_first_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : TextFits iR iM eR eM c pl := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe (mss := d0) (mss_ok := hd0) (probe := hc) .. =>
    simp only [TcpEffect.planFirstZeroWinProbe, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hd1 : 0 < d0.val := hc.2
    exact fits_of_le_dm iR iM eR eM c _ d0 hd0 (by show (1#u64 : U64).val ≤ d0.val; simp; omega)
  | .planned (mss := dm) (mss_ok := hdm) (min1_ok := ht0) (min2_ok := ht) (again_ok := hp) .. =>
    have ht0v := TcpEffect.min64_val ht0
    have htv := TcpEffect.min64_val ht
    obtain ⟨-, e2⟩ := plan_again_fields iR iM eR eM _ _ _ _ hp
    refine fits_of_le_dm iR iM eR eM c _ dm hdm ?_
    rw [e2]; omega

/-- `plan_limited_transmit` takes at most `data_mss_cold`. -/
theorem plan_limited_transmit_fits (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_limited_transmit iR iM eR eM c u = ok (some pl)) :
    TextFits iR iM eR eM c pl := by
  match (TcpEffect.plan_limited_transmit_effect iR iM eR eM c u (some pl)).mp h with
  | .planned (mss := m) (text := t) (mss_ok := hm) (umin_ok := hi1) (text_ok := ht) .. =>
    have hi1v := TcpEffect.min64_val hi1
    have htv := TcpEffect.min64_val ht
    exact fits_of_le_cold iR iM eR eM c _ m hm (by show t.val ≤ m.val; omega)

/-- The keep-alive and owed-ACK tail of the planners: no text. -/
theorem tail_fits (c c1 : conn.Conn B E) (u : U64) (pl : output.Plan) (b2 : Bool)
    (h : (if ((b2 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.ack_owed)) = true then do
            let i ← c1.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack iR iM eR eM c1
            match o with
            | none =>
              if u > 0#u64 then ok output.Planned.Held
              else do
                let waits ← output.Conn.fin_unsent iR iM eR eM c1
                if waits then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (.Segment pl)) :
    TextFits iR iM eR eM c pl := by
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
    exact fits_of_zero iR iM eR eM c _ rfl
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h
    split at h
    · rw [TcpEffect.held_or_nothing_eq] at h; exact absurd (ok_inj h) TcpEffect.held_or_nothing_ne_segment
    · rename_i p
      have e := ok_inj h; simp only [output.Planned.Segment.injEq] at e; subst e
      exact fits_of_zero iR iM eR eM c _ (plan_ack_text iR iM eR eM c1 _ ho)

/-- `plan_ecn_hold` takes at most `data_mss_cold`. -/
theorem plan_ecn_hold_fits (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : TextFits iR iM eR eM c pl := by
  have tail : ∀ {out : output.Planned},
      TcpEffect.PlanEcnHoldTail iR iM eR eM c u out → out = .Segment pl → TextFits iR iM eR eM c pl := by
    intro out ht heq
    match ht with
    | .bare_fin .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact fits_of_zero iR iM eR eM c _ rfl
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact fits_of_zero iR iM eR eM c _ rfl
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact fits_of_zero iR iM eR eM c _ (plan_ack_text iR iM eR eM c _ ho)
    | .no_ack .. =>
      split at heq <;> cases heq
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | .data (mss := mss) (text := text) (mss_ok := hmss) (avail_ok := hi)
      (min1_ok := hi1) (min2_ok := htext) .. =>
    have hiv := sendable_unsent_val iR iM eR eM c u mss _ hi
    have hi1v := TcpEffect.min64_val hi1
    have htv := TcpEffect.min64_val htext
    have hle : text.val ≤ mss.val := by rcases hiv with h0 | ⟨_, h2⟩ <;> omega
    exact fits_of_le_cold iR iM eR eM c _ mss hmss hle
  | .zero_text (tail_run := ht) .. => exact tail ht rfl
  | .no_room (tail_run := ht) .. => exact tail ht rfl

/-- The `COLD_TX` planner takes at most `data_mss_cold`. -/
theorem plan_new_tx_fits (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hs : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    TextFits iR iM eR eM c pl := by
  have handle_tail : ∀ {mss tsRoom : U64} {epHolds : Bool} {out : output.Planned},
      output.Conn.data_mss_cold iR iM eR eM c = ok mss →
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss tsRoom epHolds out →
      out = .Segment pl → TextFits iR iM eR eM c pl := by
    intro mss tsRoom epHolds out hmss htail heq
    match htail with
    | .persist_probe (fits := fits) (persist_guard := hc) (fits_ok := hi0) (min_ok := hf) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have hfv := TcpEffect.min64_val hf
      have hm0 : 0 < mss.val := by
        simp only [TcpEffect.planNewTxPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.2
      by_cases hpos : fits > 0#u64
      · have hm := (fits_bounds iR iM eR eM c u mss _ hi0).2.1
        exact fits_of_le_cold iR iM eR eM c _ mss hmss
          (by dsimp only; simp only [hpos, ↓reduceIte]; omega)
      · exact fits_of_le_cold iR iM eR eM c _ mss hmss
          (by dsimp only; simp only [hpos, ↓reduceIte]; show (1#u64 : U64).val ≤ mss.val; simp; omega)
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact fits_of_zero iR iM eR eM c _ rfl
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_fits iR iM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  have handle_tx : ∀ {out : output.Planned},
      TcpEffect.PlanNewTxRun iR iM eR eM c u counted out →
      out = .Segment pl → TextFits iR iM eR eM c pl := by
    intro out hrun heq
    match hrun with
    | .ecn_hold (ecn_ok := hecn) .. =>
      rw [heq] at hecn
      exact plan_ecn_hold_fits iR iM eR eM c u pl hecn
    | .send (mss := mss) (text := text) (mss_ok := hmss) (text_run := htext) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have htv : text.val ≤ mss.val := by
        cases htext with
        | no_room => exact Nat.zero_le _
        | direct _ hi0 hraw _ =>
          have hi0_v := sendable_pick_val iR iM eR eM c counted u mss _ hi0
          have hraw_le := TcpEffect.min64_val hraw
          rcases hi0_v with h0 | ⟨_, h2⟩ <;> omega
        | sack_cwnd_full => exact Nat.zero_le _
        | sack_capped _ hi0 hraw _ _ _ _ _ _ hcap =>
          have hi0_v := sendable_pick_val iR iM eR eM c counted u mss _ hi0
          have hraw_le := TcpEffect.min64_val hraw
          have hcap_le := TcpEffect.min64_val hcap
          rcases hi0_v with h0 | ⟨_, h2⟩ <;> omega
      exact fits_of_le_cold iR iM eR eM c _ mss hmss htv
    | .zero_text (mss_ok := hmss) (tail_run := htail) .. =>
      exact handle_tail hmss htail heq
    | .held_by_ep (mss_ok := hmss) (tail_run := htail) .. =>
      exact handle_tail hmss htail heq
  exact handle_tx ((TcpEffect.plan_new_tx_effect iR iM eR eM c u counted (.Segment pl)).mp hs) rfl

/-- The hot tail (`plan_new_text`) with `COLD_TX` clear takes at most SendMSS. -/
theorem plan_new_text_fits (c : conn.Conn B E) (u t : U64) (pl : output.Plan)
    (h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
    (htv : t.val ≤ c.incarnation.agreed.send_mss.val)
    (hs : output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl)) :
    TextFits iR iM eR eM c pl := by
  have handle_text : ∀ {out : output.Planned},
      TcpEffect.PlanNewTextRun iR iM eR eM c u t out →
      out = .Segment pl → TextFits iR iM eR eM c pl := by
    intro out hrun heq
    match hrun with
    | .segment .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact fits_of_hot iR iM eR eM c _ h0 htv
    | .persist (fits := fits) (persist_guard := hc) (fits_ok := hf) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have hmss0 : 0 < c.incarnation.agreed.send_mss.val := by
        simp only [TcpEffect.planNewTextPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2
      by_cases hpos : fits > 0#u64
      · exact fits_of_hot iR iM eR eM c _ h0
          (by dsimp only; simp only [hpos, ↓reduceIte]; exact (fits_bounds iR iM eR eM _ _ _ _ hf).2.1)
      · exact fits_of_hot iR iM eR eM c _ h0
          (by dsimp only; simp only [hpos, ↓reduceIte]; show (1#u64 : U64).val ≤ _; simp; omega)
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact fits_of_zero iR iM eR eM c _ rfl
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_fits iR iM eR eM c _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  exact handle_text ((TcpEffect.plan_new_text_effect iR iM eR eM c u t (.Segment pl)).mp hs) rfl

/-- **Every segment `plan` chooses carries at most `data_mss` octets of text.** -/
theorem plan_text_fits (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) : TextFits iR iM eR eM c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have syn : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → TextFits iR iM eR eM c pl := by
    intro f hs
    cases (TcpEffect.plan_syn_effect iR iM eR eM c f _).mp hs with
    | syn _ => exact fits_of_zero iR iM eR eM c _ rfl
    | ack _ ack => exact plan_ack_fits iR iM eR eM c pl ack
  have handle_cold : ∀ (u : U64),
      output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
    intro u hs
    match (TcpEffect.plan_new_cold_effect iR iM eR eM c u (.Segment pl)).mp hs with
    | .limited_transmit (lt_ok := hlimited) =>
      exact plan_limited_transmit_fits iR iM eR eM c u pl hlimited
    | .initial (initial_ok := hinit) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM c u (.Segment pl)).mp hinit with
      | .cold_tx (tx_ok := htx) .. => exact plan_new_tx_fits iR iM eR eM c u true pl htx
      | .hot_pos (text := t1) (clear := h0) (counted_ok := ht1) (text_ok := htext) .. =>
        have htv : t1.val ≤ c.incarnation.agreed.send_mss.val := by
          rcases sendable_counted_val iR iM eR eM c u c.incarnation.agreed.send_mss t1 ht1 with
            h0' | ⟨_, h2⟩ <;> omega
        exact plan_new_text_fits iR iM eR eM c u t1 pl h0 htv htext
      | .hot_zero (clear := h0) (text_ok := htext) .. =>
        exact plan_new_text_fits iR iM eR eM c u 0#u64 pl h0 (Nat.zero_le _) htext
    | .tx (tx_ok := htx) .. => exact plan_new_tx_fits iR iM eR eM c u false pl htx
  have nw : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
    intro hs
    match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp hs with
    | .ack_only (ack_ok := ho) (seg_ok := hseg) .. =>
      have := son _ hseg; subst this
      exact plan_ack_fits iR iM eR eM _ _ ho
    | .cold (unsent := u) (cold_ok := hcold) .. =>
      exact handle_cold u hcold
    | .warm_zero (not_cold := hnc) (text_ok := htext) .. =>
      have h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 :=
        cold_tx_clear_of_mask _ hnc
      exact plan_new_text_fits iR iM eR eM c 0#u64 0#u64 pl h0 (Nat.zero_le _) htext
    | .warm_pos (unsent := u) (text := t1) (not_cold := hnc) (sendable_ok := ht1)
        (text_ok := htext) .. =>
      have h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 :=
        cold_tx_clear_of_mask _ hnc
      have htv : t1.val ≤ c.incarnation.agreed.send_mss.val := by
        rcases sendable_unsent_val iR iM eR eM c u c.incarnation.agreed.send_mss t1 ht1 with
          h0' | ⟨_, h2⟩ <;> omega
      exact plan_new_text_fits iR iM eR eM c u t1 pl h0 htv htext
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → TextFits iR iM eR eM c pl := by
    intro hs
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp hs with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact syn _ planned
    | pathRetry _ _ _ retry _ => exact TcpLayerPathRetryPlan.text_fits retry
    | pathRetryAck _ _ _ _ _ ack => exact plan_ack_fits iR iM eR eM c _ ack
    | fresh _ _ _ hs => exact nw hs
    | owed _ _ hs =>
      match (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp hs with
      | .none (new_ok := hnew) .. => exact nw hnew
      | .direct (resend_some := ho) .. =>
        match (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp ho with
        | .lost (lost_ok := hlost) .. => exact plan_lost_fits iR iM eR eM c _ hlost
        | .first (first_ok := hfirst) .. => exact plan_first_fits iR iM eR eM c _ hfirst
      | .held_ack (ack_some := ho1) .. => exact plan_ack_fits iR iM eR eM _ _ ho1
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) →
      TextFits iR iM eR eM c pl := by
    intro hs
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp hs with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact syn _ planned
    | fin _ _ _ => exact fits_of_zero iR iM eR eM c _ rfl
    | ack _ _ ack seg =>
      have := son _ seg; subst this
      exact plan_ack_fits iR iM eR eM c pl ack
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack _ ack seg =>
    have := son _ seg; subst this
    exact plan_ack_fits iR iM eR eM c pl ack
  | syn _ planned seg =>
    have := son _ seg; subst this
    exact syn _ planned
  | synReceived _ run => exact syn_rcvd run
  | opened _ run => exact opn run

end plan

end TcpLayerTopEmitPlanText
