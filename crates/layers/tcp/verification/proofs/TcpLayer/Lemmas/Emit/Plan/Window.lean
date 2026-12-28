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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.PlanLost
import TcpLayer.Effect.Output.PlanFirst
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

/-! # Row emit: every planned segment lies in the send window

`plan_window`: every segment `output.Conn.plan` plans (`crates/layers/tcp/src/output.rs`) has no text,
ends in the open window (`openWindow`), or is one octet at or below SND.UNA (the zero-window probe of
`plan_first`, the persist probe of `plan_no_resend` with SND.MAX = SND.UNA). Used by the
`DataWindowOk` and `OfferedEdgeOk` clauses of the row emit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok)

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopEmitPlanWindow

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A planned segment carries no text, ends in the open window (`openWindow`), or is one octet at or
below SND.UNA. -/
def PlanInWindow (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  pl.text.val = 0 ∨
    pl.seq.val + pl.text.val ≤
      c.incarnation.send.una.val + TcpEffect.openWindow c.incarnation.send ∨
    (pl.text.val = 1 ∧ pl.seq.val ≤ c.incarnation.send.una.val)

theorem plan_first_window (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_first iR iM eR eM c = ok (some pl)) : PlanInWindow c pl := by
  match (TcpEffect.plan_first_effect iR iM eR eM c (some pl)).mp h with
  | .probe .. => exact Or.inr (Or.inr ⟨rfl, le_refl _⟩)
  | .planned (start := start) (room := room) (text := text)
      (room_ok := hroom) (min2_ok := hi6) (again_ok := hp) .. =>
    have hroomv := TcpLayerScoreboard.sub0_val hroom
    have hi6v := TcpEffect.min64_val hi6
    obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
    have hwv : (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window).val =
        min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.send.window.val) :=
      core.num.U64.saturating_add_val_eq _ _
    have hsb : start.val ≤ UScalar.max .U64 := by
      have := start.hBounds
      rw [UScalar.max_def]
      simp only [UScalarTy.numBits] at this ⊢
      omega
    have := TcpEffect.window_le_openWindow c.incarnation.send
    rw [PlanInWindow, e1, e2]
    rcases Nat.eq_zero_or_pos text.val with h0 | hpos
    · exact Or.inl h0
    · right; left; omega

theorem plan_lost_window (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_lost iR iM eR eM c = ok (some pl)) : PlanInWindow c pl := by
  match (TcpEffect.plan_lost_effect iR iM eR eM c (some pl)).mp h with
  | .planned (hStart := hs) (room := room) (text := text)
      (room_ok := hroom) (text_ok := htext) (plan_ok := hp) .. =>
    have hroomv := TcpLayerScoreboard.sub0_val hroom
    have htextv := TcpEffect.min64_val htext
    obtain ⟨e1, e2⟩ := TcpLayerSegmentOut.plan_again_fields iR iM eR eM _ _ _ _ hp
    have hwv : (core.num.U64.saturating_add c.incarnation.send.una c.incarnation.send.window).val =
        min (UScalar.max .U64) (c.incarnation.send.una.val + c.incarnation.send.window.val) :=
      core.num.U64.saturating_add_val_eq _ _
    have hsb : hs.val ≤ UScalar.max .U64 := by
      have := hs.hBounds
      rw [UScalar.max_def]
      simp only [UScalarTy.numBits] at this ⊢
      omega
    have := TcpEffect.window_le_openWindow c.incarnation.send
    rw [PlanInWindow, e1, e2]
    rcases Nat.eq_zero_or_pos text.val with h0 | hpos
    · exact Or.inl h0
    · right; left; omega

theorem piw_next (c : conn.Conn B E) (pl : output.Plan) (hseq : pl.seq = c.incarnation.send.next)
    (h : pl.text.val = 0 ∨ c.incarnation.send.next.val + pl.text.val ≤
      c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val) :
    PlanInWindow c pl := by
  rcases h with h0 | h1
  · exact Or.inl h0
  · right; left; rw [hseq]; omega

theorem piw_probe (c : conn.Conn B E) (pl : output.Plan) (hseq : pl.seq = c.incarnation.send.next)
    (htext : pl.text.val = 1) (hmu : c.incarnation.send.max = c.incarnation.send.una)
    (hnm : c.incarnation.send.next.val ≤ c.incarnation.send.max.val) : PlanInWindow c pl := by
  right; right
  refine ⟨htext, ?_⟩
  rw [hseq, ← hmu]; exact hnm

theorem plan_ack_zero (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : pl.text.val = 0 := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  rfl

theorem plan_ack_text (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) : PlanInWindow c pl :=
  Or.inl (plan_ack_zero iR iM eR eM c pl h)

theorem plan_ecn_hold_window (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : PlanInWindow c pl := by
  have handle_tail : ∀ {out : output.Planned},
      TcpEffect.PlanEcnHoldTail iR iM eR eM c u out → out = .Segment pl → PlanInWindow c pl := by
    intro out ht heq
    match ht with
    | .bare_fin .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inl rfl
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inl rfl
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact plan_ack_text iR iM eR eM _ _ ho
    | .no_ack .. =>
      split at heq <;> cases heq
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM c u (.Segment pl)).mp h with
  | .data (mss := mss) (avail_ok := hi) (min1_ok := hi1) (min2_ok := htext) .. =>
    have hiv := TcpLayerSegmentOut.sendable_unsent_val iR iM eR eM c u mss _ hi
    have hi1v := TcpEffect.min64_val hi1
    have htv := TcpEffect.min64_val htext
    apply piw_next c _ rfl
    rcases hiv with h0 | ⟨h1, _⟩
    · left; dsimp only; omega
    · right; dsimp only; omega
  | .zero_text (tail_run := ht) .. => exact handle_tail ht rfl
  | .no_room (tail_run := ht) .. => exact handle_tail ht rfl

theorem plan_window (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hnm : c.incarnation.send.next.val ≤ c.incarnation.send.max.val) :
    PlanInWindow c pl := by
  have son : ∀ o, output.segment_or_nothing o = ok (.Segment pl) → o = some pl :=
    fun _ ho => TcpEffect.segment_or_nothing_segment.mp ho
  have syn : ∀ f, output.Conn.plan_syn iR iM eR eM c f = ok (some pl) → PlanInWindow c pl := by
    intro f hs
    cases (TcpEffect.plan_syn_effect iR iM eR eM c f _).mp hs with
    | syn _ => exact Or.inl rfl
    | ack _ ack => exact plan_ack_text iR iM eR eM c pl ack
  have handle_tx_tail : ∀ (u mss ts_room : U64) (ep_holds : Bool) {out : output.Planned},
      TcpEffect.PlanNewTxTail iR iM eR eM c u mss ts_room ep_holds out →
      out = .Segment pl → PlanInWindow c pl := by
    intro u mss ts_room ep_holds out htail heq
    match htail with
    | .persist_probe (fits := fits) (persist_guard := hc) (fits_ok := hi0) (min_ok := hf) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      have hfv := TcpEffect.min64_val hf
      by_cases hpos : fits > 0#u64
      · simp only [hpos, ↓reduceIte]
        rcases TcpLayerSegmentOut.fits_val iR iM eR eM c u mss _ hi0 with h1 | h0
        · exact piw_next c _ rfl (Or.inr (by dsimp only; omega))
        · exact Or.inl (by dsimp only; omega)
      · simp only [hpos, ↓reduceIte]
        have hmu : c.incarnation.send.max = c.incarnation.send.una := by
          simp only [TcpEffect.planNewTxPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1.1.1.2
        exact piw_probe c _ rfl (by simp) hmu hnm
    | .keep_alive .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inl rfl
    | .ack (ack_ok := ho) .. =>
      have e := output.Planned.Segment.inj heq; subst e
      exact Or.inl (plan_ack_zero iR iM eR eM c _ ho)
    | .no_ack .. =>
      split at heq <;> cases heq
  have handle_tx : ∀ (c' : conn.Conn B E) (u : U64) (counted : Bool),
      c' = c → output.Conn.plan_new_tx iR iM eR eM c' u counted = ok (.Segment pl) → PlanInWindow c pl := by
    intro c' u counted hceq hs
    rcases hceq with rfl
    have hrun : ∀ {out : output.Planned},
        TcpEffect.PlanNewTxRun iR iM eR eM c' u counted out →
        out = .Segment pl → PlanInWindow c' pl := by
      intro out htx heq
      match htx with
      | .ecn_hold (ecn_ok := hecn) .. =>
        rw [heq] at hecn
        exact plan_ecn_hold_window iR iM eR eM _ _ _ hecn
      | .send (mss := mss) (text := text) (text_run := htext) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        have htv : text.val = 0 ∨
            c'.incarnation.send.next.val + text.val ≤
              c'.incarnation.send.una.val + min (TcpEffect.openWindow c'.incarnation.send) c'.incarnation.congestion.cwnd.val := by
          cases htext with
          | no_room => exact Or.inl rfl
          | direct _ hi0 hraw _ =>
            have hi0_v := TcpLayerSegmentOut.sendable_pick_val iR iM eR eM c' counted u mss _ hi0
            have hraw_le := TcpEffect.min64_val hraw
            rcases hi0_v with h0 | ⟨h1, _⟩
            · left; omega
            · by_cases hi0z : text.val = 0
              · exact Or.inl hi0z
              · exact Or.inr (by omega)
          | sack_cwnd_full => exact Or.inl rfl
          | sack_capped _ hi0 hraw _ _ _ _ _ _ hcap =>
            have hi0_v := TcpLayerSegmentOut.sendable_pick_val iR iM eR eM c' counted u mss _ hi0
            have hraw_le := TcpEffect.min64_val hraw
            have hcap_le := TcpEffect.min64_val hcap
            rcases hi0_v with h0 | ⟨h1, _⟩
            · left; omega
            · by_cases hi0z : text.val = 0
              · exact Or.inl hi0z
              · exact Or.inr (by omega)
        rcases htv with h0 | h1
        · exact Or.inl h0
        · exact piw_next _ _ rfl (Or.inr h1)
      | .zero_text (tail_run := htail) .. => exact handle_tx_tail u _ _ _ htail heq
      | .held_by_ep (tail_run := htail) .. => exact handle_tx_tail u _ _ _ htail heq
    exact hrun ((TcpEffect.plan_new_tx_effect iR iM eR eM c' u counted (.Segment pl)).mp hs) rfl
  have handle_text : ∀ (u t : U64),
      (t.val = 0 ∨ (c.incarnation.send.next.val + t.val ≤
        c.incarnation.send.una.val + min (TcpEffect.openWindow c.incarnation.send) c.incarnation.congestion.cwnd.val ∧
        t.val ≤ c.incarnation.agreed.send_mss.val)) →
      output.Conn.plan_new_text iR iM eR eM c u t = ok (.Segment pl) → PlanInWindow c pl := by
    intro u t htv hs
    have hrun : ∀ {out : output.Planned},
        TcpEffect.PlanNewTextRun iR iM eR eM c u t out →
        out = .Segment pl → PlanInWindow c pl := by
      intro out htxt heq
      match htxt with
      | .segment .. =>
        have e := output.Planned.Segment.inj heq; subst e
        rcases htv with h0 | h1
        · exact Or.inl h0
        · exact piw_next _ _ rfl (Or.inr h1.1)
      | .persist (fits := fits) (persist_guard := hc) (fits_ok := hf) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        by_cases hpos : fits > 0#u64
        · simp only [hpos, ↓reduceIte]
          rcases TcpLayerSegmentOut.fits_val iR iM eR eM _ _ _ _ hf with h1 | h0
          · exact piw_next _ _ rfl (Or.inr h1)
          · exact Or.inl h0
        · simp only [hpos, ↓reduceIte]
          have hmu : c.incarnation.send.max = c.incarnation.send.una := by
            simp only [TcpEffect.planNewTextPersistGuard, Bool.and_eq_true, decide_eq_true_eq] at hc
            exact hc.1.1.2
          exact piw_probe _ _ rfl (by simp) hmu hnm
      | .keep_alive .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact Or.inl rfl
      | .ack (ack_ok := ho) .. =>
        have e := output.Planned.Segment.inj heq; subst e
        exact plan_ack_text iR iM eR eM c _ ho
      | .no_ack .. =>
        split at heq <;> cases heq
    exact hrun ((TcpEffect.plan_new_text_effect iR iM eR eM c u t (.Segment pl)).mp hs) rfl
  have handle_cold : ∀ (c' : conn.Conn B E) (u : U64),
      c' = c → output.Conn.plan_new_cold iR iM eR eM c' u = ok (.Segment pl) → PlanInWindow c pl := by
    intro c' u hceq hs
    rcases hceq with rfl
    match (TcpEffect.plan_new_cold_effect iR iM eR eM c' u (.Segment pl)).mp hs with
    | .limited_transmit (lt_ok := hlimited) =>
      obtain ⟨lb, hseqn, -⟩ := TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c' u pl hlimited
      obtain ⟨_, _, _, _, _, _, win, _, _⟩ := lb
      have := TcpEffect.window_le_openWindow c'.incarnation.send
      right; left; rw [hseqn]; omega
    | .initial (initial_ok := hinit) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM c' u (.Segment pl)).mp hinit with
      | .cold_tx (tx_ok := htx) .. => exact handle_tx c' u true rfl htx
      | .hot_pos (counted_ok := ht1) (text_ok := htext) .. =>
        exact handle_text u _ (TcpLayerSegmentOut.sendable_counted_val iR iM eR eM c' u c'.incarnation.agreed.send_mss _ ht1) htext
      | .hot_zero (text_ok := htext) .. =>
        exact handle_text u 0#u64 (Or.inl rfl) htext
    | .tx (tx_ok := htx) .. => exact handle_tx c' u false rfl htx
  have nw : output.Conn.plan_no_resend iR iM eR eM c = ok (.Segment pl) → PlanInWindow c pl := by
    intro hs
    match (TcpEffect.plan_no_resend_effect iR iM eR eM c (.Segment pl)).mp hs with
    | .ack_only (ack_ok := ho) (seg_ok := hseg) .. =>
      have := son _ hseg; subst this
      exact plan_ack_text iR iM eR eM _ _ ho
    | .cold (unsent := u) (cold_ok := hcold) .. =>
      exact handle_cold _ u rfl hcold
    | .warm_zero (text_ok := htext) .. =>
      exact handle_text 0#u64 0#u64 (Or.inl rfl) htext
    | .warm_pos (unsent := u) (sendable_ok := ht1) (text_ok := htext) .. =>
      exact handle_text u _ (TcpLayerSegmentOut.sendable_unsent_val iR iM eR eM c u c.incarnation.agreed.send_mss _ ht1) htext
  have opn : output.Conn.plan_open iR iM eR eM c = ok (.Segment pl) → PlanInWindow c pl := by
    intro hs
    cases (TcpEffect.plan_open_effect iR iM eR eM c _).mp hs with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact syn _ planned
    | pathRetry _ _ _ retry _ =>
      obtain ⟨_, _, _, _, within, _, _⟩ := TcpLayerFlight.plan_path_retry_some_pure retry
      have := TcpEffect.window_le_openWindow c.incarnation.send
      exact Or.inr (Or.inl (by omega))
    | pathRetryAck _ _ _ _ _ ack => exact plan_ack_text iR iM eR eM _ _ ack
    | fresh _ _ _ hs => exact nw hs
    | owed _ _ hs =>
      match (TcpEffect.plan_owed_effect iR iM eR eM c (.Segment pl)).mp hs with
      | .none (new_ok := hnew) .. => exact nw hnew
      | .direct (resend_some := ho) .. =>
        match (TcpEffect.plan_resend_effect iR iM eR eM c (some pl)).mp ho with
        | .lost (lost_ok := hpl) .. => exact plan_lost_window iR iM eR eM c _ hpl
        | .first (first_ok := hp) .. => exact plan_first_window iR iM eR eM c _ hp
      | .held_ack (ack_some := ho1) .. => exact plan_ack_text iR iM eR eM _ _ ho1
  have syn_rcvd : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) → PlanInWindow c pl := by
    intro hs
    cases (TcpEffect.plan_syn_received_effect iR iM eR eM c _).mp hs with
    | syn _ planned seg =>
      have := son _ seg; subst this
      exact syn _ planned
    | fin _ _ _ => exact Or.inl rfl
    | ack _ _ ack seg =>
      have := son _ seg; subst this
      exact plan_ack_text iR iM eR eM c pl ack
  cases (TcpEffect.plan_effect iR iM eR eM c _).mp h with
  | ack _ ack seg =>
    have := son _ seg; subst this
    exact plan_ack_text iR iM eR eM c pl ack
  | syn _ planned seg =>
    have := son _ seg; subst this
    exact syn _ planned
  | synReceived _ run => exact syn_rcvd run
  | opened _ run => exact opn run



end plan

/-- The offset of octet `b + i` from `a` in 32-bit sequence space. -/
theorem off_eq (a b i : Nat) (hab : a ≤ b) :
    ((UInt32.ofNat b + UInt32.ofNat i) - UInt32.ofNat a).toNat = (b + i - a) % 4294967296 := by
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  omega

end TcpLayerTopEmitPlanWindow
