import FictionetLayerTcp.Groups.output_Conn_fits
import Library
import FictionetLayerTcp.Groups.output_Conn_plan_new_initial
import FictionetLayerTcp.Groups.output_Conn_plan_new_text
import FictionetLayerTcp.Groups.output_Conn_plan_new_tx

/-! # `Conn::plan_new_initial`, the one place proofs read it

`plan_new_initial` is the fresh-segment planner while `COLD_IW` is set: when
`COLD_TX` is also set it delegates to `plan_new_tx` with `counted = true`;
otherwise it computes `text` via `sendable_counted` when `unsent > 0` (or `0`
when `unsent = 0`) and delegates to `plan_new_text`.

`plan_new_initial_effect` states all three outcomes as `PlanNewInitialRun`.
This is the only file that unfolds `output.Conn.plan_new_initial`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_new_initial` answers. -/
inductive PlanNewInitialRun (self : conn.Conn B E) (unsent : U64) : output.Planned → Prop
  | cold_tx {out : output.Planned}
      (set : (self.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8)
      (tx_ok : output.Conn.plan_new_tx iR iM eR eM self unsent true = ok out) :
      PlanNewInitialRun self unsent out
  | hot_pos {text : U64} {out : output.Planned}
      (clear : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
      (pos : unsent > 0#u64)
      (counted_ok : output.Conn.sendable_counted iR iM eR eM self unsent
        self.incarnation.agreed.send_mss = ok text)
      (text_ok : output.Conn.plan_new_text iR iM eR eM self unsent text = ok out) :
      PlanNewInitialRun self unsent out
  | hot_zero {out : output.Planned}
      (clear : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8)
      (zero : unsent = 0#u64)
      (text_ok : output.Conn.plan_new_text iR iM eR eM self unsent 0#u64 = ok out) :
      PlanNewInitialRun self unsent out

/-- `PlanNewInitialRun` is deterministic. -/
theorem PlanNewInitialRun.det {self : conn.Conn B E} {unsent : U64} {r1 r2 : output.Planned}
    (h1 : PlanNewInitialRun iR iM eR eM self unsent r1)
    (h2 : PlanNewInitialRun iR iM eR eM self unsent r2) : r1 = r2 := by
  match h1, h2 with
  | .cold_tx (tx_ok := ht1) .., .cold_tx (tx_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2
    exact ht2
  | .cold_tx (set := hs) .., .hot_pos (clear := hc) ..
  | .cold_tx (set := hs) .., .hot_zero (clear := hc) ..
  | .hot_pos (clear := hc) .., .cold_tx (set := hs) ..
  | .hot_zero (clear := hc) .., .cold_tx (set := hs) .. =>
    exact absurd hc hs
  | .hot_pos (counted_ok := hc1) (text_ok := ht1) ..,
    .hot_pos (counted_ok := hc2) (text_ok := ht2) .. =>
    rw [hc1, Result.ok.injEq] at hc2
    subst hc2
    rw [ht1, Result.ok.injEq] at ht2
    exact ht2
  | .hot_pos (pos := hp) .., .hot_zero (zero := hz) ..
  | .hot_zero (zero := hz) .., .hot_pos (pos := hp) .. =>
    rw [hz, gt_iff_lt, UScalar.lt_equiv] at hp
    exact absurd hp (Nat.lt_irrefl _)
  | .hot_zero (text_ok := ht1) .., .hot_zero (text_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2
    exact ht2

private theorem with_agreed_eq (c : conn.Conn B E) (a : conn.Agreed)
    (ha : c.incarnation.agreed = a) :
    { c with incarnation := { c.incarnation with agreed := a } } = c := by
  rw [← ha]

theorem plan_new_initial_to_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (h : output.Conn.plan_new_initial iR iM eR eM self unsent = ok out) :
    PlanNewInitialRun iR iM eR eM self unsent out := by
  unfold output.Conn.plan_new_initial at h
  simp only [lift, bind_ok] at h
  by_cases hc : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · have hne : ((self.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hc
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hpos : unsent > 0#u64
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨⟨a, text⟩, hpair, htext⟩ := Library.bind_ok_inv h
      simp only [uncurry_apply_pair] at htext
      obtain ⟨text1, hcounted, hok⟩ := Library.bind_ok_inv hpair
      obtain ⟨ha, ht⟩ := Library.ok_pair_inj hok
      rw [with_agreed_eq self a ha, ← ht] at htext
      exact .hot_pos hc hpos hcounted htext
    · simp only [hpos, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
      rw [with_agreed_eq self self.incarnation.agreed rfl] at h
      rw [gt_iff_lt, UScalar.lt_equiv] at hpos
      have h0 : (0#u64).val = 0 := rfl
      rw [h0] at hpos
      have hzero : unsent = 0#u64 := UScalar.eq_of_val_eq (by rw [h0]; omega)
      exact .hot_zero hc hzero h
  · have hne : ((self.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true :=
      bne_iff_ne.mpr hc
    simp only [hne, ↓reduceIte] at h
    exact .cold_tx hc h

theorem plan_new_initial_of_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (run : PlanNewInitialRun iR iM eR eM self unsent out) :
    output.Conn.plan_new_initial iR iM eR eM self unsent = ok out := by
  unfold output.Conn.plan_new_initial
  simp only [lift, bind_ok]
  match run with
  | .cold_tx (set := hs) (tx_ok := htx) =>
    have hne : ((self.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true :=
      bne_iff_ne.mpr hs
    simp only [hne, ↓reduceIte]
    exact htx
  | .hot_pos (clear := hc) (pos := hp) (counted_ok := hcounted) (text_ok := htext) =>
    have hne : ((self.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hc
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hp]
    rw [hcounted, bind_ok]
    simp only [bind_ok, uncurry_apply_pair]
    rw [with_agreed_eq self self.incarnation.agreed rfl]
    exact htext
  | .hot_zero (clear := hc) (zero := hz) (text_ok := htext) =>
    have hne : ((self.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hc
    have hnpos : ¬ (unsent > 0#u64) := by
      rw [hz, gt_iff_lt, UScalar.lt_equiv]
      exact Nat.lt_irrefl _
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hnpos, bind_ok, uncurry_apply_pair]
    rw [with_agreed_eq self self.incarnation.agreed rfl]
    exact htext

/-- The effect lemma of `plan_new_initial`. -/
theorem plan_new_initial_effect (self : conn.Conn B E) (unsent : U64) (out : output.Planned) :
    output.Conn.plan_new_initial iR iM eR eM self unsent = ok out ↔
      PlanNewInitialRun iR iM eR eM self unsent out :=
  ⟨plan_new_initial_to_run iR iM eR eM, plan_new_initial_of_run iR iM eR eM⟩

/-- When `COLD_TX` is set, `plan_new_initial` delegates to `plan_new_tx` with `counted = true`. -/
theorem plan_new_initial_tx (self : conn.Conn B E) (unsent : U64)
    (hset : (self.incarnation.cold_mask &&& conn.COLD_TX) ≠ 0#u8) :
    output.Conn.plan_new_initial iR iM eR eM self unsent =
      output.Conn.plan_new_tx iR iM eR eM self unsent true := by
  unfold output.Conn.plan_new_initial
  simp only [lift, bind_ok, bne_iff_ne.mpr hset, ↓reduceIte]

/-- When `COLD_TX` is clear and `unsent = 0`, `plan_new_initial` delegates to
`plan_new_text` with zero text. -/
theorem plan_new_initial_hot_zero (self : conn.Conn B E)
    (hclear : (self.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) :
    output.Conn.plan_new_initial iR iM eR eM self 0#u64 =
      output.Conn.plan_new_text iR iM eR eM self 0#u64 0#u64 := by
  unfold output.Conn.plan_new_initial
  have hnpos : ¬ (0#u64 > 0#u64) := by
    rw [gt_iff_lt, UScalar.lt_equiv]
    exact Nat.lt_irrefl _
  simp only [lift, bind_ok, bne_eq_false_iff_eq.mpr hclear, Bool.false_eq_true, ↓reduceIte,
    hnpos, uncurry_apply_pair]

end TcpEffect
