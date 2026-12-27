import FictionetLayerTcp.Groups.output_Conn_plan_limited_transmit
import Library
import FictionetLayerTcp.Groups.output_Conn_plan_new_cold

/-! # `Conn::plan_new_cold`, the one place proofs read it

`plan_new_cold` is the cold-path planner for new segments: it tries
`plan_limited_transmit` first and emits any segment it returns; otherwise, if
`COLD_IW` is set in `cold_mask`, it delegates to `plan_new_initial`; otherwise
it delegates to `plan_new_tx` with `counted = false`.

`plan_new_cold_effect` states all three outcomes as `PlanNewColdRun`. This is
the only file that unfolds `output.Conn.plan_new_cold`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `plan_new_cold` answers. -/
inductive PlanNewColdRun (self : conn.Conn B E) (unsent : U64) : output.Planned → Prop
  /-- `plan_limited_transmit` produced a segment: emit it directly. -/
  | limited_transmit {plan : output.Plan}
      (lt_ok : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok (some plan)) :
      PlanNewColdRun self unsent (.Segment plan)
  /-- `plan_limited_transmit` planned nothing and `COLD_IW` is set: delegate to `plan_new_initial`. -/
  | initial {out : output.Planned}
      (lt_none : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok none)
      (iw_set : (self.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8)
      (initial_ok : output.Conn.plan_new_initial iR iM eR eM self unsent = ok out) :
      PlanNewColdRun self unsent out
  /-- `plan_limited_transmit` planned nothing and `COLD_IW` is clear: delegate to `plan_new_tx` with `counted = false`. -/
  | tx {out : output.Planned}
      (lt_none : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok none)
      (iw_clear : (self.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8)
      (tx_ok : output.Conn.plan_new_tx iR iM eR eM self unsent false = ok out) :
      PlanNewColdRun self unsent out

/-- `PlanNewColdRun` is deterministic. -/
theorem PlanNewColdRun.det {self : conn.Conn B E} {unsent : U64} {r1 r2 : output.Planned}
    (h1 : PlanNewColdRun iR iM eR eM self unsent r1)
    (h2 : PlanNewColdRun iR iM eR eM self unsent r2) : r1 = r2 := by
  match h1, h2 with
  | .limited_transmit (lt_ok := hl1), .limited_transmit (lt_ok := hl2) =>
    rw [hl1, Result.ok.injEq, Option.some.injEq] at hl2
    subst hl2
    rfl
  | .limited_transmit (lt_ok := hl1), .initial (lt_none := hl2) ..
  | .limited_transmit (lt_ok := hl1), .tx (lt_none := hl2) ..
  | .initial (lt_none := hl2) .., .limited_transmit (lt_ok := hl1)
  | .tx (lt_none := hl2) .., .limited_transmit (lt_ok := hl1) =>
    rw [hl1, Result.ok.injEq] at hl2
    cases hl2
  | .initial (initial_ok := hi1) .., .initial (initial_ok := hi2) .. =>
    rw [hi1, Result.ok.injEq] at hi2
    exact hi2
  | .initial (iw_set := hs) .., .tx (iw_clear := hc) ..
  | .tx (iw_clear := hc) .., .initial (iw_set := hs) .. =>
    exact absurd hc hs
  | .tx (tx_ok := ht1) .., .tx (tx_ok := ht2) .. =>
    rw [ht1, Result.ok.injEq] at ht2
    exact ht2

theorem plan_new_cold_to_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (h : output.Conn.plan_new_cold iR iM eR eM self unsent = ok out) :
    PlanNewColdRun iR iM eR eM self unsent out := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨o, ho, h1⟩ := Library.bind_ok_inv h
  cases o with
  | some plan =>
    have hout := Library.ok_inj h1
    subst hout
    exact .limited_transmit ho
  | none =>
    simp only [lift, bind_ok] at h1
    by_cases hc : (self.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8
    · have hne : ((self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = false :=
        bne_eq_false_iff_eq.mpr hc
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1
      exact .tx ho hc h1
    · have hne : ((self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = true :=
        bne_iff_ne.mpr hc
      simp only [hne, ↓reduceIte] at h1
      exact .initial ho hc h1

theorem plan_new_cold_of_run {self : conn.Conn B E} {unsent : U64} {out : output.Planned}
    (run : PlanNewColdRun iR iM eR eM self unsent out) :
    output.Conn.plan_new_cold iR iM eR eM self unsent = ok out := by
  unfold output.Conn.plan_new_cold
  match run with
  | .limited_transmit (lt_ok := ho) =>
    rw [ho, bind_ok]
  | .initial (lt_none := ho) (iw_set := hs) (initial_ok := hi) =>
    rw [ho, bind_ok]
    have hne : ((self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = true :=
      bne_iff_ne.mpr hs
    simp only [lift, bind_ok, hne, ↓reduceIte]
    exact hi
  | .tx (lt_none := ho) (iw_clear := hc) (tx_ok := ht) =>
    rw [ho, bind_ok]
    have hne : ((self.incarnation.cold_mask &&& conn.COLD_IW) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hc
    simp only [lift, bind_ok, hne, Bool.false_eq_true, ↓reduceIte]
    exact ht

/-- The effect lemma of `plan_new_cold`. -/
theorem plan_new_cold_effect (self : conn.Conn B E) (unsent : U64) (out : output.Planned) :
    output.Conn.plan_new_cold iR iM eR eM self unsent = ok out ↔
      PlanNewColdRun iR iM eR eM self unsent out :=
  ⟨plan_new_cold_to_run iR iM eR eM, plan_new_cold_of_run iR iM eR eM⟩

/-- When `plan_limited_transmit` plans a segment, `plan_new_cold` emits it. -/
theorem plan_new_cold_limited_transmit (self : conn.Conn B E) (unsent : U64)
    {plan : output.Plan}
    (hlt : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok (some plan)) :
    output.Conn.plan_new_cold iR iM eR eM self unsent = ok (.Segment plan) :=
  plan_new_cold_of_run iR iM eR eM (.limited_transmit hlt)

/-- When `plan_limited_transmit` plans nothing and `COLD_IW` is set, `plan_new_cold`
delegates to `plan_new_initial`. -/
theorem plan_new_cold_initial (self : conn.Conn B E) (unsent : U64)
    (hlt : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok none)
    (hiw : (self.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8) :
    output.Conn.plan_new_cold iR iM eR eM self unsent =
      output.Conn.plan_new_initial iR iM eR eM self unsent := by
  unfold output.Conn.plan_new_cold
  rw [hlt, bind_ok]
  simp only [lift, bind_ok, bne_iff_ne.mpr hiw, ↓reduceIte]

/-- When `plan_limited_transmit` plans nothing and `COLD_IW` is clear, `plan_new_cold`
delegates to `plan_new_tx` with `counted = false`. -/
theorem plan_new_cold_tx (self : conn.Conn B E) (unsent : U64)
    (hlt : output.Conn.plan_limited_transmit iR iM eR eM self unsent = ok none)
    (hiw : (self.incarnation.cold_mask &&& conn.COLD_IW) = 0#u8) :
    output.Conn.plan_new_cold iR iM eR eM self unsent =
      output.Conn.plan_new_tx iR iM eR eM self unsent false := by
  unfold output.Conn.plan_new_cold
  rw [hlt, bind_ok]
  simp only [lift, bind_ok, bne_eq_false_iff_eq.mpr hiw, Bool.false_eq_true, ↓reduceIte]

end TcpEffect
