module

public import FictionetLayerTcp.Groups.conn_Conn_set_congestion_control
import all FictionetLayerTcp.Groups.conn_Conn_set_congestion_control

/-! # `Conn::set_congestion_control`, the one place proofs read it

Selects the congestion control algorithm (RFC 5681 Reno or RFC 9438 CUBIC).
Changing algorithms clears the CUBIC history.

`set_congestion_control_eq` states what the translation computes, exactly.
It is the only proof that unfolds `conn.Conn.set_congestion_control`; every
other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_congestion_control`. -/
theorem conn.Conn.set_congestion_control_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (algorithm : congestion.Algorithm) :
  conn.Conn.set_congestion_control coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self algorithm = (do
  let b ←
    match self.settings.algorithm with
    | congestion.Algorithm.Reno =>
      match algorithm with
      | congestion.Algorithm.Reno => ok true
      | congestion.Algorithm.Cubic => ok false
    | congestion.Algorithm.Cubic =>
      match algorithm with
      | congestion.Algorithm.Reno => ok false
      | congestion.Algorithm.Cubic => ok true
  let i ←
    if b
    then ok self.incarnation
    else
      ok { self.incarnation with cc := { cubic := congestion.Cubic.INITIAL } }
  conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
    coreconvertAsMutESliceRunInst
    { self with incarnation := i, settings := { self.settings with algorithm }
    }) := by
  unfold conn.Conn.set_congestion_control; rfl

def sameAlgorithm (left right : congestion.Algorithm) : Bool :=
  match left, right with
  | .Reno, .Reno | .Cubic, .Cubic => true
  | _, _ => false

inductive SetCongestionControlRun {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (algorithm : congestion.Algorithm) : conn.Conn B E → Prop
  | kept {after : conn.Conn B E}
      (same : sameAlgorithm row.settings.algorithm algorithm = true)
      (refresh : conn.Conn.refresh_cold_mask bR bM eR eM
        { row with settings.algorithm := algorithm } = ok after) :
      SetCongestionControlRun bR bM eR eM row algorithm after
  | changed {after : conn.Conn B E}
      (different : sameAlgorithm row.settings.algorithm algorithm = false)
      (refresh : conn.Conn.refresh_cold_mask bR bM eR eM
        { row with
          incarnation.cc := { cubic := congestion.Cubic.INITIAL }
          settings.algorithm := algorithm } = ok after) :
      SetCongestionControlRun bR bM eR eM row algorithm after

private theorem set_congestion_control_plan_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (algorithm : congestion.Algorithm) :
    conn.Conn.set_congestion_control bR bM eR eM row algorithm =
      if sameAlgorithm row.settings.algorithm algorithm then
        conn.Conn.refresh_cold_mask bR bM eR eM { row with settings.algorithm := algorithm }
      else conn.Conn.refresh_cold_mask bR bM eR eM
        { row with
          incarnation.cc := { cubic := congestion.Cubic.INITIAL }
          settings.algorithm := algorithm } := by
  rw [conn.Conn.set_congestion_control_eq]
  cases row.settings.algorithm <;> cases algorithm <;>
    simp only [sameAlgorithm, Bool.false_eq_true, ↓reduceIte, bind_ok]

theorem conn.Conn.set_congestion_control_effect {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (algorithm : congestion.Algorithm) (after : conn.Conn B E) :
    conn.Conn.set_congestion_control bR bM eR eM row algorithm = ok after ↔
      SetCongestionControlRun bR bM eR eM row algorithm after := by
  rw [set_congestion_control_plan_eq]
  constructor
  · intro run
    cases same : sameAlgorithm row.settings.algorithm algorithm
    · simp only [same, Bool.false_eq_true, ↓reduceIte] at run
      exact .changed (different := same) (refresh := run)
    · simp only [same, ↓reduceIte] at run
      exact .kept (same := same) (refresh := run)
  · intro run
    match run with
    | .kept (same := same) (refresh := refresh) => simpa only [same, ↓reduceIte] using refresh
    | .changed (different := different) (refresh := refresh) =>
      simpa only [different, Bool.false_eq_true, ↓reduceIte] using refresh

end fictionet_layer_tcp

end
