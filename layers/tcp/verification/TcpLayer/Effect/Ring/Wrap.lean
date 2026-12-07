import FictionetLayerTcp
import Library

/-! # `ring::wrap`, the one place proofs read it

`wrap` brings a position back into a ring of `capacity` bytes: a position
below `capacity` is kept, any other has `capacity` taken off (and fails
below zero, which no caller reaches).

`wrap_effect` states a run as `WrapRun`. It is the only proof that unfolds
`ring.wrap`. `wrap_mod` gives the run for a position less than two laps
round: the position modulo the capacity. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What `wrap` answers for position `at_` in a ring of `cap` bytes. -/
inductive WrapRun (at_ cap : Usize) : Usize → Prop
  /-- Inside the ring: kept. -/
  | inside (below : at_ < cap) : WrapRun at_ cap at_
  /-- Past the end: `cap` taken off. -/
  | past {w : Usize} (atLeast : ¬ at_ < cap) (sub : at_ - cap = ok w) : WrapRun at_ cap w

/-- The effect lemma of `ring::wrap`. -/
theorem wrap_effect (at_ cap w : Usize) : ring.wrap at_ cap = ok w ↔ WrapRun at_ cap w := by
  unfold ring.wrap
  constructor
  · intro h
    by_cases below : at_ < cap
    · rw [ite_eq_left below] at h
      rw [← Library.ok_inj h]
      exact .inside below
    · rw [ite_eq_right below] at h
      exact .past below h
  · intro run
    cases run with
    | inside below => rw [ite_eq_left below]
    | past atLeast sub => rw [ite_eq_right atLeast, sub]

/-- A position less than two laps round wraps to itself modulo the capacity. -/
theorem wrap_mod (at_ cap : Usize) (_hpos : 0 < cap.val) (hlt : at_.val < 2 * cap.val) :
    ∃ w : Usize, ring.wrap at_ cap = ok w ∧ w.val = at_.val % cap.val ∧ w.val < cap.val := by
  by_cases h : at_ < cap
  · have hv : at_.val < cap.val := h
    exact ⟨at_, (wrap_effect _ _ _).mpr (.inside h), (Nat.mod_eq_of_lt hv).symm, hv⟩
  · have hv : cap.val ≤ at_.val := by have : ¬ at_.val < cap.val := h; omega
    obtain ⟨w, hw, hwv, -⟩ := Library.ok_of_spec (UScalar.sub_spec (x := at_) (y := cap) hv)
    refine ⟨w, (wrap_effect _ _ _).mpr (.past h hw), ?_, by omega⟩
    have hmod : at_.val % cap.val = at_.val - cap.val := by
      rw [Nat.mod_eq_sub_mod hv, Nat.mod_eq_of_lt (by omega)]
    omega

end TcpEffect
