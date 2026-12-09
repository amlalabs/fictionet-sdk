import FictionetLayerLink
import Library

/-! # `Link::deferred_before`, the one place proofs read it

Whether the layer below last answered "later" at the time before `now`: the
last "later", or the one before it, at `now - 1`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Whether a "later" time is `t`. -/
def whenAt (w : When) (t : Nat) : Bool :=
  match w with
  | .Never => false
  | .At u => decide (u.val = t)

/-- Whether the layer below last answered "later" at `now - 1`. -/
def deferredBefore {M A N O N6 R6 D6 Ow OU : Type _} (s : Link M A N O N6 R6 D6 Ow OU)
    (now : U64) : Bool :=
  decide (now.val ≠ 0) && (whenAt s.last_deferral (now.val - 1) || whenAt s.prior_deferral (now.val - 1))

/-- Pure effect equation of `Link::deferred_before`. -/
theorem deferred_before_eq
    {M A N O N6 R6 D6 Ow OU : Type _}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    Link.deferred_before mem s now = ok (deferredBefore s now) := by
  unfold Link.deferred_before deferredBefore
  by_cases h0 : now = 0#u64
  · subst h0; simp
  · have hv : now.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec
      (UScalar.sub_spec (x := now) (y := 1#u64) (by simp; omega))
    have hbv' : b.val = now.val - 1 := by rw [hbv.1]; simp
    have key : ∀ u : U64, decide (u = b) = decide (u.val = now.val - 1) := by
      intro u
      by_cases h : u.val = now.val - 1
      · have : u = b := UScalar.eq_of_val_eq (by rw [h, hbv'])
        simp [this, hbv']
      · have : u ≠ b := fun e => h (by rw [e, hbv'])
        simp [this, h]
    simp only [h0, ↓reduceIte, hb, Std.bind_ok, hv, decide_false, Bool.not_false,
      decide_true, Bool.true_and, ne_eq, not_false_eq_true]
    cases s.last_deferral <;> cases s.prior_deferral <;> simp [whenAt, key]

end LinkEffect
