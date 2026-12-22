import FictionetEngineDhcp.Groups.fallback_row_loop
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.FallbackRow
import FictionetEngineDhcp.Groups.first_mask

/-! # `first_mask`, the one place proofs read it

Form: Run + iff (`FirstMaskRun`, `first_mask_effect`), two outcomes.

The subnet mask among the configured defaults, if one is there: the row
`fallback_row` finds for code 1, and its value when that is an address.
`first_mask_effect` is the only proof that unfolds `first_mask`;
`first_mask_of_empty` (no rows, no mask) is read from it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The mask a default row's value gives: its address, when it is one. -/
def maskOf : Value → Option U32
  | .Addr mask => some mask
  | _ => none

/-- A run of `first_mask`. -/
inductive FirstMaskRun (fb : Slice Parameter) : Option U32 → Prop
  /-- No row holds code 1. -/
  | absent {row : Usize} (find : fallback_row fb 1#u8 = ok row) (past : row ≥ Slice.len fb) :
      FirstMaskRun fb none
  /-- Row `row` holds code 1: its value's mask. -/
  | present {row : Usize} {p : Parameter} (find : fallback_row fb 1#u8 = ok row)
      (within : ¬ row ≥ Slice.len fb) (entry : Slice.index_usize fb row = ok p) :
      FirstMaskRun fb (maskOf p.value)

/-- The effect lemma of `first_mask`. -/
theorem first_mask_effect (fb : Slice Parameter) (r : Option U32) :
    first_mask fb = ok r ↔ FirstMaskRun fb r := by
  unfold first_mask
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_eq_ok.mp h
    by_cases hge : row ≥ Slice.len fb
    · rw [ite_eq_left hge] at h
      rw [← ok_inj h]
      exact .absent hrow hge
    · rw [ite_eq_right hge] at h
      obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
      have hr : r = maskOf p.value := by
        rcases p with ⟨code, value⟩
        cases value <;> exact (ok_inj h).symm
      rw [hr]
      exact .present hrow hge hp
  · intro run
    cases run with
    | absent hrow hge => rw [hrow, bind_ok, ite_eq_left hge]
    | @present row p hrow hge hp =>
      rw [hrow, bind_ok, ite_eq_right hge, hp, bind_ok]
      rcases p with ⟨code, value⟩
      cases value <;> rfl

/-- With no default rows there is no default mask. -/
theorem first_mask_of_empty (fb : Slice Parameter) (hlen : Slice.len fb = 0#usize) :
    first_mask fb = ok none :=
  (first_mask_effect fb none).mpr
    (.absent (fallback_row_of_empty fb hlen 1#u8) (by rw [hlen]))

end DhcpEffect
