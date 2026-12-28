import FictionetLayerTcp.Groups.place_after
import Library

/-! # `place_after`, the one place proofs read it

The place `nth` after `start` in a ring of `size` places.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- Inside the ring the place is the sum, taken round. -/
theorem place_after_spec {start nth size : Usize} (inside : start.val < size.val)
    (within : nth.val ≤ size.val) :
    ∃ place, place_after start nth size = ok place ∧
      place.val = (start.val + nth.val) % size.val := by
  obtain ⟨left, less, leftVal, -⟩ :=
    Library.ok_of_spec (UScalar.sub_spec (x := size) (y := start) (by scalar_tac))
  unfold place_after
  rw [less, bind_ok]
  split
  · obtain ⟨place, added, placeVal⟩ :=
      Library.ok_of_spec (UScalar.add_spec (x := start) (y := nth) (by scalar_tac))
    exact ⟨place, added, by rw [Nat.mod_eq_of_lt (by scalar_tac)]; exact placeVal⟩
  · obtain ⟨place, taken, placeVal, -⟩ :=
      Library.ok_of_spec (UScalar.sub_spec (x := nth) (y := left) (by scalar_tac))
    refine ⟨place, taken, ?_⟩
    rw [Nat.mod_eq_sub_mod (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)]
    scalar_tac

end TcpEffect
