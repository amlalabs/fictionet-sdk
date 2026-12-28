import FictionetLayerTcpCounted.bring_to_front_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `bring_to_front_loop`

One place a round, from the chosen reply down to the first: two places found and one swap. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem bring_to_front_loop_rounds_le (places : Slice Owed) (start size left : Std.Usize) :
    Bounded (bring_to_front_loop places start size left) (3 * left.val) := by
  generalize hk : left.val = k
  induction k using Nat.strong_induction_on generalizing places left with
  | _ k ih =>
  subst hk
  rw [bring_to_front_loop]
  bound_ite
  · obtain ⟨next, less, -⟩ :=
      Library.ok_of_spec (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have nextVal := Counted.uscalar_sub_ok less
    have IH : ∀ places, Bounded (bring_to_front_loop places start size next) (3 * next.val) :=
      fun places => ih _ (by scalar_tac) places next rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
