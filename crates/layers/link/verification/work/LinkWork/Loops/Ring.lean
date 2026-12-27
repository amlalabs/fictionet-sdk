import FictionetLayerLinkCounted.ring_at
import CoreProofs.Lemmas.Loop.For
import FictionetLayerLinkCounted.shift_owed_loop

/-! # Rounds of the finite ring shift -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem shift_owed_loop_rounds_le (places : Slice Owed) (start len size k : Usize) :
    Bounded (shift_owed_loop places start len size k)
      ((len.val - k.val) * (1 + ring_at.cost + ring_at.cost)) := by
  generalize hk : len.val - k.val = n
  induction n using Nat.strong_induction_on generalizing places k with
  | _ n ih =>
    subst hk
    rw [shift_owed_loop]
    apply Bounded.bind_lift
    intro next hn
    have hv := Counted.uscalar_add_ok hn
    bound_ite
    · have IH : ∀ places, Bounded (shift_owed_loop places start len size next)
          ((len.val - next.val) * (1 + ring_at.cost + ring_at.cost)) :=
        fun places => ih _ (by scalar_tac) places next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
