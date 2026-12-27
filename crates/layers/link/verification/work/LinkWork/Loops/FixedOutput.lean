import FictionetLayerLinkCounted.Link_wrapping6_loop
import CoreProofs.Lemmas.Loop.For

/-! # Work of the fixed-width destination fold -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.wrapping6_loop_rounds_le (out : Slice U8) (destination : U128)
    (i : Usize) : Bounded (Link.wrapping6_loop out destination i) (16 - i.val) := by
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing destination i with
  | _ k ih =>
    subst hk
    rw [Link.wrapping6_loop]
    bound_ite
    · obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next i 16#usize (by scalar_tac)
      have IH : ∀ destination, Bounded (Link.wrapping6_loop out destination next) (16 - next.val) :=
        fun destination => ih _ (by scalar_tac) destination next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
