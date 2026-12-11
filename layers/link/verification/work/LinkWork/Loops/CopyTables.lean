import FictionetLayerLinkCounted.Link_set_addresses_loop
import CoreProofs.Lemmas.Loop.For

/-! # Table copying rounds

The source table fixes the upper bound even when the destination is shorter. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.set_addresses_loop_rounds_le (addresses places : Slice U32) («at» : Usize) :
    Bounded (Link.set_addresses_loop addresses places «at»)
        ((Slice.len addresses).val - «at».val) := by
  generalize hk : (Slice.len addresses).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing places «at» with
  | _ k ih =>
    subst hk
    rw [Link.set_addresses_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len addresses) (by scalar_tac)
      have IH : ∀ places, Bounded (Link.set_addresses_loop addresses places next)
          ((Slice.len addresses).val - next.val) :=
        fun places => ih _ (by scalar_tac) places next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
