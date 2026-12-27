import FictionetLayerLinkCounted.Link_place_of_loop0
import CoreProofs.Lemmas.Loop.For

/-! # Read-only table scans

A lookup with a counted predicate takes two steps per round. The other
scans have one step per round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.place_of_loop0_rounds_le (limit : Usize) (address : U32)
    (neighbours : Slice Neighbour) («at» : Usize) :
    Bounded (Link.place_of_loop0 limit address neighbours «at») ((limit.val - «at».val) * 2) := by
  generalize hk : limit.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [Link.place_of_loop0]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» limit (by scalar_tac)
      have IH : Bounded (Link.place_of_loop0 limit address neighbours next)
          ((limit.val - next.val) * 2) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

theorem Link.place_of_loop1_rounds_le (limit : Usize) (address : U32)
    (neighbours : Slice Neighbour) («at» : Usize) :
    Bounded (Link.place_of_loop1 limit address neighbours «at») ((limit.val - «at».val) * 2) := by
  generalize hk : limit.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [Link.place_of_loop1]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» limit (by scalar_tac)
      have IH : Bounded (Link.place_of_loop1 limit address neighbours next)
          ((limit.val - next.val) * 2) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done


end fictionet_layer_link.Counted
