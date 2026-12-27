import FictionetLayerLinkCounted.Link_first_wanted_loop
import FictionetLayerLinkCounted.Link_oldest_of_loop
import FictionetLayerLinkCounted.Link_trim_neighbours_loop
import FictionetLayerLinkCounted.ndwire_be128_loop
import CoreProofs.Lemmas.Loop.For

/-! # Finite folds and descending table scans -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.oldest_of_loop_rounds_le (now : U64) (origin : Origin)
    (neighbours : Slice Neighbour) (count best : Usize) (best_until : U64)
    («at» : Usize) :
    Bounded (Link.oldest_of_loop now origin neighbours count best best_until «at»)
      ((count.val - «at».val) * (1 + same_origin.cost + spaced.cost)) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing best best_until «at» with
  | _ k ih =>
    subst hk
    rw [Link.oldest_of_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
      have IH : ∀ best best_until, Bounded (Link.oldest_of_loop now origin neighbours count best
          best_until next) ((count.val - next.val) * (1 + same_origin.cost + spaced.cost)) :=
        fun best best_until => ih _ (by scalar_tac) best best_until next rfl
      clear ih
      bound_done
    · bound_done

theorem Link.first_wanted_loop_rounds_le (now : U64) (neighbours : Slice Neighbour) («at» : Usize) :
    Bounded (Link.first_wanted_loop now neighbours «at»)
      (((Slice.len neighbours).val - «at».val) * (1 + spaced.cost)) := by
  generalize hk : (Slice.len neighbours).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [Link.first_wanted_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len neighbours) (by scalar_tac)
      have IH : Bounded (Link.first_wanted_loop now neighbours next)
          (((Slice.len neighbours).val - next.val) * (1 + spaced.cost)) := ih _ (by scalar_tac) next rfl
      clear ih
      bound_done
    · bound_done

theorem Link.trim_neighbours_loop_rounds_le (i : Usize) (neighbours : Slice Neighbour) :
    Bounded (Link.trim_neighbours_loop i neighbours) i.val := by
  generalize hk : i.val = k
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    subst hk
    rw [Link.trim_neighbours_loop]
    bound_ite
    · apply Bounded.bind_tick_sub ?_ (by scalar_tac)
      apply Bounded.bind_lift
      intro prev hp
      have pv := Counted.uscalar_sub_ok hp
      have IH : Bounded (Link.trim_neighbours_loop prev neighbours) (i.val - 1) :=
        (ih _ (by scalar_tac) prev rfl).mono (by scalar_tac)
      clear ih
      bound_done
    · bound_done

theorem ndwire.be128_loop_rounds_le (b : Slice U8) («at» : Usize) (value : U128)
    (i : Usize) : Bounded (ndwire.be128_loop b «at» value i) (16 - i.val) := by
  generalize hk : 16 - i.val = k
  induction k using Nat.strong_induction_on generalizing value i with
  | _ k ih =>
    subst hk
    rw [ndwire.be128_loop]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next i 16#usize (by scalar_tac)
      have IH : ∀ value, Bounded (ndwire.be128_loop b «at» value next) (16 - next.val) :=
        fun value => ih _ (by scalar_tac) value next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
