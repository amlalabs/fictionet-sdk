import FictionetLayerLinkCounted.Link_set_ipv4_broadcasts_loop0
import CoreProofs.Lemmas.Loop.For

/-! # Bounds of copying a configured table -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.set_ipv4_broadcasts_loop0_input_rounds_le (limit : Usize)
    (broadcasts places : Slice U32) («at» : Usize) :
    Bounded (Link.set_ipv4_broadcasts_loop0 limit broadcasts places «at»)
      ((Slice.len broadcasts).val - «at».val) := by
  generalize hk : (Slice.len broadcasts).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing places «at» with
  | _ k ih =>
    subst hk
    rw [Link.set_ipv4_broadcasts_loop0]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» (Slice.len broadcasts) (by scalar_tac)
      have IH : ∀ places, Bounded (Link.set_ipv4_broadcasts_loop0 limit broadcasts places next)
          ((Slice.len broadcasts).val - next.val) := fun places => ih _ (by scalar_tac) places next rfl
      clear ih
      bound_done
    · bound_done

theorem Link.set_ipv4_broadcasts_loop0_rounds_le (limit : Usize)
    (broadcasts places : Slice U32) («at» : Usize) :
    Bounded (Link.set_ipv4_broadcasts_loop0 limit broadcasts places «at»)
      (limit.val - «at».val) := by
  generalize hk : limit.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing places «at» with
  | _ k ih =>
    subst hk
    rw [Link.set_ipv4_broadcasts_loop0]
    bound_ite
    · rename_i h
      obtain ⟨next, hn, hv⟩ := Loop.loopIndex_next «at» limit (by scalar_tac)
      have IH : ∀ places, Bounded (Link.set_ipv4_broadcasts_loop0 limit broadcasts places next)
          (limit.val - next.val) := fun places => ih _ (by scalar_tac) places next rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_link.Counted
