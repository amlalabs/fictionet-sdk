import FictionetStackCounted.Stack_deliver_short_eth_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of copying a short frame into its padded storage -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

theorem Stack.deliver_short_eth_loop_rounds_le (frame : Slice U8)
    (padded : Array U8 60#usize) (at_ : Usize) :
    Bounded (Stack.deliver_short_eth_loop frame padded at_)
      ((Slice.len frame).val - at_.val) := by
  generalize hk : (Slice.len frame).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing padded at_ with
  | _ k ih =>
    subst hk
    rw [Stack.deliver_short_eth_loop]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len frame) (by scalar_tac)
      have IH : ∀ padded, Bounded (Stack.deliver_short_eth_loop frame padded nxt)
          ((Slice.len frame).val - nxt.val) := fun padded => ih _ (by scalar_tac) padded nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_stack.Counted
