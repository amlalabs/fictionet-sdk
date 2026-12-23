import FictionetStackCounted.contains_addr4_loop
import FictionetStackCounted.contains_addr6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of the stack's address scan -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_stack.Counted

theorem contains_addr4_loop_rounds_le
    (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (address : U32)
    (limit : Usize) (found : Bool) (at_ : Usize) :
    Bounded (contains_addr4_loop addrs4 address limit found at_) (limit.val - at_.val) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing found at_ with
  | _ k ih =>
    subst hk
    rw [contains_addr4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ found, Bounded (contains_addr4_loop addrs4 address limit found nxt)
          (limit.val - nxt.val) :=
        fun found => ih _ (by scalar_tac) found nxt rfl
      clear ih
      bound_done
    · bound_done

theorem contains_addr4_work (addrs : Array fictionet_layer_ip.Cidr4 8#usize)
    (limit : Usize) (address : U32) :
    Bounded (contains_addr4 addrs limit address) (2 + limit.val) := by
  unfold contains_addr4
  have scan := contains_addr4_loop_rounds_le
  bound_done_split

theorem contains_addr6_loop_rounds_le
    (addrs6 : Array fictionet_layer_ip.Cidr6 8#usize) (address : U128)
    (limit : Usize) (found : Bool) (at_ : Usize) :
    Bounded (contains_addr6_loop addrs6 address limit found at_) (limit.val - at_.val) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing found at_ with
  | _ k ih =>
    subst hk
    rw [contains_addr6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ found, Bounded (contains_addr6_loop addrs6 address limit found nxt)
          (limit.val - nxt.val) :=
        fun found => ih _ (by scalar_tac) found nxt rfl
      clear ih
      bound_done
    · bound_done

theorem contains_addr6_work (addrs : Array fictionet_layer_ip.Cidr6 8#usize)
    (limit : Usize) (address : U128) :
    Bounded (contains_addr6 addrs limit address) (2 + limit.val) := by
  unfold contains_addr6
  have scan := contains_addr6_loop_rounds_le
  bound_done_split

end fictionet_stack.Counted
