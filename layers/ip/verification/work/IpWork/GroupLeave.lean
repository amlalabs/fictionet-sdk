import FictionetLayerIpCounted.multicast_leave_group4_loop
import FictionetLayerIpCounted.multicast_leave_group6_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of leaving a configured multicast group -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem multicast.leave_group4_loop_rounds_le (groups : Slice U32) (n : Usize)
    (group : U32) (j : Usize) (removed : Bool) :
    Bounded (multicast.leave_group4_loop groups n group j removed) (n.val - j.val) := by
  have stopped : ∀ rows len at_, Bounded (multicast.leave_group4_loop rows len group at_ true) 0 := by
    intro rows len at_
    rw [multicast.leave_group4_loop]
    split
    · rename_i active; simp at active
    · exact Bounded.pure _
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing removed j with
  | _ k ih =>
    subst hk
    rw [multicast.leave_group4_loop]
    bound_ite
    · rename_i active
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ r, Bounded (multicast.leave_group4_loop groups n group nxt r)
          (n.val - nxt.val) := fun r => ih _ (by scalar_tac) nxt r rfl
      clear ih
      bound_done
    · bound_done

theorem multicast.leave_group6_loop_rounds_le (groups : Slice U128) (n : Usize)
    (group : U128) (j : Usize) (removed : Bool) :
    Bounded (multicast.leave_group6_loop groups n group j removed) (n.val - j.val) := by
  have stopped : ∀ rows len at_, Bounded (multicast.leave_group6_loop rows len group at_ true) 0 := by
    intro rows len at_
    rw [multicast.leave_group6_loop]
    split
    · rename_i active; simp at active
    · exact Bounded.pure _
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing removed j with
  | _ k ih =>
    subst hk
    rw [multicast.leave_group6_loop]
    bound_ite
    · rename_i active
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ r, Bounded (multicast.leave_group6_loop groups n group nxt r)
          (n.val - nxt.val) := fun r => ih _ (by scalar_tac) nxt r rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted

counted_work fictionet_layer_ip.Counted.multicast.leave_group4
counted_work fictionet_layer_ip.Counted.multicast.leave_group6
counted_work fictionet_layer_ip.Counted.Host.leave_group4
counted_work fictionet_layer_ip.Counted.Host.leave_group6
