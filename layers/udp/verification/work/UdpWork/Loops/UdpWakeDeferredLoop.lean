import FictionetLayerUdpCounted.Udp_wake_deferred_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.wake_deferred_loop`

One row a round: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.wake_deferred_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (count :
    Std.Usize) (any_deferred : Bool) («at» : Std.Usize) :
    Bounded (Udp.wake_deferred_loop memoryMemoryInst t count any_deferred «at») (((count).val -
        «at».val) * 2 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t any_deferred «at» with
  | _ k ih =>
  subst hk
  rw [Udp.wake_deferred_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t any_deferred, Bounded (Udp.wake_deferred_loop memoryMemoryInst t count
        any_deferred nxt) (((count).val - nxt.val) * 2 + 0) :=
      fun t any_deferred => ih _ (by scalar_tac) t any_deferred nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
