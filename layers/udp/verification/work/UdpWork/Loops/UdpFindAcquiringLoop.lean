import FictionetLayerUdpCounted.Udp_find_acquiring_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.find_acquiring_loop`

One row a round: the row and its bootstrap mark: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.find_acquiring_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (port :
    Std.U16) (count : Std.Usize) («at» : Std.Usize) :
    Bounded (Udp.find_acquiring_loop memoryMemoryInst t port count «at») (((count).val - «at».val)
        * 2 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t port «at» with
  | _ k ih =>
  subst hk
  rw [Udp.find_acquiring_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t port, Bounded (Udp.find_acquiring_loop memoryMemoryInst t port count nxt)
        (((count).val - nxt.val) * 2 + 0) :=
      fun t port => ih _ (by scalar_tac) t port nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
