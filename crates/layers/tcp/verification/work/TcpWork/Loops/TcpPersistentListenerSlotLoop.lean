import FictionetLayerTcpCounted.bound_to_peer
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.Tcp_persistent_listener_slot_loop

/-! # Rounds of `Tcp.persistent_listener_slot_loop`

One row a round below the row count, at most `2 + bound_to_peer.cost` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.persistent_listener_slot_loop_rounds_le
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (rows : Clause0_Rows)
    (network : fictionet_proto_tcp.segment.Network) (destination_port : Std.U16)
    (count unbound «at» : Std.Usize) :
    Bounded (Tcp.persistent_listener_slot_loop memoryMemoryInst rows network destination_port
      count unbound «at») ((count.val - «at».val) * (2 + bound_to_peer.cost)) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» unbound with
  | _ k ih =>
  subst hk
  rw [Tcp.persistent_listener_slot_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
    have IH : ∀ unbound, Bounded (Tcp.persistent_listener_slot_loop memoryMemoryInst rows network
        destination_port count unbound nxt) ((count.val - nxt.val) * (2 + bound_to_peer.cost)) :=
      fun unbound => ih _ (by scalar_tac) unbound nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
