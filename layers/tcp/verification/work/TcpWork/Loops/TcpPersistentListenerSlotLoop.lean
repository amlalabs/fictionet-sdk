import FictionetLayerTcpCounted.bound_to_peer
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.Tcp_persistent_listener_slot_loop

/-! # Rounds of `Tcp.persistent_listener_slot_loop`

The loop reads the row count from storage each round. The table does not
change while it walks (`self` is the same each round), so each read answers
the same `count`: one row a round below it, at most `3 + bound_to_peer.cost`
steps a round, and one read to end. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.persistent_listener_slot_loop_rounds_le
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (network : fictionet_proto_tcp.segment.Network) (destination_port : Std.U16)
    («at» count : Std.Usize)
    (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      self.rows = ok count) :
    Bounded (Tcp.persistent_listener_slot_loop memoryMemoryInst self network destination_port
      «at») ((count.val - «at».val) * (3 + bound_to_peer.cost) + 1) := by
  generalize hk : count.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.persistent_listener_slot_loop]
  bound_bind
  · bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» count (by scalar_tac)
      have IH : Bounded (Tcp.persistent_listener_slot_loop memoryMemoryInst self network
          destination_port nxt) ((count.val - nxt.val) * (3 + bound_to_peer.cost) + 1) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done
  all_goals omega

end fictionet_layer_tcp.Counted
