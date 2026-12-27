import FictionetLayerTcpCounted.Match
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.Tcp_find_for_with_loop
import FictionetLayerTcpCounted.matches_peer

/-! # Rounds of `Tcp.find_for_with_loop`

One index a round below `count`: at most `(2 + matches_peer.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.find_for_with_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (LISTENER_ONLY : Bool)
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t :
    Clause0_Rows) (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16)
    (destination_port : Std.U16) (count : Std.Usize) (bound unbound : Std.Usize) («at» : Std.Usize) :
    Bounded (Tcp.find_for_with_loop LISTENER_ONLY memoryMemoryInst t network source_port
        destination_port count bound unbound «at») (((count).val - «at».val) * (2 +
        matches_peer.cost)) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing LISTENER_ONLY t network source_port
      destination_port bound unbound «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.find_for_with_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ LISTENER_ONLY t network source_port destination_port bound unbound, Bounded
        (Tcp.find_for_with_loop LISTENER_ONLY memoryMemoryInst t network source_port
        destination_port count bound unbound nxt) (((count).val - nxt.val) * (2 + matches_peer.cost)) :=
      fun LISTENER_ONLY t network source_port destination_port bound unbound => ih _ (by scalar_tac)
          LISTENER_ONLY t network source_port destination_port bound unbound nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
