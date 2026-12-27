import FictionetLayerTcpCounted.Match
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.Tcp_find_in_flows_loop
import FictionetLayerTcpCounted.matches_peer

/-! # Rounds of `Tcp.find_in_flows_loop`

One index a round below `FLOW_WAYS`: at most `(2 + matches_peer.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.find_in_flows_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer
    Clause0_Runs Clause0_Rows Clause0_Owed) (count : Std.Usize) (network :
    fictionet_proto_tcp.segment.Network) (source_port : Std.U16) (destination_port : Std.U16)
    (bucket : Std.Usize) (way : Std.Usize) :
    Bounded (Tcp.find_in_flows_loop memoryMemoryInst self count network source_port
        destination_port bucket way) (((FLOW_WAYS).val - way.val) * (2 + matches_peer.cost)) := by
  generalize hk : (FLOW_WAYS).val - way.val = k
  induction k using Nat.strong_induction_on generalizing self count network source_port
      destination_port bucket way with
  | _ k ih =>
  subst hk
  rw [Tcp.find_in_flows_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next way (FLOW_WAYS) (by scalar_tac)
    have IH : ∀ self count network source_port destination_port bucket, Bounded
        (Tcp.find_in_flows_loop memoryMemoryInst self count network source_port destination_port
        bucket nxt) (((FLOW_WAYS).val - nxt.val) * (2 + matches_peer.cost)) :=
      fun self count network source_port destination_port bucket => ih _ (by scalar_tac) self count
          network source_port destination_port bucket nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
