import FictionetLayerUdpCounted.Udp_sender_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.sender_loop`

One row a round: the row, `bound_to` and `matches_remote`: at most `5` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.sender_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (port :
    Std.U16) (source : fictionet_core.addresses.Address) (destination :
    fictionet_core.addresses.Address) (dst_port : Std.U16) (count : Std.Usize) («at» : Std.Usize) :
    Bounded (Udp.sender_loop memoryMemoryInst t port source destination dst_port count «at»)
        (((count).val - «at».val) * 5 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t port source destination dst_port «at»
      with
  | _ k ih =>
  subst hk
  rw [Udp.sender_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t port source destination dst_port, Bounded (Udp.sender_loop memoryMemoryInst t
        port source destination dst_port count nxt) (((count).val - nxt.val) * 5 + 0) :=
      fun t port source destination dst_port => ih _ (by scalar_tac) t port source destination
          dst_port nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
