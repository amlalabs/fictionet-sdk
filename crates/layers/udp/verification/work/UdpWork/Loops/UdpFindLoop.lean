import FictionetLayerUdpCounted.Udp_find_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.find_loop`

One row a round: the row, `takes` and `from_remote`: at most `6` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.find_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (port :
    Std.U16) (specific1 : Option fictionet_core.addresses.Address) (source :
    fictionet_core.addresses.Address) (source_port : Std.U16) (count : Std.Usize) («at» :
    Std.Usize) :
    Bounded (Udp.find_loop memoryMemoryInst t port specific1 source source_port count «at»)
        (((count).val - «at».val) * 6 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t port specific1 source source_port «at»
      with
  | _ k ih =>
  subst hk
  rw [Udp.find_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t port specific1 source source_port, Bounded (Udp.find_loop memoryMemoryInst t port
        specific1 source source_port count nxt) (((count).val - nxt.val) * 6 + 0) :=
      fun t port specific1 source source_port => ih _ (by scalar_tac) t port specific1 source
          source_port nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
