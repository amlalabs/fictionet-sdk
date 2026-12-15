import FictionetLayerUdpCounted.Udp_port_shared_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.port_shared_loop`

One row a round: at most `2` steps a round, and `1` when it ends. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.port_shared_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) («at» :
    Std.Usize) (port : Std.U16) (count : Std.Usize) (other : Std.Usize) :
    Bounded (Udp.port_shared_loop memoryMemoryInst t «at» port count other) (((count).val -
        other.val) * 2 + 1) := by
  generalize hk : (count).val - other.val = k
  induction k using Nat.strong_induction_on generalizing t «at» port other with
  | _ k ih =>
  subst hk
  rw [Udp.port_shared_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next other (count) (by scalar_tac)
    have IH : ∀ t «at» port, Bounded (Udp.port_shared_loop memoryMemoryInst t «at» port count
        nxt) (((count).val - nxt.val) * 2 + 1) :=
      fun t «at» port => ih _ (by scalar_tac) t «at» port nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
