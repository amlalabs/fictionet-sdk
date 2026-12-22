import FictionetLayerUdpCounted.port_family
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerUdpCounted.Udp_port_overlaps_loop
import FictionetLayerUdpCounted.overlaps

/-! # Rounds of `Udp.port_overlaps_loop`

One row a round: the row, its receive port and `overlaps`: at most `8` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.port_overlaps_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload :
    Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory
    M Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (t : Clause0_Rows) (req :
    fictionet_interface_datagrams_with_ports.BindRequest) (count : Std.Usize) («at» : Std.Usize) :
    Bounded (Udp.port_overlaps_loop memoryMemoryInst t req count «at») (((count).val - «at».val) *
        8 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t req «at» with
  | _ k ih =>
  subst hk
  rw [Udp.port_overlaps_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t req, Bounded (Udp.port_overlaps_loop memoryMemoryInst t req count nxt)
        (((count).val - nxt.val) * 8 + 0) :=
      fun t req => ih _ (by scalar_tac) t req nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
