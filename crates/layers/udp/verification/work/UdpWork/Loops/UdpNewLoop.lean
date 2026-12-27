import FictionetLayerUdpCounted.Udp_new_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.new_loop`

One row a round: the row closed and its send queue cleared: at most `5` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.new_loop_rounds_le {M : Type _} {Clause0_Meta : Type _} {Clause0_Payload : Type _}
    {Clause0_Rows : Type _} {Clause0_Addresses : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Meta Clause0_Payload Clause0_Rows Clause0_Addresses) (count : Std.Usize) (rows :
    Clause0_Rows) («at» : Std.Usize) :
    Bounded (Udp.new_loop memoryMemoryInst count rows «at») (((count).val - «at».val) * 5 + 0) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing rows «at» with
  | _ k ih =>
  subst hk
  rw [Udp.new_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ rows, Bounded (Udp.new_loop memoryMemoryInst count rows nxt) (((count).val -
        nxt.val) * 5 + 0) :=
      fun rows => ih _ (by scalar_tac) rows nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
