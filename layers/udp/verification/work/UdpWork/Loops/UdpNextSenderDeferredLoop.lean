import FictionetLayerUdpCounted.Udp_next_sender_deferred_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.next_sender_deferred_loop`

One row a round from `turn`, wrapping, `count` rows at most: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.next_sender_deferred_loop_rounds_le {M : Type _} {Clause0_Meta : Type _}
    {Clause0_Payload : Type _} {Clause0_Rows : Type _} {Clause0_Addresses : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Meta Clause0_Payload Clause0_Rows
    Clause0_Addresses) (t : Clause0_Rows) (count : Std.Usize) («at» : Std.Usize) (seen :
    Std.Usize) :
    Bounded (Udp.next_sender_deferred_loop memoryMemoryInst t count «at» seen) (((count).val -
        seen.val) * 2 + 0) := by
  generalize hk : (count).val - seen.val = k
  induction k using Nat.strong_induction_on generalizing t «at» seen with
  | _ k ih =>
  subst hk
  rw [Udp.next_sender_deferred_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next seen (count) (by scalar_tac)
    have IH : ∀ t «at», Bounded (Udp.next_sender_deferred_loop memoryMemoryInst t count «at» nxt)
        (((count).val - nxt.val) * 2 + 0) :=
      fun t «at» => ih _ (by scalar_tac) t «at» nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
