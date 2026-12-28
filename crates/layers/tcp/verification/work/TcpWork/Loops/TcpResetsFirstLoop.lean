import FictionetLayerTcpCounted.Tcp_resets_first_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.resets_first_loop`

One index a round below `count`: at most `(3 + Tcp.reset_first.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.resets_first_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) («at» : Std.Usize)
    (ends : conn.Ends) (count : Std.Usize) (resets : Std.Usize) (i : Std.Usize) :
    Bounded (Tcp.resets_first_loop memoryMemoryInst t «at» ends count resets i) ((count.val - i.val) *
      (3 + Tcp.reset_first.cost)) := by
  generalize hk : count.val - i.val = k
  induction k using Nat.strong_induction_on generalizing resets i with
  | _ k ih =>
  subst hk
  rw [Tcp.resets_first_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i count (by scalar_tac)
    have IH : ∀ resets, Bounded (Tcp.resets_first_loop memoryMemoryInst t «at» ends count
        resets nxt) ((count.val - nxt.val) * (3 + Tcp.reset_first.cost)) :=
      fun resets => ih _ (by scalar_tac) resets nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
