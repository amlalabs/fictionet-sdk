import FictionetLayerTcpCounted.Tcp_flush_resets_first_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.flush_resets_first_loop`

One index a round below `count`: at most `(2 + Tcp.reset_first.cost + Tcp.flush_row_reset.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.flush_resets_first_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    («at» : Std.Usize)
    (ends : conn.Ends) (count : Std.Usize) (i : Std.Usize) :
    Bounded (Tcp.flush_resets_first_loop memoryMemoryInst self «at» ends count i) ((count.val - i.val) *
      (2 + Tcp.reset_first.cost + Tcp.flush_row_reset.cost)) := by
  generalize hk : count.val - i.val = k
  induction k using Nat.strong_induction_on generalizing self i with
  | _ k ih =>
  subst hk
  rw [Tcp.flush_resets_first_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i count (by scalar_tac)
    have IH : ∀ self, Bounded (Tcp.flush_resets_first_loop memoryMemoryInst self «at» ends count
        nxt) ((count.val - nxt.val) * (2 + Tcp.reset_first.cost + Tcp.flush_row_reset.cost)) :=
      fun self => ih _ (by scalar_tac) self nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
