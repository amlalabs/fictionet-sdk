import FictionetLayerTcpCounted.bound_to
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.Tcp_connection_loop
import FictionetLayerTcpCounted.matches_row

/-! # Rounds of `Tcp.connection_loop`

One index a round below `count`: at most `(2 + matches_row.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.connection_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type
    _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (ends : conn.Ends)
    (count : Std.Usize) («at» : Std.Usize) :
    Bounded (Tcp.connection_loop memoryMemoryInst t ends count «at») (((count).val - «at».val) * (2
        + matches_row.cost)) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t ends «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.connection_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t ends, Bounded (Tcp.connection_loop memoryMemoryInst t ends count nxt)
        (((count).val - nxt.val) * (2 + matches_row.cost)) :=
      fun t ends => ih _ (by scalar_tac) t ends nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
