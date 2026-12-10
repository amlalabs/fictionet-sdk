import FictionetLayerTcpCounted.Tcp_connect_conflicts_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.connect_conflicts_loop`

One index a round below `count`: at most `(2 + same_ends.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.connect_conflicts_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (skip : Std.Usize)
    (ends : conn.Ends) (count : Std.Usize) (i : Std.Usize) :
    Bounded (Tcp.connect_conflicts_loop memoryMemoryInst t skip ends count i) (((count).val -
        i.val) * (2 + same_ends.cost)) := by
  generalize hk : (count).val - i.val = k
  induction k using Nat.strong_induction_on generalizing t skip ends i with
  | _ k ih =>
  subst hk
  rw [Tcp.connect_conflicts_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (count) (by scalar_tac)
    have IH : ∀ t skip ends, Bounded (Tcp.connect_conflicts_loop memoryMemoryInst t skip ends count
        nxt) (((count).val - nxt.val) * (2 + same_ends.cost)) :=
      fun t skip ends => ih _ (by scalar_tac) t skip ends nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
