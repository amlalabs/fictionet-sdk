import FictionetLayerTcpCounted.Tcp_earliest_near_max_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.earliest_near_max_loop`

One index a round below `count`: at most `(2 + alive.Conn.idle_on.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.earliest_near_max_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (count : Std.Usize)
    («at» : Std.Usize) :
    Bounded (Tcp.earliest_near_max_loop memoryMemoryInst t count «at») (((count).val - «at».val) *
        (2 + alive.Conn.idle_on.cost)) := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.earliest_near_max_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t, Bounded (Tcp.earliest_near_max_loop memoryMemoryInst t count nxt) (((count).val
        - nxt.val) * (2 + alive.Conn.idle_on.cost)) :=
      fun t => ih _ (by scalar_tac) t nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
