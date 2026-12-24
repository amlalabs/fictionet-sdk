import FictionetLayerTcpCounted.Tcp_clear_deferred_loop
import TcpWork.Calls.AliveConnPutOff
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.clear_deferred_loop`

One index a round below `count`: at most `19` steps a round, `17` of them to take a row's
mark (`alive.Conn.put_off.work`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.clear_deferred_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (count : Std.Usize)
    («at» : Std.Usize) :
    Bounded (Tcp.clear_deferred_loop memoryMemoryInst t count «at») (((count).val - «at».val) * 19)
        := by
  generalize hk : (count).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing t «at» with
  | _ k ih =>
  subst hk
  rw [Tcp.clear_deferred_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (count) (by scalar_tac)
    have IH : ∀ t, Bounded (Tcp.clear_deferred_loop memoryMemoryInst t count nxt) (((count).val -
        nxt.val) * 19) :=
      fun t => ih _ (by scalar_tac) t nxt rfl
    clear ih
    have mark := @alive.Conn.put_off.work Clause0_Buffer Clause0_Runs
    generalize @alive.Conn.put_off Clause0_Buffer Clause0_Runs = put at mark ⊢
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
