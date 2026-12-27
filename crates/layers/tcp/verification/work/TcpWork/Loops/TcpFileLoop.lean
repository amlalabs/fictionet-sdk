import FictionetLayerTcpCounted.Tcp_flow_holds
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.Tcp_file_loop

/-! # Rounds of `Tcp.file_loop`

One index a round below `FLOW_WAYS`: at most `(1 + Tcp.flow_holds.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.file_loop_rounds_le {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer
    Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize) (bucket : Std.Usize) (free :
    Std.Usize) (way : Std.Usize) :
    Bounded (Tcp.file_loop memoryMemoryInst self «at» bucket free way) (((FLOW_WAYS).val - way.val)
        * (1 + Tcp.flow_holds.cost)) := by
  generalize hk : (FLOW_WAYS).val - way.val = k
  induction k using Nat.strong_induction_on generalizing self «at» bucket free way with
  | _ k ih =>
  subst hk
  rw [Tcp.file_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next way (FLOW_WAYS) (by scalar_tac)
    have IH : ∀ self «at» bucket free, Bounded (Tcp.file_loop memoryMemoryInst self «at» bucket
        free nxt) (((FLOW_WAYS).val - nxt.val) * (1 + Tcp.flow_holds.cost)) :=
      fun self «at» bucket free => ih _ (by scalar_tac) self «at» bucket free nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
