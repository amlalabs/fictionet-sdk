import TcpWork.Loops.TcpEarliestDeferredLoop

/-! # Work of `Tcp.earliest_deferred`

A fixed number of steps, then the walk over the `count` rows
(`Tcp.earliest_deferred_loop0_rounds_le` and `Tcp.earliest_deferred_loop1_rounds_le`): a row's `output.Conn.plan` at
most once, its work `P` for every row of the table. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.earliest_deferred.work
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (n : Std.Usize) (P : Nat) (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    (planWork : ∀ j row, memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows j = ok (some row) →
      ∀ r, Bounded (output.Conn.plan
        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r }) P) :
    Bounded (Tcp.earliest_deferred memoryMemoryInst self) (10 + n.val * (2 + P) + n.val * 3) := by
  have hz : (n.val - (0#usize).val) * (2 + P) = n.val * (2 + P) := by simp
  unfold Tcp.earliest_deferred
  bound_done

end fictionet_layer_tcp.Counted
