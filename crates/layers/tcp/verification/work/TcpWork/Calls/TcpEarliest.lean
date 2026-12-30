import TcpWork.Calls.TcpEarliestDeferred
import TcpWork.Loops.TcpEarliestLoop

/-! # Work of `Tcp.earliest`

The chosen reply compared, then `Tcp.earliest_deferred` or the walk over the `count` rows
(`Tcp.earliest_loop_rounds_le`): a row's `output.Conn.plan` at most once,
its work `P` for every row of the table. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.earliest.work
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (n : Std.Usize) (P : Nat) (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    (planWork : ∀ j row, memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows j = ok (some row) →
      ∀ r, Bounded (output.Conn.plan
        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r }) P) :
    Bounded (Tcp.earliest memoryMemoryInst self) (12 + n.val * (9 + P) + n.val * 3) := by
  have hz : (n.val - (0#usize).val) * (2 + P) = n.val * (2 + P) := by simp
  have fewer : n.val * (2 + P) ≤ n.val * (9 + P) := Nat.mul_le_mul_left _ (by omega)
  unfold Tcp.earliest
  bound_done

end fictionet_layer_tcp.Counted
