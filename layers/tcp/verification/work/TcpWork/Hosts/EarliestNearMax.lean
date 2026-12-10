import TcpWork.Loops.TcpEarliestNearMaxLoop

/-! # Work of `Tcp.earliest_near_max`

One step, the row count read from storage, and the walk over those rows
(`Tcp.earliest_near_max_loop_rounds_le`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.earliest_near_max.work
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (count : Std.Usize)
    (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      self.rows = ok count) :
    Bounded (Tcp.earliest_near_max memoryMemoryInst self)
      (2 + count.val * (2 + alive.Conn.idle_on.cost)) := by
  unfold Tcp.earliest_near_max
  bound_done

end fictionet_layer_tcp.Counted
