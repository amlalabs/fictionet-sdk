import TcpWork.Loops.TcpPullReportLoop

/-! # Work of `Tcp.pull_report`

One step, the count read, and one walk over the `count` rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.pull_report.work
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (n : Std.Usize) (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (Tcp.pull_report memoryMemoryInst self) (2 + 5 * n.val) := by
  unfold Tcp.pull_report
  bound_done

end fictionet_layer_tcp.Counted
