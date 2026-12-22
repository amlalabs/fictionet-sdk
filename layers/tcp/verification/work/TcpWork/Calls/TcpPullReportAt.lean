import TcpWork.Calls.TcpPullReport
import TcpWork.Hosts.StepClockRows
import FictionetLayerTcp.Groups.Tcp_pull_report_at
import FictionetLayerTcpCounted.Tcp_pull_report_at

/-! # Work of `Tcp.pull_report_at`

One step, the clock stepped (the rows kept, `Tcp.step_clock_rows`), and
`Tcp.pull_report`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.pull_report_at.work
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (now : Std.U64) (n : Std.Usize) (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (Tcp.pull_report_at memoryMemoryInst self now) (5 + 5 * n.val) := by
  have kept : ∀ e (s1 : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) c,
      (Tcp.step_clock memoryMemoryInst self now).run = ok ((e, s1), c) →
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n := by
    intro e s1 c h
    rw [Tcp.step_clock_rows memoryMemoryInst self now e s1 c h]
    exact hcount
  unfold Tcp.pull_report_at
  bound_done

end fictionet_layer_tcp.Counted
