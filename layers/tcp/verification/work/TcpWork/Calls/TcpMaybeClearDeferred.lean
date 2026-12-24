import TcpWork.Calls.TcpClearDeferred
import FictionetLayerTcp.Groups.Tcp_maybe_clear_deferred
import FictionetLayerTcpCounted.Tcp_maybe_clear_deferred

/-! # Work of `Tcp.maybe_clear_deferred`

One step and at most one `Tcp.clear_deferred`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
  {Clause0_Owed : Type _}

theorem Tcp.maybe_clear_deferred.work
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (now : Std.U64) (n : Std.Usize) (hcount : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (Tcp.maybe_clear_deferred memoryMemoryInst self now) (3 + 19 * n.val) := by
  unfold Tcp.maybe_clear_deferred
  bound_done

end fictionet_layer_tcp.Counted
