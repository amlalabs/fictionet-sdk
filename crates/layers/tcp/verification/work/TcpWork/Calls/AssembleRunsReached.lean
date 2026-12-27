import TcpWork.Calls.AssembleReached
import FictionetLayerTcp.Groups.assemble_Runs_reached
import FictionetLayerTcpCounted.assemble_Runs_reached

/-! # Work of `assemble.Runs.reached`

The table's rows (one callback) and `assemble.reached` on its `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.reached.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (next : Std.U64) :
    Bounded (assemble.Runs.reached i1 i2 self next) (4 + self.len.val * 2) := by
  unfold assemble.Runs.reached
  bound_done

end fictionet_layer_tcp.Counted
