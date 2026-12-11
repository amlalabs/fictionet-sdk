import TcpWork.Loops.AssembleReachedLoop
import TcpWork.Runs.Add
import TcpWork.Runs.AddLen

/-! # Work of `assemble.reached`

The runs the receive edge reaches counted (one round a run) and removed
(one step a run). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.reached.work (rows : Slice assemble.Run) (len : Std.Usize) (next : Std.U64) :
    Bounded (assemble.reached rows len next) (2 + len.val * 2) := by
  unfold assemble.reached
  bound_done

end fictionet_layer_tcp.Counted
