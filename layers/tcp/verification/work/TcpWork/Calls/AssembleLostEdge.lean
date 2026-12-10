import TcpWork.Loops.AssembleLostEdgeLoop

/-! # Work of `assemble.lost_edge`

One step, then at most one round a run below `len`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.lost_edge.work (rows : Slice assemble.Run) (len : Std.Usize)
    (mss dropped : Std.U64) :
    Bounded (assemble.lost_edge rows len mss dropped) (1 + len.val) := by
  unfold assemble.lost_edge
  bound_done

end fictionet_layer_tcp.Counted
