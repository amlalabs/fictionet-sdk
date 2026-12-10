import TcpWork.Calls.AssembleLostEdge

/-! # Work of `assemble.Runs.lost_edge`

The table's rows (one callback) and `assemble.lost_edge` on its `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.lost_edge.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (mss : Std.U64) :
    Bounded (assemble.Runs.lost_edge i1 i2 self mss) (3 + self.len.val) := by
  unfold assemble.Runs.lost_edge
  bound_done

end fictionet_layer_tcp.Counted
