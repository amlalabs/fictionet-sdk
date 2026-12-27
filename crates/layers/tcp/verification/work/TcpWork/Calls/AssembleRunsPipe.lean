import TcpWork.Calls.AssemblePipe

/-! # Work of `assemble.Runs.pipe`

The table's rows (one callback) and `assemble.pipe` on its `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.pipe.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (una max edge rxt : Std.U64) :
    Bounded (assemble.Runs.pipe i1 i2 self una max edge rxt)
      (3 + self.len.val * (1 + assemble.hole_pipe.cost) + assemble.hole_pipe.cost) := by
  unfold assemble.Runs.pipe
  bound_done

end fictionet_layer_tcp.Counted
