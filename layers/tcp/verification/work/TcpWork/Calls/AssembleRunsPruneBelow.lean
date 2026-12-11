import TcpWork.Calls.AssemblePruneBelow

/-! # Work of `assemble.Runs.prune_below`

The table's rows (one callback) and `assemble.prune_below` on its `len`
runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.prune_below.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (ack : Std.U64) :
    Bounded (assemble.Runs.prune_below i1 i2 self ack) (4 + self.len.val * 2) := by
  unfold assemble.Runs.prune_below
  bound_done

end fictionet_layer_tcp.Counted
