import TcpWork.Keeps.AssemblePruneBelow
import TcpWork.Explore.Tactic

/-! # What `assemble.Runs.prune_below` keeps of the table

The table holds no more runs after (`assemble.prune_below` on its `len`
runs). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.prune_below.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (ack : Std.U64)
    (out : assemble.Runs E) (c : Nat)
    (h : (assemble.Runs.prune_below i1 i2 self ack).run = ok (out, c)) :
    RunsGrows self out 0 := by
  unfold assemble.Runs.prune_below at h
  explore_keep h

end fictionet_layer_tcp.Counted
