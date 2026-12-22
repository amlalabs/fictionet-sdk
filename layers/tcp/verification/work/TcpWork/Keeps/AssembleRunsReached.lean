import TcpWork.Keeps.AssembleReached
import TcpWork.Explore.Tactic
import FictionetLayerTcp.Groups.assemble_Runs_reached
import FictionetLayerTcpCounted.assemble_Runs_reached

/-! # What `assemble.Runs.reached` keeps of the table

The table holds no more runs after (`assemble.reached` on its `len` runs). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.reached.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (next : Std.U64)
    (out : Std.U64 × assemble.Runs E) (c : Nat)
    (h : (assemble.Runs.reached i1 i2 self next).run = ok (out, c)) :
    RunsGrows self out.2 0 := by
  unfold assemble.Runs.reached at h
  explore_keep h

end fictionet_layer_tcp.Counted
