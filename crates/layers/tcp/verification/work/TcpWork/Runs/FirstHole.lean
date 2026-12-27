import TcpWork.Loops.AssembleFirstHoleLoop
import FictionetLayerTcp.Groups.assemble_Runs_first_hole
import FictionetLayerTcpCounted.assemble_Runs_first_hole

/-! # Work of `assemble.first_hole` and `assemble.Runs.first_hole`

At most two steps a run of the table, `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.first_hole.work (rows : Slice assemble.Run) (len : Std.Usize)
    («from» max : Std.U64) :
    Bounded (assemble.first_hole rows len «from» max) (1 + len.val * 2) := by
  unfold assemble.first_hole
  bound_done

theorem assemble.Runs.first_hole.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) («from» max : Std.U64) :
    Bounded (assemble.Runs.first_hole i1 i2 self «from» max) (3 + self.len.val * 2) := by
  unfold assemble.Runs.first_hole
  bound_done

end fictionet_layer_tcp.Counted
