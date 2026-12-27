import TcpWork.Loops.AssemblePruneBelowLoop
import TcpWork.Runs.Add
import TcpWork.Runs.AddLen

/-! # Work of `assemble.prune_below`

The runs below the ACK counted (one round a run) and removed (one step a
run). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.prune_below.work (rows : Slice assemble.Run) (len : Std.Usize) (ack : Std.U64) :
    Bounded (assemble.prune_below rows len ack) (2 + len.val * 2) := by
  unfold assemble.prune_below
  bound_done

end fictionet_layer_tcp.Counted
