import TcpWork.Loops.AssemblePipeLoop

/-! # Work of `assemble.pipe`

One round a run of the table (`assemble.pipe_loop`), and the hole past the
last run (`assemble.hole_pipe`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.pipe.work (rows : Slice assemble.Run) (len : Std.Usize)
    (una max edge rxt : Std.U64) :
    Bounded (assemble.pipe rows len una max edge rxt)
      (1 + len.val * (1 + assemble.hole_pipe.cost) + assemble.hole_pipe.cost) := by
  unfold assemble.pipe
  bound_done

end fictionet_layer_tcp.Counted
