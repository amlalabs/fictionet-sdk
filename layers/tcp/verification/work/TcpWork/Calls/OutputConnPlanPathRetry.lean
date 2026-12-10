import TcpWork.Calls.OutputNextPathRetryHole
import FictionetLayerTcpCounted.output_next_path_retry_hole_loop

/-! # Work of `output.Conn.plan_path_retry`

A fixed number of steps, one `Runs.first_hole` over the SACKed runs for a
sent FIN, and the path-retry walk up to the edge, which lies at or below
SND.MAX (`output.next_path_retry_hole.work`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_path_retry.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.plan_path_retry i1 i2 i3 i4 self)
      (30 + 2 * self.sacked.len.val + (self.incarnation.send.max.val - self.incarnation.send.una.val + 1) * (13 + 15 * self.flight.len.val + 2 * self.sacked.len.val)) := by
  have r1 := seq.min64_le_right
  have r2 := seq.min64_min64_le_right
  unfold output.Conn.plan_path_retry
  bound_walk
  bound_prep
  all_goals (try dsimp only at *)
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
