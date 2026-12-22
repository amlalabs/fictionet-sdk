import TcpWork.Calls.AssembleRunsLostEdge
import TcpWork.Runs.FirstHole
import FictionetLayerTcpCounted.output_Conn_data_mss
import FictionetLayerTcpCounted.output_Conn_plan_lost

/-! # Work of `output.Conn.plan_lost`

A fixed number of steps and two walks over the SACKed runs: the lost edge
and the first hole below it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_lost.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.plan_lost i1 i2 i3 i4 self) (30 + 3 * self.sacked.len.val) := by
  unfold output.Conn.plan_lost
  bound_done

end fictionet_layer_tcp.Counted
