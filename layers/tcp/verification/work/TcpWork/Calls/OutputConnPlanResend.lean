import TcpWork.Calls.OutputConnPlanLost
import TcpWork.Calls.OutputConnPlanFirst
import FictionetLayerTcp.Groups.output_Conn_plan_resend
import FictionetLayerTcpCounted.output_Conn_plan_resend

/-! # Work of `output.Conn.plan_resend`

One step and `plan_lost` or `plan_first`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_resend.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.plan_resend i1 i2 i3 i4 self) (32 + 3 * self.sacked.len.val) := by
  unfold output.Conn.plan_resend
  bound_done

end fictionet_layer_tcp.Counted
