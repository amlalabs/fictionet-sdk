import TcpWork.Calls.OutputConnPlanNoResend
import TcpWork.Calls.OutputConnPlanResend
import FictionetLayerTcp.Groups.output_Conn_plan_owed
import FictionetLayerTcpCounted.output_Conn_plan_owed

/-! # Work of `output.Conn.plan_owed`

One step, `plan_resend`, then `plan_no_resend` or a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_owed.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.plan_owed i1 i2 i3 i4 self) (110 + 10 * self.sacked.len.val) := by
  unfold output.Conn.plan_owed
  bound_done

end fictionet_layer_tcp.Counted
