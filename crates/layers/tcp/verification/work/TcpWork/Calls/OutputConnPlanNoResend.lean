import TcpWork.Calls.OutputConnPlanNewCold
import FictionetLayerTcpCounted.output_Conn_plan_no_resend

/-! # Work of `output.Conn.plan_no_resend`

A fixed number of steps and at most one `plan_new_cold`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_no_resend.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.plan_no_resend i1 i2 i3 i4 self) (112 + 9 * self.sacked.len.val) := by
  unfold output.Conn.plan_no_resend
  bound_done

end fictionet_layer_tcp.Counted
