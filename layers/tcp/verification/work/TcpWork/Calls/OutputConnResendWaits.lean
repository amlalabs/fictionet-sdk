import TcpWork.Calls.OutputConnEmptySeq
import TcpWork.Calls.OutputConnPlanResend
import FictionetLayerTcpCounted.output_Conn_resend_waits

/-! # Work of `output.Conn.resend_waits`

`empty_seq` and at most one resend planned (`plan_resend`, a walk of the scoreboard). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.resend_waits.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (plan : output.Plan) :
    Bounded (output.Conn.resend_waits i1 i2 i3 i4 self plan) (34 + 3 * self.sacked.len.val) := by
  unfold output.Conn.resend_waits
  bound_done

end fictionet_layer_tcp.Counted
