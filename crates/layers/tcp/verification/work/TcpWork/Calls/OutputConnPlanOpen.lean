import TcpWork.Calls.OutputConnPlanOwed
import TcpWork.Calls.OutputConnPlanPathRetry
import FictionetLayerTcpCounted.output_Conn_plan_syn
import FictionetLayerTcpCounted.output_Conn_plan_open

/-! # Work of `output.Conn.plan_open`

One step, then the SYN, a path retry and new data, or `plan_owed`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_open.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.plan_open i1 i2 i3 i4 self) (130 + 10 * self.sacked.len.val + (self.incarnation.send.next.val - self.incarnation.send.una.val + 1) * (13 + 15 * self.flight.len.val + 2 * self.sacked.len.val)) := by
  unfold output.Conn.plan_open
  bound_done

end fictionet_layer_tcp.Counted
