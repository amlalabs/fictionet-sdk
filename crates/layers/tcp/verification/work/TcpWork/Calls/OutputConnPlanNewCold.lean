import TcpWork.Calls.OutputConnPlanLimitedTransmit
import FictionetLayerTcpCounted.output_Conn_plan_new_cold

/-! # Work of `output.Conn.plan_new_cold`

`plan_limited_transmit`, then a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_new_cold.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (unsent : Std.U64) :
    Bounded (output.Conn.plan_new_cold i1 i2 i3 i4 self unsent) (82 + 7 * self.sacked.len.val) := by
  unfold output.Conn.plan_new_cold
  bound_done

end fictionet_layer_tcp.Counted
