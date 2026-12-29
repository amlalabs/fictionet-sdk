import TcpWork.Calls.OutputConnPlanEcnHold
import FictionetLayerTcpCounted.output_Conn_plan_new_tx

/-! # Work of `output.Conn.plan_new_tx`

`plan_ecn_hold`, or `next_mss` and a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_new_tx.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (unsent : Std.U64) (counted : Bool) :
    Bounded (output.Conn.plan_new_tx i1 i2 i3 i4 self unsent counted) (62 + 2 * self.sacked.len.val) := by
  unfold output.Conn.plan_new_tx
  bound_done

end fictionet_layer_tcp.Counted
