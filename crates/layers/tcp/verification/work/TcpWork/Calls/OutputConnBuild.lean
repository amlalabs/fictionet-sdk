import TcpWork.Calls.OutputConnFullHeaderLen
import FictionetLayerTcpCounted.output_Conn_window_field
import FictionetLayerTcpCounted.output_Conn_build

/-! # Work of `output.Conn.build`

A fixed number of steps including the scaled-window check and, for a full
header, `full_header_len`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.build.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (plan : output.Plan) :
    Bounded (output.Conn.build i1 i2 i3 i4 self plan) (81 + 8 * self.early.len.val) := by
  unfold output.Conn.build
  bound_done

end fictionet_layer_tcp.Counted
