import TcpWork.Calls.OutputConnOutgoing
import FictionetProtoTcpCounted.segment_header_len
import FictionetLayerTcp.Groups.output_Conn_full_header_len
import FictionetLayerTcpCounted.output_Conn_full_header_len

/-! # Work of `output.Conn.full_header_len`

One step, `outgoing`, and the header's length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.full_header_len.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (plan : output.Plan) (window : Std.U16)
    (text : Std.Usize) :
    Bounded (output.Conn.full_header_len i1 i2 i3 i4 self plan window text) (60 + 8 * self.early.len.val) := by
  unfold output.Conn.full_header_len
  bound_done

end fictionet_layer_tcp.Counted
