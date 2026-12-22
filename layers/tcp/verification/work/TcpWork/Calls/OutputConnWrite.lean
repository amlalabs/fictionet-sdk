import TcpWork.Calls.OutputConnBeginSyn
import TcpWork.Calls.OutputConnCopyText
import ProtoTcpWork.Calls.SegmentBeginEstablished
import ProtoTcpWork.Calls.SegmentSeal
import FictionetLayerTcp.Groups.output_Conn_write
import FictionetLayerTcpCounted.output_Conn_write

/-! # Work of `output.Conn.write`

The header begun (`begin_syn`, or in place for an established row,
`begin_established`), the text copied from the send buffer into `out`
(`copy_text`) and the header sealed: linear in the early runs (the SACK
blocks) and in `out`'s length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.write.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (built : output.Built) (out : Slice Std.U8) :
    Bounded (output.Conn.write i1 i2 i3 i4 self built out)
      (11000 + ring.Ring.run_at.cost + 8 * self.early.len.val + 4 * out.length) := by
  unfold output.Conn.write
  bound_done_split

end fictionet_layer_tcp.Counted
