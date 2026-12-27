import TcpWork.Calls.OutputConnOutgoing
import TcpWork.Calls.EmptySlice
import ProtoTcpWork.Calls.SegmentBegin
import FictionetLayerTcpCounted.output_Conn_begin_syn

/-! # Work of `output.Conn.begin_syn`

The outgoing header made (`outgoing`, its SACK blocks from the early runs)
and begun (`segment.begin`, no bytes after the header). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.begin_syn.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (built : output.Built) (header : Slice Std.U8) (text : Std.Usize) :
    Bounded (output.Conn.begin_syn i1 i2 i3 i4 self built header text)
      (10000 + 8 * self.early.len.val) := by
  have empty := @empty_slice_length
  unfold output.Conn.begin_syn
  bound_done

end fictionet_layer_tcp.Counted
