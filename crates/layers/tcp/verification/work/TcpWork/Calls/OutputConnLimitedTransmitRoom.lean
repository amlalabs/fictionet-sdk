import TcpWork.Calls.AssembleRunsLostEdge
import TcpWork.Calls.AssembleRunsPipe
import FictionetLayerTcpCounted.output_Conn_limited_transmit_room

/-! # Work of `output.Conn.limited_transmit_room`

A fixed number of steps and two walks over the SACKed runs: the loss edge and
the pipe. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.limited_transmit_room.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.limited_transmit_room i1 i2 i3 i4 self) (15 + 7 * self.sacked.len.val) := by
  unfold output.Conn.limited_transmit_room
  bound_done

end fictionet_layer_tcp.Counted
