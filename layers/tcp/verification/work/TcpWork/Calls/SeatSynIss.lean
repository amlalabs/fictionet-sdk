import FictionetLayerTcpCounted.seat_syn_iss
import TcpWork.Calls.Isn
import TcpWork.Calls.UserConnSeatIss

/-! # Work of `seat_syn_iss`

One step, the ISN, at most three sequence reads, and seating it. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem seat_syn_iss.work {B E : Type _} (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Array Std.U8 32#usize) (now : Std.U64) :
    Bounded (seat_syn_iss i1 i2 i3 i4 row key now)
      (2 + addresses_of.cost + isnHashWork + seq.sub0.cost + 2 * seq.wire.cost + seq.lt32.cost +
        1 + seq.sub0.cost) := by
  unfold seat_syn_iss
  bound_done

end fictionet_layer_tcp.Counted
