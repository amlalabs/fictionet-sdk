import TcpWork.Calls.TcpSeat
import StackWork.Tcp.Bounds

/-! # The work of `seat`

`seat` checks the row's buffers, resets the row and puts it in its place: a numeral, for any state and row. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `seat` checks the row's buffers, resets the row and puts it in its place: a numeral, for any state and row. -/
theorem tcp_seat_work (s : Tcp M Bf Rn Rw Ow) («at» : Usize) (row : conn.Conn Bf Rn) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.seat mem s «at» row) seatBound :=
  (fictionet_layer_tcp.Counted.Tcp.seat.work mem s «at» row).mono (by unfold seatBound; bound_le)

end StackWork.Tcp
