import FictionetLayerTcpCounted.stream_Tcp_row_takes_send
import StackWork.Tcp.Bounds

/-! # The work of `row_takes_send`

`row_takes_send` reads one row: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `row_takes_send` reads one row: a numeral, for any state. -/
theorem tcp_row_takes_send_work (s : Tcp M Bf Rn Rw Ow) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.row_takes_send mem s «at») rowTakesSendBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.row_takes_send.bounded mem s «at»).mono (by unfold rowTakesSendBound; bound_le)

end StackWork.Tcp
