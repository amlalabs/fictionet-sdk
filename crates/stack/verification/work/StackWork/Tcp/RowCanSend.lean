import FictionetLayerTcpCounted.stream_Tcp_row_can_send
import StackWork.Tcp.Bounds

/-! # The work of `row_can_send`

`row_can_send` reads one row: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `row_can_send` reads one row: a numeral, for any state. -/
theorem tcp_row_can_send_work (s : Tcp M Bf Rn Rw Ow) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.row_can_send mem s «at») rowCanSendBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.row_can_send.bounded mem s «at»).mono (by unfold rowCanSendBound; bound_le)

end StackWork.Tcp
