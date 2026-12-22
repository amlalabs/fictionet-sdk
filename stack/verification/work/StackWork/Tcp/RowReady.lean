import FictionetLayerTcpCounted.stream_Tcp_row_unread
import StackWork.Tcp.Bounds
import FictionetLayerTcpCounted.stream_Tcp_row_ready

/-! # The work of `row_ready`

`row_ready` reads one row: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `row_ready` reads one row: a numeral, for any state. -/
theorem tcp_row_ready_work (s : Tcp M Bf Rn Rw Ow) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.row_ready mem s «at») rowReadyBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.row_ready.bounded mem s «at»).mono (by unfold rowReadyBound; bound_le)

end StackWork.Tcp
