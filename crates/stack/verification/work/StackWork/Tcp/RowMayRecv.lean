import FictionetLayerTcpCounted.stream_Tcp_row_may_recv
import StackWork.Tcp.Bounds

/-! # The work of `row_may_recv`

`row_may_recv` reads one row: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `row_may_recv` reads one row: a numeral, for any state. -/
theorem tcp_row_may_recv_work (s : Tcp M Bf Rn Rw Ow) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.row_may_recv mem s «at») rowMayRecvBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.row_may_recv.bounded mem s «at»).mono (by unfold rowMayRecvBound; bound_le)

end StackWork.Tcp
