import FictionetLayerTcpCounted.stream_Tcp_row_state
import StackWork.Tcp.Bounds

/-! # The work of `row_state`

`row_state` reads one row: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `row_state` reads one row: a numeral, for any state. -/
theorem tcp_row_state_work (s : Tcp M Bf Rn Rw Ow) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.row_state mem s «at») rowStateBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.row_state.bounded mem s «at»).mono (by unfold rowStateBound; bound_le)

end StackWork.Tcp
