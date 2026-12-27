import FictionetLayerTcpCounted.stream_Tcp_close_at
import StackWork.Tcp.Bounds

/-! # The work of `close_at`

`close_at` makes a CLOSE on one row: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `close_at` makes a CLOSE on one row: a numeral, for any state. -/
theorem tcp_close_at_work (s : Tcp M Bf Rn Rw Ow) (now : U64) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.close_at mem s now «at») closeAtBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.close_at.bounded mem s now «at»).mono (by unfold closeAtBound; bound_le)

end StackWork.Tcp
