import FictionetLayerTcpCounted.stream_Tcp_abort_at
import StackWork.Tcp.Bounds

/-! # The work of `abort_at`

`abort_at` makes an ABORT on one row: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `abort_at` makes an ABORT on one row: a numeral, for any state. -/
theorem tcp_abort_at_work (s : Tcp M Bf Rn Rw Ow) (now : U64) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.abort_at mem s now «at») abortAtBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.abort_at.bounded mem s now «at»).mono (by unfold abortAtBound; bound_le)

end StackWork.Tcp
