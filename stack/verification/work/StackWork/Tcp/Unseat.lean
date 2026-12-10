import FictionetLayerTcpCounted.Tcp_unseat
import StackWork.Tcp.Bounds

/-! # The work of `unseat`

`unseat` takes a row out of its place: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `unseat` takes a row out of its place: a numeral, for any state. -/
theorem tcp_unseat_work (s : Tcp M Bf Rn Rw Ow) («at» : Usize) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.unseat mem s «at») unseatBound :=
  (fictionet_layer_tcp.Counted.Tcp.unseat.bounded mem s «at»).mono (by unfold unseatBound; bound_le)

end StackWork.Tcp
