import FictionetLayerTcpCounted.stream_Tcp_status
import StackWork.Tcp.Bounds

/-! # The work of `status`

`status` reads one row's status: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `status` reads one row's status: a numeral, for any state. -/
theorem tcp_status_work (s : Tcp M Bf Rn Rw Ow) («name» : fictionet_interface_streams.tcp.TcpName) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.status mem s «name») statusBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.status.bounded mem s «name»).mono (by unfold statusBound; bound_le)

end StackWork.Tcp
