import FictionetLayerTcpCounted.user_Conn_readable
import StackWork.Tcp.Bounds
import FictionetLayerTcpCounted.stream_Tcp_readable

/-! # The work of `readable`

`readable` reads one row's received octets: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `readable` reads one row's received octets: a numeral, for any state. -/
theorem tcp_readable_work (s : Tcp M Bf Rn Rw Ow) («name» : fictionet_interface_streams.tcp.TcpName) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.readable mem s «name») readableBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.readable.bounded mem s «name»).mono (by unfold readableBound; bound_le)

end StackWork.Tcp
