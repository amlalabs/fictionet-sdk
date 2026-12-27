import FictionetLayerTcpCounted.stream_Tcp_send_room
import StackWork.Tcp.Bounds

/-! # The work of `send_room`

`send_room` reads one row's send room: a numeral, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `send_room` reads one row's send room: a numeral, for any state. -/
theorem tcp_send_room_work (s : Tcp M Bf Rn Rw Ow) («name» : fictionet_interface_streams.tcp.TcpName) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.send_room mem s «name») sendRoomBound :=
  (fictionet_layer_tcp.Counted.stream.Tcp.send_room.bounded mem s «name»).mono (by unfold sendRoomBound; bound_le)

end StackWork.Tcp
