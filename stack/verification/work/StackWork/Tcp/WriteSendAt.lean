import TcpWork.Calls.StreamTcpWriteSendAt
import StackWork.Tcp.Bounds

/-! # The work of `write_send_at`

`write_send_at` checks the row and writes the `L` octets of `data` into its send buffer, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `write_send_at` checks the row and writes the `L` octets of `data` into its send buffer, for any state. -/
theorem tcp_write_send_at_work (s : Tcp M Bf Rn Rw Ow) (now : U64) («at» : Usize) (data : Slice U8) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.write_send_at mem s now «at» data) (writeSendAtBound data.length) :=
  (fictionet_layer_tcp.Counted.stream.Tcp.write_send_at.work mem s now «at» data).mono
    (by unfold writeSendAtBound; bound_le)

end StackWork.Tcp
