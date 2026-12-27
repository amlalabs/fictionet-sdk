import TcpWork.Calls.StreamTcpReadRecvAt
import StackWork.Tcp.Bounds

/-! # The work of `read_recv_at`

`read_recv_at` checks the row and copies its received octets into the `L` octets of `out`, for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `read_recv_at` checks the row and copies its received octets into the `L` octets of `out`, for any state. -/
theorem tcp_read_recv_at_work (s : Tcp M Bf Rn Rw Ow) (now : U64) («at» : Usize) (out : Slice U8) :
    Bounded (fictionet_layer_tcp.Counted.stream.Tcp.read_recv_at mem s now «at» out) (readRecvAtBound out.length) :=
  (fictionet_layer_tcp.Counted.stream.Tcp.read_recv_at.work mem s now «at» out).mono
    (by unfold readRecvAtBound; bound_le)

end StackWork.Tcp
