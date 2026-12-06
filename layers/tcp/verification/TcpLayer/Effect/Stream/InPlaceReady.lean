import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsInPlaceTcpNameStatus_ready

/-! A live name exposes its receive count. An absent name has a count of zero.
`in_place_ready_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

theorem in_place_ready_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.ready mem s slot = (do
      let found ← stream.Tcp.named mem s slot
      ok ((found.map fun row => UScalar.cast .U64 row.recv_buffer.len).getD 0#u64)) := by
  unfold Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.ready
  congr 1
  funext found
  cases found <;> rfl

end TcpEffect
