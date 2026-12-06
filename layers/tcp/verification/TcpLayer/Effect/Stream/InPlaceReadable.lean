import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsInPlaceTcpNameStatus_readable

/-! The in-place receive view is the named stream's readable view.
`in_place_readable_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

theorem in_place_readable_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.readable mem s slot =
      stream.Tcp.readable mem s slot := by
  unfold Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.readable
  rfl

end TcpEffect
