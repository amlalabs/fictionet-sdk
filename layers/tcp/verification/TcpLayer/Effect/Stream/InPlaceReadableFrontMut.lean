import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsInPlaceTcpNameStatus_readable_front_mut

/-! The receive view exposes no mutable slice and preserves the host.
`in_place_readable_front_mut_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

theorem in_place_readable_front_mut_eq (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.readable_front_mut mem s slot =
      ok (none, fun _ => s) := by
  unfold Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.readable_front_mut
  rfl

end TcpEffect
