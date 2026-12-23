import FictionetLayerTcp

/-! # `Tcp::set_device_mtu`, the one place TCP's proofs read it

The host keeps the IP MTU of the device it was put on; nothing else changes.
`Tcp.set_device_mtu_eq` is the only proof of the TCP layer that unfolds
`fictionet_layer_tcp.Tcp.set_device_mtu`; proofs of the stack still do.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::set_device_mtu` always answers, with the MTU stored. -/
theorem Tcp.set_device_mtu_eq {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (mtu : Std.U32) :
    fictionet_layer_tcp.Tcp.set_device_mtu mem s mtu = ok { s with device_mtu := mtu } := by
  unfold fictionet_layer_tcp.Tcp.set_device_mtu; rfl

end TcpEffect
