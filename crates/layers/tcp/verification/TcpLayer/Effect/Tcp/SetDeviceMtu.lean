import FictionetLayerTcp.Groups.Tcp_set_device_mtu

/-! # `Tcp::set_device_mtu`, the one place TCP's proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::set_device_mtu` writes the device MTU and nothing else. -/
theorem Tcp.set_device_mtu_eq {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (mtu : Std.U32) :
    fictionet_layer_tcp.Tcp.set_device_mtu mem s mtu = ok { s with device_mtu := mtu } := by
  unfold fictionet_layer_tcp.Tcp.set_device_mtu; rfl

end TcpEffect
