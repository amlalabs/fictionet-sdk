import FictionetLayerUdp.Groups.LENGTH6_MAX

/-! # `LENGTH6_MAX`: the most octets a UDP datagram holds over IPv6 -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSend

theorem length6_val : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl

end UdpLayerSend
