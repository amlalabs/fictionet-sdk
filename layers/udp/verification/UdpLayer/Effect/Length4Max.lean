import FictionetLayerUdp.Groups.LENGTH4_MAX

/-! # `LENGTH4_MAX`: the most octets a UDP datagram holds over IPv4 -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSend

theorem length4_val : LENGTH4_MAX.val = 65515 := by unfold LENGTH4_MAX; rfl

end UdpLayerSend
