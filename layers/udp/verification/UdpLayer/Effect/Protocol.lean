import FictionetLayerUdp.Groups.PROTOCOL

/-! # `PROTOCOL`, the one place proofs read it

`protocol_val` is its value. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSend

/-- UDP's protocol number is 17 (RFC 768). -/
theorem protocol_val : PROTOCOL.val = 17 := by unfold PROTOCOL; rfl

end UdpLayerSend
