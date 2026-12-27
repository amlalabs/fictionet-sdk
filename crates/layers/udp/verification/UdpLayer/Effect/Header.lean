import FictionetLayerUdp.Groups.HEADER

/-! # `HEADER`, the one place proofs read it

`header_val` is its value. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSend

/-- The UDP header is eight octets (RFC 768). -/
theorem header_val : HEADER.val = 8 := by unfold HEADER; rfl

end UdpLayerSend
