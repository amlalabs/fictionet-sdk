import FictionetLayerUdp.Groups.connected_ConnectedUdp_Insts_Fictionet_coreLayerLayerIpSendU32LeadingIpSendU32LeadingSendRefusal_forward_refusal

/-! # `ConnectedUdp`'s `forward_refusal`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_interface_datagrams
open connected.ConnectedUdp.Insts.Fictionet_coreLayerLayerIpSendU32LeadingIpSendU32LeadingSendRefusal
  (forward_refusal)

set_option autoImplicit false

namespace UdpEffect

/-- A refusal for length is passed on with what `inner_capacity` leaves of its limit. -/
theorem forward_refusal_too_large {binding : connected.ConnectedUdp} {outer inner : U32}
    (left : connected.inner_capacity outer = ok inner) :
    forward_refusal binding (.TooLarge outer) = ok (.TooLarge inner) := by
  unfold forward_refusal
  simp only [left, bind_ok]

/-- Every other refusal is passed on as it is. -/
theorem forward_refusal_other {binding : connected.ConnectedUdp} {why : SendRefusal}
    (other : ∀ outer, why ≠ .TooLarge outer) : forward_refusal binding why = ok why := by
  unfold forward_refusal
  cases why <;> first | rfl | exact absurd rfl (other _)

end UdpEffect
