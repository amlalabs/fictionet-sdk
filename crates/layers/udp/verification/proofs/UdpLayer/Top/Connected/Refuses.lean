import UdpLayer.Effect.Connected.ForwardRefusal
import UdpLayer.Effect.Connected.InnerCapacity

/-! # IP's refusal of a datagram `ConnectedUdp` carries, as the sender is told -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected fictionet_interface_datagrams
open fictionet_layer_udp.connected.ConnectedUdp.Insts.Fictionet_coreLayerLayerIpSendU32LeadingIpSendU32LeadingSendRefusal
  (forward_refusal)

set_option autoImplicit false

namespace UdpLayerRfc

/-- `forward_refusal` always answers. A refusal for length names the most octets
the sender may ask the binding to carry: IP's limit less the eight octets of the
UDP header, and never more than the Length field counts (RFC 768). Every other
refusal is passed on as it is. -/
theorem connected_refusal (binding : ConnectedUdp) (why : SendRefusal) :
    ∃ told, forward_refusal binding why = ok told ∧
      match why with
      | .TooLarge outer => ∃ inner : U32, told = .TooLarge inner ∧
          inner.val = min (outer.val - 8) 65527
      | other => told = other := by
  cases why with
  | TooLarge outer =>
    obtain ⟨inner, left, value⟩ := UdpEffect.inner_capacity_effect outer
    exact ⟨_, UdpEffect.forward_refusal_too_large left, inner, rfl, value⟩
  | _ => exact ⟨_, UdpEffect.forward_refusal_other (fun _ => SendRefusal.noConfusion), rfl⟩

end UdpLayerRfc
