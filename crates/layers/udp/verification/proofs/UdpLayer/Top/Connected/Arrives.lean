import UdpLayer.Effect.Connected.Arrive
import UdpLayer.Top.Connected.Receives

/-! # What `ConnectedUdp` does with a datagram from IP, against `rfc/udp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected fictionet_core.layer fictionet_interface_datagrams
open fictionet_layer_udp.connected.ConnectedUdp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8PairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingIpSendU32LeadingSendRefusalTuple
  (arrive)

set_option autoImplicit false

namespace UdpLayerRfc

/-- `arrive` always answers a datagram that IP hands up for UDP, and the binding
stays as it is. The datagram goes up as `HandsUp` says, under the protocol the
binding carries and with its IP options, or is dropped when `MayDrop` holds. That
`options_apart + 8` fits 16 bits is so for all that IP hands up, as at
`connected_receive_rfc`. -/
theorem connected_arrive_rfc {binding : ConnectedUdp} (made : Made binding) (now : U64)
    (incoming : Datagram (Slice U8)) {source destination : fictionet_core.addresses.Address}
    {octets : Slice U8} {A : Udp.IpAddrs}
    (ends : DatagramEndpoints.addresses incoming.endpoints = ok (source, destination))
    (carries : DatagramSharedASliceU8.datagram incoming = ok octets)
    (named : SameIp source destination A) :
    let ctx := receiveCtx incoming A
    ∃ answer, arrive binding now (.Upward (.Transport 17#u8 incoming)) = ok (answer, binding) ∧
      match answer with
      | .Up (.Upward (.Transport protocol up)) => protocol = binding.protocol ∧
          (incoming.options_apart.val + 8 ≤ 65535 → Udp.Host.udpOptionsOf up = optionsUp incoming) ∧
          ∃ data d, HandsUp binding incoming ctx (octs octets.val) up data d
      | .Done => MayDrop binding incoming ctx (octs octets.val)
      | _ => False := by
  intro ctx
  obtain ⟨answer, ran, answers⟩ := connected_receive_rfc made incoming ends carries named
  refine ⟨_, UdpEffect.arrive_datagram_udp ran, ?_⟩
  cases answer with
  | none => exact answers
  | some up => exact ⟨rfl, answers⟩

end UdpLayerRfc
