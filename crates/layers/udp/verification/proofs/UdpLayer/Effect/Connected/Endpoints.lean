import AddressOctets
import DatagramsInterface.Effect.EndpointsAddresses
import FictionetLayerUdp.Groups.connected_endpoints
import UdpLayer.Effect.UdpAddresses
import UdpLayer.Lemmas.Rfc.Octets

/-! # `connected::endpoints`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpEffect

/-- Two addresses of one family are the endpoints of a datagram between them. -/
theorem endpoints_of_pair {source destination : fictionet_core.addresses.Address}
    {pair : fictionet_proto_udp.datagram.Addresses}
    (one_family : udp_addresses source destination = ok (some pair)) :
    ∃ endpoints, connected.endpoints source destination = ok (some endpoints) ∧
      DatagramEndpoints.addresses endpoints = ok (source, destination) := by
  unfold connected.endpoints
  cases source <;> cases destination <;>
    simp_all [udp_addresses_v4_v6, udp_addresses_v6_v4, DatagramsEffect.endpoints_addresses_eq,
      lift, AddressOctets.u32_to_from, AddressOctets.u128_to_from]

end UdpEffect
