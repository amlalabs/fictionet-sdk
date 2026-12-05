import FictionetLayerUdp.Groups.udp_addresses

/-! # `udp_addresses`, the one place proofs read it

`udp_addresses source destination` pairs two addresses of the same family into
`some (datagram.Addresses.V4 ...)` or `some (datagram.Addresses.V6 ...)`, and
returns `none` when their families differ.

`udp_addresses_eq` states its exact result. This is the only file that unfolds
`udp_addresses`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- The protocol-level address pair for `source` and `destination`, or `none` on mismatch. -/
def udpAddressesOf (source destination : fictionet_core.addresses.Address) :
    Option fictionet_proto_udp.datagram.Addresses :=
  match source, destination with
  | .V4 s, .V4 d => some (.V4 s d)
  | .V6 s, .V6 d => some (.V6 s d)
  | _, _ => none

/-- `udp_addresses` always returns `udpAddressesOf source destination`. -/
theorem udp_addresses_eq (source destination : fictionet_core.addresses.Address) :
    udp_addresses source destination = ok (udpAddressesOf source destination) := by
  unfold udp_addresses udpAddressesOf
  cases source <;> cases destination <;> rfl

end UdpEffect
