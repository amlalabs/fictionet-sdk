import FictionetLayerUdp.Groups.udp_addresses

/-! # `udp_addresses`, the one place proofs read it

`udp_addresses source destination` pairs two addresses of the same family into
`some (datagram.Addresses.V4 ...)` or `some (datagram.Addresses.V6 ...)`, and
returns `none` when their families differ.

`udp_addresses_v4`, `udp_addresses_v6`, `udp_addresses_v4_v6`, and
`udp_addresses_v6_v4` state its exact result. This is the only file that
unfolds `udp_addresses`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- `udp_addresses` pairs two IPv4 addresses. -/
theorem udp_addresses_v4 (s d : Std.Array U8 4#usize) :
    udp_addresses (.V4 s) (.V4 d) = ok (some (.V4 s d)) := by
  unfold udp_addresses
  rfl

/-- `udp_addresses` pairs two IPv6 addresses. -/
theorem udp_addresses_v6 (s d : Std.Array U8 16#usize) :
    udp_addresses (.V6 s) (.V6 d) = ok (some (.V6 s d)) := by
  unfold udp_addresses
  rfl

/-- `udp_addresses` returns `none` on an IPv4 source and IPv6 destination. -/
theorem udp_addresses_v4_v6 (s : Std.Array U8 4#usize) (d : Std.Array U8 16#usize) :
    udp_addresses (.V4 s) (.V6 d) = ok none := by
  unfold udp_addresses
  rfl

/-- `udp_addresses` returns `none` on an IPv6 source and IPv4 destination. -/
theorem udp_addresses_v6_v4 (s : Std.Array U8 16#usize) (d : Std.Array U8 4#usize) :
    udp_addresses (.V6 s) (.V4 d) = ok none := by
  unfold udp_addresses
  rfl

end UdpEffect
