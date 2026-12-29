module

public import FictionetProtoUdp.Groups.datagram_is_v4_addr
import all FictionetProtoUdp.Groups.datagram_is_v4_addr

/-! # `datagram::is_v4_addr`, the one place proofs read it

`is_v4_addr` returns `true` for an `Address::V4` entry and `false` for
`Address::V6`.

`is_v4_addr_eq` gives its exact answer as `isV4AddrValue`. This is the only
file that unfolds `datagram.is_v4_addr`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core.addresses fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Whether an `Address` entry is an IPv4 address. -/
def isV4AddrValue : Address → Bool
  | .V4 _ => true
  | .V6 _ => false

/-- `datagram::is_v4_addr` returns `isV4AddrValue entry`. -/
theorem is_v4_addr_eq (entry : Address) :
    datagram.is_v4_addr entry = ok (isV4AddrValue entry) := by
  unfold datagram.is_v4_addr isV4AddrValue
  cases entry <;> rfl

end ProtoUdpEffect
