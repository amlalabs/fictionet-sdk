module

public import FictionetProtoUdp.Groups.datagram_is_v4_addr
import all FictionetProtoUdp.Groups.datagram_is_v4_addr

/-! # `datagram::is_v4_addr`, the one place proofs read it

`is_v4_addr` returns `true` for an `IpAddress::V4` entry and `false` for
`IpAddress::V6`.

`is_v4_addr_eq` gives its exact answer as `isV4AddrValue`. This is the only
file that unfolds `datagram.is_v4_addr`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Whether an `IpAddress` entry is an IPv4 address. -/
def isV4AddrValue : datagram.IpAddress → Bool
  | .V4 _ => true
  | .V6 _ => false

/-- `datagram::is_v4_addr` returns `isV4AddrValue entry`. -/
theorem is_v4_addr_eq (entry : datagram.IpAddress) :
    datagram.is_v4_addr entry = ok (isV4AddrValue entry) := by
  unfold datagram.is_v4_addr isV4AddrValue
  cases entry <;> rfl

end ProtoUdpEffect
