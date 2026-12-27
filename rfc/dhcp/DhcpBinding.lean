module
public import DhcpProtoSpec
@[expose] public section

/-! # What a DHCP server keeps of a client's lease -/

namespace Dhcp

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o The client's previous address as recorded in the client's (now
    expired or released) binding, if that address is in the server's
    pool of available addresses and not already allocated, ELSE

RFC 2131 4.3.4:
  Upon receipt of a DHCPRELEASE message, the server marks the network
  address as not allocated.  The server SHOULD retain a record of the
  client's initialization parameters for possible reuse in response to
  subsequent requests from the client.
-/
/-- A binding (RFC 2131 §2.1, §4.3): the client's address, the expiry and
T1 and T2 the server committed (moments on the server's clock, `none` =
infinity), the configuration parameters recorded for the client, and
whether the client released it (§4.3.4: the address is "not allocated";
"The server SHOULD retain a record of the client's initialization
parameters"). A binding past its expiry, or released, is the client's
"previous address" of §4.3.1. -/
structure Binding where
  addr : IPv4
  expiry : Option Nat
  t1 : Option Nat
  t2 : Option Nat
  params : UInt8 → Option Bytes
  released : Bool

/- RFC text (verbatim):
RFC 2131 4.3.1:
  o Any parameters from the existing binding that differ from the Host
    Requirements Document defaults,

RFC 2131 4.4.5:
  Times T1 and T2 are configurable by the server through options.  T1
  defaults to (0.5 * duration_of_lease).  T2 defaults to (0.875 *
  duration_of_lease).
-/
/-- The value a binding gives for `c` under §4.3.1 (`DEVIATIONS.md`). T1 and
T2 are not among them: they belong to one lease, and the binding holds them
as the moments `t1` and `t2`. -/
def Binding.param (b : Binding) (c : UInt8) : Option Bytes :=
  if c = 58 ∨ c = 59 then none else b.params c

end Dhcp
