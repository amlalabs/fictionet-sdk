import FictionetLayerLink

/-! # `ether_type`, the one place proofs read it

`ether_type` answers the type field of a frame to a next hop: 0800 for an
IPv4 hop (RFC 894), 86DD for an IPv6 one (RFC 2464 section 3).
Straight-line: `ether_type_eq`. It is the only proof that unfolds
`ether_type`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The type field of a frame to `hop`. -/
def etherTypeOf : fictionet_core.addresses.Address → U16
  | .V4 _ => IPV4
  | .V6 _ => IPV6

theorem ether_type_eq (hop : fictionet_core.addresses.Address) :
    ether_type hop = ok (etherTypeOf hop) := by
  cases hop <;> rfl

end LinkEffect
