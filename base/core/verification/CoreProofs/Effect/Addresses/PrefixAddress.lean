module

public import FictionetCore.Groups.addresses_Address

@[expose] public section

/-! # `Prefix::address`, the one place proofs read it

`Prefix::address` answers the prefix's address.

`prefix_address_eq` states the call. It is the only proof that unfolds
`addresses.Prefix.impl.address`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

theorem prefix_address_eq (p : addresses.Prefix) :
    addresses.Prefix.impl.address p = ok p.address := by
  unfold addresses.Prefix.impl.address
  rfl

end CoreEffect.Addresses
