module

public import FictionetCore.Groups.addresses_Address

@[expose] public section

/-! # `Prefix::length`, the one place proofs read it

`Prefix::length` answers the prefix's length.

`prefix_length_eq` states the call. It is the only proof that unfolds
`addresses.Prefix.impl.length`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

theorem prefix_length_eq (p : addresses.Prefix) :
    addresses.Prefix.impl.length p = ok p.length := by
  unfold addresses.Prefix.impl.length
  rfl

end CoreEffect.Addresses
