module

public import FictionetCore.Groups.addresses_Address

@[expose] public section

/-! # `width`, the one place proofs read it

`width` answers the bits of an address: `32` for IPv4, `128` for IPv6
(`bits`).

`width_eq` states the call. It is the only proof that unfolds
`addresses.width`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

/-- The bits of an address. -/
def bits : addresses.Address → U8
  | .V4 _ => 32#u8
  | .V6 _ => 128#u8

theorem width_eq (a : addresses.Address) : addresses.width a = ok (bits a) := by
  unfold addresses.width
  cases a <;> rfl

end CoreEffect.Addresses
