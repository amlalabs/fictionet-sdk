module

public import FictionetCore.Groups.addresses_Address
public import FictionetCore.Groups.addresses_Address_v6
import all FictionetCore.Groups.addresses_Address_v6

@[expose] public section

/-! # `Address::v6`, the one place proofs read it

`v6_eq` states the address it makes. It is the only proof that unfolds
`addresses.Address.v6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

/-- `Address::v6` makes the IPv6 address of the sixteen octets of `value`, the
most significant first. -/
theorem v6_eq (value : U128) :
    addresses.Address.v6 value = ok (.V6 (core.num.U128.to_be_bytes value)) := by
  unfold addresses.Address.v6
  simp [lift]

end CoreEffect.Addresses
