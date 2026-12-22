module

public import FictionetCore.Groups.addresses_Address
public import FictionetCore.Groups.addresses_Address_v4
import all FictionetCore.Groups.addresses_Address_v4

@[expose] public section

/-! # `Address::v4`, the one place proofs read it

`v4_eq` states the address it makes. It is the only proof that unfolds
`addresses.Address.v4`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

/-- `Address::v4` makes the IPv4 address of the four octets of `value`, the
most significant first. -/
theorem v4_eq (value : U32) :
    addresses.Address.v4 value = ok (.V4 (core.num.U32.to_be_bytes value)) := by
  unfold addresses.Address.v4
  simp [lift]

end CoreEffect.Addresses
