module

public import FictionetCore.Groups.addresses_Address

@[expose] public section

/-! # `Address::v6`, the one place proofs read it

`Address::v6` makes an IPv6 address from a number, its bytes big-endian.

`v6_eq` states the call. It is the only proof that unfolds
`addresses.Address.v6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

theorem v6_eq (v : U128) :
    addresses.Address.v6 v = ok (.V6 (core.num.U128.to_be_bytes v)) := by
  unfold addresses.Address.v6
  simp only [lift, bind_ok]

end CoreEffect.Addresses
