module

public import FictionetCore.Groups.addresses_Address

@[expose] public section

/-! # `Address::v4`, the one place proofs read it

`Address::v4` makes an IPv4 address from a number, its bytes big-endian.

`v4_eq` states the call. It is the only proof that unfolds
`addresses.Address.v4`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

set_option autoImplicit false

namespace CoreEffect.Addresses

theorem v4_eq (v : U32) :
    addresses.Address.v4 v = ok (.V4 (core.num.U32.to_be_bytes v)) := by
  unfold addresses.Address.v4
  simp only [lift, bind_ok]

end CoreEffect.Addresses
