import FictionetEngineDhcp

/-! # `request::Address::valid`, the one place proofs read it

`valid address`: the address of a valid option, none for an absent or
invalid one (`addressOf`).

Form: straight-line (one outcome). `valid_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- The address a request's address option holds. -/
def addressOf : server.request.Address → Option U32
  | .Valid a => some a
  | _ => none

/-- The effect lemma of `request::Address::valid`. -/
theorem valid_eq (a : server.request.Address) :
    server.request.Address.valid a = ok (addressOf a) := by
  unfold server.request.Address.valid
  cases a <;> rfl

end DhcpServerReq
