import FictionetEngineDns
import DnsEngine.Effect.Lib.Address
import DnsEngine.Effect.Lib.EndpointSameAddr

/-! # `Address::is_of`, the one place proofs read it

`is_of` holds when an endpoint has this address: the same family and the
same octets in use (`Endpoint::same_addr` of the address at port 0 and the
endpoint). Its value is `addressIsOf`. `address_is_of_eq` is the only proof
that unfolds `Address.is_of`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- Whether endpoint `e` has address `a`. -/
def addressIsOf (a : Address) (e : Endpoint) : Bool :=
  decide (addressOctets a = endpointAddrOctets e)

/-- The effect lemma of `Address::is_of`. -/
theorem address_is_of_eq (a : Address) (e : Endpoint) :
    Address.is_of a e = ok (addressIsOf a e) := by
  unfold Address.is_of
  rw [endpoint_same_addr_eq]
  rfl

theorem addressIsOf_iff (a : Address) (e : Endpoint) :
    addressIsOf a e = true ↔ addressOctets a = endpointAddrOctets e := by
  unfold addressIsOf; simp

/-- An endpoint has an address only of its own family. -/
theorem addressIsOf_wide {a : Address} {e : Endpoint} (h : addressIsOf a e = true) :
    a.wide = e.wide := by
  have hl := congrArg List.length ((addressIsOf_iff a e).mp h)
  have h16 : a.addr.val.length = 16 := a.addr.property
  rw [endpointAddrOctets_length] at hl
  unfold addressOctets addressOctetCount endpointOctetCount at hl
  rw [List.length_take, h16] at hl
  cases ha : a.wide <;> cases he : e.wide <;> simp [ha, he] at hl ⊢

end DnsEffect.Lib
