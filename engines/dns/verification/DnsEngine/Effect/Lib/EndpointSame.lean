import FictionetEngineDns
import DnsEngine.Effect.Lib.EndpointSameAddr

/-! # `Endpoint::same`, the one place proofs read it

`same` holds when two endpoints have the same port and the same address
(`Endpoint::same_addr`). Its value is `endpointSame`.
`endpoint_same_eq` is the only proof that unfolds `Endpoint.same`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- Whether two endpoints are the same: one port and one address. -/
def endpointSame (a b : Endpoint) : Bool :=
  decide (a.port = b.port) && endpointSameAddr a b

/-- The effect lemma of `Endpoint::same`. -/
theorem endpoint_same_eq (a b : Endpoint) :
    Endpoint.same a b = ok (endpointSame a b) := by
  unfold Endpoint.same endpointSame
  by_cases hp : a.port = b.port
  · simp [hp, endpoint_same_addr_eq]
  · have hbne : (a.port != b.port) = true := by simpa [bne_iff_ne] using hp
    simp only [hbne, ↓reduceIte, hp, decide_false, Bool.false_and]

theorem endpointSame_iff (a b : Endpoint) :
    endpointSame a b = true ↔ a.port = b.port ∧ endpointAddrOctets a = endpointAddrOctets b := by
  unfold endpointSame
  rw [Bool.and_eq_true, decide_eq_true_iff, endpointSameAddr_iff]

theorem endpointSame_self (e : Endpoint) : endpointSame e e = true := by
  unfold endpointSame; simp [endpointSameAddr_self]

theorem endpointSame_comm (a b : Endpoint) : endpointSame a b = endpointSame b a := by
  unfold endpointSame
  rw [endpointSameAddr_comm]
  by_cases h : a.port = b.port
  · simp [h]
  · simp [h, Ne.symm h]

end DnsEffect.Lib
