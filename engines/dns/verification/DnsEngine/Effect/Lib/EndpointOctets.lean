import FictionetEngineDns

/-! # `Endpoint::octets`, the one place proofs read it

`octets` is the count of address octets an endpoint uses: 16 for an IPv6
(`wide`) endpoint, 4 for IPv4. `endpoint_octets_eq` is the only proof that
unfolds `Endpoint.octets`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- The count of address octets an endpoint uses (as a natural number). -/
def endpointOctetCount (e : Endpoint) : Nat := if e.wide then 16 else 4

/-- The count of address octets an endpoint uses. -/
def endpointOctets (e : Endpoint) : Usize := if e.wide then 16#usize else 4#usize

/-- The effect lemma of `Endpoint::octets`. -/
theorem endpoint_octets_eq (e : Endpoint) :
    Endpoint.octets e = ok (endpointOctets e) := by
  unfold Endpoint.octets endpointOctets; split <;> rfl

theorem endpointOctets_val (e : Endpoint) :
    (endpointOctets e).val = endpointOctetCount e := by
  unfold endpointOctets endpointOctetCount; split <;> rfl

theorem endpointOctetCount_le (e : Endpoint) : endpointOctetCount e ≤ 16 := by
  unfold endpointOctetCount; split <;> decide

end DnsEffect.Lib
