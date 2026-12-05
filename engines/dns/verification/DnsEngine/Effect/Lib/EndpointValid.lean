import FictionetEngineDns

/-! # `Endpoint::valid`, the one place proofs read it

`valid` holds for an endpoint with a nonzero port. Its value is
`endpointValid`. `endpoint_valid_eq` is the only proof that unfolds
`Endpoint.valid`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- Whether an endpoint is usable: its port is not zero. -/
def endpointValid (e : Endpoint) : Bool := decide (e.port > 0#u16)

/-- The effect lemma of `Endpoint::valid`. -/
theorem endpoint_valid_eq (e : Endpoint) :
    Endpoint.valid e = ok (endpointValid e) := by
  unfold Endpoint.valid endpointValid; rfl

theorem endpointValid_iff (e : Endpoint) : endpointValid e = true ↔ 0 < e.port.val := by
  unfold endpointValid
  rw [decide_eq_true_iff]
  constructor
  · intro h; scalar_tac
  · intro h; scalar_tac

end DnsEffect.Lib
