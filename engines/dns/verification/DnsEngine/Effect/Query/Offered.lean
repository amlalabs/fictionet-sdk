import FictionetEngineDns

/-! # `query::offered`, the one place proofs read it

`offered` is the UDP payload size a query offers: the size given, or 512
without one. `offered_eq` states it as `offeredOf`. It is the only proof
that unfolds `query.offered`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Query

/-- The size a query offers: the size given, or 512. -/
def offeredOf : Option U16 → U16
  | some size => size
  | none => 512#u16

/-- The effect of `query::offered`. -/
theorem offered_eq (opt : Option U16) : query.offered opt = ok (offeredOf opt) := by
  unfold query.offered
  cases opt <;> rfl

end DnsEffect.Query
