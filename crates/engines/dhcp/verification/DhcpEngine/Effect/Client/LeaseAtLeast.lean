import FictionetEngineDhcp.Groups.lease_at_least

/-! # `lease_at_least`, the one place proofs read it

Form: exact `_eq` (`leaseAtLeast`, `lease_at_least_eq`).

`lease_at_least` raises a finite lease duration shorter than `min` seconds to
`min` seconds and leaves an infinite lease unchanged. `lease_at_least_eq` is
the only proof that unfolds `fictionet_engine_dhcp.lease_at_least`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The duration `lease_at_least` returns: a finite lease below `min` is raised
to `min`; infinity stays infinite. -/
def leaseAtLeast (lease : Duration) (min : U32) : Duration :=
  match lease with
  | .Seconds n => if n < min then .Seconds min else .Seconds n
  | .Infinity => .Infinity

/-- The effect lemma of `lease_at_least`. -/
theorem lease_at_least_eq (lease : Duration) (min : U32) :
    lease_at_least lease min = ok (leaseAtLeast lease min) := by
  unfold lease_at_least leaseAtLeast
  cases lease with
  | Seconds n =>
    by_cases h : n < min <;> simp [h]
  | Infinity => rfl

end DhcpEffect
