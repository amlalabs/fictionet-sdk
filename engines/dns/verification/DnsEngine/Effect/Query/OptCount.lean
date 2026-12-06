import FictionetEngineDns

/-! # `query::opt_count`, the one place proofs read it

`opt_count` is the number of OPT records a query carries: one with a size to
offer, none without. `opt_count_eq` states it as `optCountOf`. It is the
only proof that unfolds `query.opt_count`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Query

/-- The number of OPT records: one with a size, none without. -/
def optCountOf : Option U16 → Usize
  | some _ => 1#usize
  | none => 0#usize

/-- The effect of `query::opt_count`. -/
theorem opt_count_eq (opt : Option U16) : query.opt_count opt = ok (optCountOf opt) := by
  unfold query.opt_count
  cases opt <;> rfl

end DnsEffect.Query
