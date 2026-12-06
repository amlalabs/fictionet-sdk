import FictionetEngineDns

/-! # `CLOCK_LIMIT`, the one place proofs read it

`CLOCK_LIMIT` is the bound the resolver keeps its clock and deadlines under:
2^62 milliseconds. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lib

theorem clock_limit_eq : CLOCK_LIMIT = 4611686018427387904#u64 := by
  unfold CLOCK_LIMIT; rfl

theorem clock_limit_val : CLOCK_LIMIT.val = 4611686018427387904 := by
  rw [clock_limit_eq]; rfl

end DnsEffect.Lib
