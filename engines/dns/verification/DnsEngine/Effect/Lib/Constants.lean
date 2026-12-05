import FictionetEngineDns

/-! # `CLOCK_LIMIT` and `HIGH_PORTS`, the one place proofs read them

`CLOCK_LIMIT` is the bound the resolver keeps its clock and deadlines under
(2^62 milliseconds); `HIGH_PORTS` is the count of ports from 1024 up
(65536 - 1024), the room the resolver's source ports come from. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

theorem clock_limit_eq : CLOCK_LIMIT = 4611686018427387904#u64 := by
  unfold CLOCK_LIMIT; rfl

theorem clock_limit_val : CLOCK_LIMIT.val = 4611686018427387904 := by
  rw [clock_limit_eq]; rfl

theorem high_ports_eq : HIGH_PORTS = 64512#u64 := by
  unfold HIGH_PORTS; rfl

theorem high_ports_val : HIGH_PORTS.val = 64512 := by
  rw [high_ports_eq]; rfl

end DnsEffect.Lib
