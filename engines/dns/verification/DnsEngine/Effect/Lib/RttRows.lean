import FictionetEngineDns

/-! # `RTT_ROWS`, the one place proofs read it

The RTT cache holds at most `RTT_ROWS` rows: 1024. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- The RTT cache's row count. -/
theorem rtt_rows_eq : RTT_ROWS = 1024#usize := by simp [RTT_ROWS]

theorem rtt_rows_val : RTT_ROWS.val = 1024 := by rw [rtt_rows_eq]; rfl

end DnsEffect.Lib
