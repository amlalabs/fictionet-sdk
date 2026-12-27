import FictionetEngineDhcp

/-! # `budget::REPLY_BYTES_MAX`, the one place proofs read it

`budget::REPLY_BYTES_MAX`: the longest reply the server writes, 548 octets.

Form: a constant. `REPLY_BYTES_MAX_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem REPLY_BYTES_MAX_eq : server.budget.REPLY_BYTES_MAX = 548#usize := by
  unfold server.budget.REPLY_BYTES_MAX
  rfl

theorem REPLY_BYTES_MAX_val : server.budget.REPLY_BYTES_MAX.val = 548 := by
  rw [REPLY_BYTES_MAX_eq]
  rfl

end DhcpServerEffect
