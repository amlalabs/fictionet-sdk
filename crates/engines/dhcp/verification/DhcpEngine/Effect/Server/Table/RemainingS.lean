import FictionetEngineDhcp

/-! # `table::REMAINING_S`, the one place proofs read it

`table::REMAINING_S`: the 32-bit infinity a lease time saturates at.

Form: a constant. `REMAINING_S_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem REMAINING_S_eq : server.table.REMAINING_S = 4294967295#u64 := by
  unfold server.table.REMAINING_S
  rfl

theorem REMAINING_S_val : server.table.REMAINING_S.val = 4294967295 := by
  rw [REMAINING_S_eq]
  rfl

end DhcpServerEffect
