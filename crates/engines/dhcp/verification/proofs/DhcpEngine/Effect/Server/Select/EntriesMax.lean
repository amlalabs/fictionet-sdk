import FictionetEngineDhcp

/-! # `select::ENTRIES_MAX`, the one place proofs read it

`select::ENTRIES_MAX`: the most options a reply draft holds.

Form: a constant. `ENTRIES_MAX_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem ENTRIES_MAX_eq : server.select.ENTRIES_MAX = 160#usize := by
  unfold server.select.ENTRIES_MAX
  rfl

theorem ENTRIES_MAX_val : server.select.ENTRIES_MAX.val = 160 := by
  rw [ENTRIES_MAX_eq]
  rfl

end DhcpServerEffect
