import FictionetRouter.Groups.table_add_one
import Library

/-! # Effect of `table::add_one`

This is the only file that unfolds `table.add_one`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Table

/-- `table::add_one` always succeeds with saturating addition by `1`. -/
theorem add_one_spec (count : U64) :
    ∃ next : U64, table.add_one count = ok next ∧ next.val = min U64.max (count.val + 1) := by
  refine ⟨core.num.U64.saturating_add count 1#u64, rfl, ?_⟩
  simpa using Library.u64_saturating_add_val count 1#u64

end RouterProofs.Table
