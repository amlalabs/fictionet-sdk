import TcpLayer.Inv.TopInv.RowsInv

/-! # The clock a host call sets on a row -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpLayerTopDataUserHelpers

/-- `Tcp::host_call` moves the row's clock to the host's and never back. -/
theorem row_clock_bounds {was clock : U64} (le : was.val ≤ clock.val) :
    was.val ≤ (if clock > was then clock else was).val ∧
      (if clock > was then clock else was).val ≤ clock.val := by
  split
  · exact ⟨le, Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _, le⟩

#print axioms row_clock_bounds
end TcpLayerTopDataUserHelpers
