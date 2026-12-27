module

public import Library

@[expose] public section

/-! # The length of a padded frame -/

open Aeneas Aeneas.Std

namespace StackEffect.Tx

/-- A frame padded to the least length holds the whole packet. -/
theorem le_padded (total least : Usize) : total ≤ if total < least then least else total := by
  split
  · rename_i short; exact Nat.le_of_lt short
  · exact Nat.le_refl _

end StackEffect.Tx
