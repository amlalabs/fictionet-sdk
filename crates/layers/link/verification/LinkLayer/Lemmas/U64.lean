import Aeneas

/-! # `u64` values the link's timers read

`u64::MAX` as a number. The values of saturating steps are in
`Library`. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace LinkLayerState

theorem u64_max_val : core.num.U64.MAX.val = U64.max := by
  simp [core.num.U64.MAX, U64.max, U64.rMax, U64.numBits, UScalarTy.numBits]

theorem u64_max_nat : U64.max = 2 ^ 64 - 1 := by
  simp [U64.max, U64.numBits, UScalarTy.numBits]

end LinkLayerState
