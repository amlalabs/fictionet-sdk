module

public import FictionetStack.Groups.facade_MAX_INSTANT_MS
import all FictionetStack.Groups.facade_MAX_INSTANT_MS

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackTime

/-- The last millisecond an `Instant` can hold. -/
theorem max_instant_ms_eq : facade.MAX_INSTANT_MS = 9223372036854775#u64 := by
  unfold facade.MAX_INSTANT_MS
  rfl

end StackTime
