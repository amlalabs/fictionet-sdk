module

public import FictionetStack.Groups.facade_MAX_INSTANT_MICROS
import all FictionetStack.Groups.facade_MAX_INSTANT_MICROS

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackTime

/-- `MAX_INSTANT_MS` in microseconds. -/
theorem max_instant_micros_eq : facade.MAX_INSTANT_MICROS = 9223372036854775000#i64 := by
  unfold facade.MAX_INSTANT_MICROS
  rfl

end StackTime
