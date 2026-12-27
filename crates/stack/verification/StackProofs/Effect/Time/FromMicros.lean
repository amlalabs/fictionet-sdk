module

public import FictionetStack.Groups.time_Instant_from_micros
import all FictionetStack.Groups.time_Instant_from_micros

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackTime

/-- The instant with the given count of microseconds. -/
theorem from_micros_eq (micros : I64) : time.Instant.from_micros micros = ok ⟨micros⟩ := by
  rfl

end StackTime
