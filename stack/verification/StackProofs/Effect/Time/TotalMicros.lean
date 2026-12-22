module

public import FictionetStack.Groups.time_Instant_total_micros
import all FictionetStack.Groups.time_Instant_total_micros

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackTime

/-- `total_micros` answers the field. -/
theorem total_micros_eq (t : time.Instant) : time.Instant.total_micros t = ok t.micros := by
  rfl

end StackTime
