import FictionetStack.Groups.time_Instant_total_micros

/-! # An instant's microseconds -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `total_micros` reads the instant's count of microseconds. -/
theorem total_micros_eq (t : time.Instant) : time.Instant.total_micros t = ok t.micros := by
  unfold time.Instant.total_micros
  rfl

end StackEffect
