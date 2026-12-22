module

public import FictionetStack.Groups.Stack_clamped_now
public import FictionetStack.Groups.Stack_advance_clock
import all FictionetStack.Groups.Stack_clamped_now
import all FictionetStack.Groups.Stack_advance_clock

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize}

/-- The clock never goes back: a time before the last one counts as the last one. -/
def clampedNow (s : Stack R MB) (raw : U64) : U64 :=
  if raw < s.last_now then s.last_now else raw

theorem clamped_now_eq (s : Stack R MB) (raw : U64) :
    Stack.clamped_now s raw = ok (clampedNow s raw) := by
  unfold Stack.clamped_now clampedNow
  split <;> rfl

/-- `advance_clock` answers the time it keeps, and changes `last_now` only. -/
theorem advance_clock_eq (s : Stack R MB) (raw : U64) :
    Stack.advance_clock s raw = ok (clampedNow s raw, { s with last_now := clampedNow s raw }) := by
  unfold Stack.advance_clock
  rw [clamped_now_eq, Std.bind_ok]

end StackEffect
