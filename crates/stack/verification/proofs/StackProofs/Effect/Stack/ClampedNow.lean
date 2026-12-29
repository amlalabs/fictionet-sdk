import FictionetStack.Groups.Stack_clamped_now
import FictionetStack.Groups.Stack_advance_clock
import StackProofs.Acceptance.OnMemory

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- The clock never goes back: a time before the last one counts as the last one. -/
def clampedNow (s : stackOn! lm im) (raw : U64) : U64 :=
  if raw < s.last_now then s.last_now else raw

theorem clamped_now_eq (s : stackOn! lm im) (raw : U64) :
    Stack.clamped_now lm.mem im.mem s raw = ok (clampedNow s raw) := by
  unfold Stack.clamped_now clampedNow
  split <;> rfl

/-- `advance_clock` answers the time it keeps, and changes `last_now` only. -/
theorem advance_clock_eq (s : stackOn! lm im) (raw : U64) :
    Stack.advance_clock lm.mem im.mem s raw = ok (clampedNow s raw, { s with last_now := clampedNow s raw }) := by
  unfold Stack.advance_clock
  rw [clamped_now_eq, Std.bind_ok]

end StackEffect
