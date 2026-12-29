import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt

/-! # The clock a poll sets (for the clause `Clocked` of the whole-stack statement)

`advance_time` is the one write of the interface's clock, at the start of every poll. With the
clock in step with the stack's millisecond clock (`timeRead` of a reached state) it leaves the
later of the clock before and the time asked, to the microsecond: the value `Clocked` names.

This is not the clause. The clause also needs that nothing after `advance_time` in a poll, and
no other call, writes the clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAcceptJoin

open StackGlue.Poll

/-- **The clock after `advance_time`** is the later of the clock before and the time asked. -/
theorem advance_time_now {R MB : Usize} {before timed : ifaceOn! lm R MB}
    {timestamp eff : time.Instant}
    (most : before.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms before.now.micros = ok before.stack.last_now)
    (run : iface.InterfaceOf.advance_time lm.mem before timestamp = ok (eff, timed)) :
    timed.now.micros.val = max before.now.micros.val timestamp.micros.val := by
  cases maintenanceClock_iff.mp ⟨eff, run⟩ with
  | same eq => rw [eq, Int.max_def]; split <;> rfl
  | clamped _ clamp => exact clamp_micros_later most timeRead clamp

end StackAcceptJoin
