module
public import FictionetCore
public import CoreModels.Duration
@[expose] public section

/-! # The end of the clock

A wait added to a time, and a count of milliseconds made a time, end at the clock's last moment when
they are past it. A part of a microsecond counts as a whole one. The text is over the two calls, so
that wrong ones are another instance. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace ClockEnd

/-- A span in whole microseconds, a part of one as a whole one, with no bound. -/
def micros (span : core.time.Duration) : Nat :=
  span.secs.val * 1000000 + (span.nanos.val + 999) / 1000

/-- The two calls. -/
structure Calls where
  add : Time → core.time.Duration → Result Time
  from_millis : U64 → Result Time

/-- The ones that run. -/
def native : Calls := ⟨Time.Insts.CoreOpsArithAddDurationTime.add, Time.from_millis⟩

/-- Past the last moment is the last moment: no panic, and no time from the start again. -/
def EndsThere (calls : Calls) : Prop :=
  (∀ now span, ∃ time, calls.add now span = ok time ∧
    time.micros.val = min (now.micros.val + micros span) U64.max) ∧
  ∀ millis, ∃ time, calls.from_millis millis = ok time ∧
    time.micros.val = min (millis.val * 1000) U64.max

end ClockEnd
