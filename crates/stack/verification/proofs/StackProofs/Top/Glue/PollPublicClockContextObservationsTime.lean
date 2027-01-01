import ClockEndProofs
import StackProofs.Effect.Facade.Clock

/-! # What `poll_at` and `poll_delay` answer, in microseconds

Both reads take a time in microseconds and a deadline in whole milliseconds.
`PublicWakeAnswer` is their answer for every time and every deadline: none
when there is no deadline, the time counted from when the deadline is
reached, and the deadline itself when it is later. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The time both reads count from: the caller's, or the stack's clock when the caller's is in an
earlier millisecond. -/
def readMicros (lastNow : U64) (timestamp : Time) : Nat :=
  if timestamp.micros.val / 1000 < lastNow.val then instantMicros lastNow else timestamp.micros.val

/-- The answers of `poll_at` and `poll_delay` for the deadline `wake`. -/
inductive PublicWakeAnswer (lastNow : U64) (timestamp : Time) (wake : U64) :
    Option Time → Option core.time.Duration → Prop where
  | never (isMax : wake = core.num.U64.MAX) : PublicWakeAnswer lastNow timestamp wake none none
  | dueNow {at_ : Time} {delay : core.time.Duration} (notMax : wake ≠ core.num.U64.MAX)
      (due : instantMicros wake ≤ readMicros lastNow timestamp)
      (at_eq : at_.micros.val = readMicros lastNow timestamp) (delay_eq : ClockEnd.micros delay = 0) :
      PublicWakeAnswer lastNow timestamp wake (some at_) (some delay)
  | future {at_ : Time} {delay : core.time.Duration} (notMax : wake ≠ core.num.U64.MAX)
      (later : readMicros lastNow timestamp < instantMicros wake)
      (at_eq : at_.micros.val = instantMicros wake)
      (delay_eq : readMicros lastNow timestamp + ClockEnd.micros delay = instantMicros wake) :
      PublicWakeAnswer lastNow timestamp wake (some at_) (some delay)

/-- What the two reads do with the deadline `wake` answers exactly `PublicWakeAnswer`, at any clock
and any time. -/
theorem public_wake_answer_of_formula (lastNow : U64) (timestamp : Time) (wake now : U64)
    (clamped : now.val = max lastNow.val (timestamp.micros.val / 1000)) :
    ∃ base at_ delay, facade.effective lastNow timestamp = ok base ∧
      facade.poll_at base
        (if wake = core.num.U64.MAX then none else if wake < now then some now else some wake) = ok at_ ∧
      (match at_ with
        | none => ok none
        | some w => do
          let i ← w.micros - base.micros
          let d ← core.time.Duration.from_micros i
          ok (some d)) = ok delay ∧
      PublicWakeAnswer lastNow timestamp wake at_ delay := by
  obtain ⟨base, baseRun, baseVal⟩ := effective_spec lastNow timestamp
  change base.micros.val = readMicros lastNow timestamp at baseVal
  by_cases never : wake = core.num.U64.MAX
  · exact ⟨base, none, none, baseRun, by rw [ite_eq_left never]; rfl, rfl, .never never⟩
  · obtain ⟨at_, atRun, atVal⟩ := poll_at_spec base (some (if wake < now then now else wake))
    obtain ⟨due, rfl, dueVal⟩ := Option.map_eq_some_iff.1 atVal
    have value : due.micros.val = max base.micros.val (instantMicros wake) := by
      have := timestamp.micros.hmax
      rw [dueVal, baseVal]
      unfold readMicros instantMicros
      split <;> split <;> scalar_tac
    obtain ⟨i, less, iVal⟩ := Library.ok_of_spec
      (U64.sub_spec (x := due.micros) (y := base.micros) (by scalar_tac))
    obtain ⟨d, made, dVal⟩ := ClockEnd.from_micros_spec i
    refine ⟨base, some due, some d, baseRun, ?_, by simp only [less, made, bind_ok], ?_⟩
    · rw [ite_eq_right never, ← apply_ite some, atRun]
    · by_cases early : instantMicros wake ≤ readMicros lastNow timestamp
      · exact .dueNow never early (by omega) (by omega)
      · exact .future never (by omega) (by omega) (by omega)

#print axioms public_wake_answer_of_formula

end StackGlue.Poll
