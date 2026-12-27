import StackProofs.Effect.Facade.Clock
import StackProofs.Top.Glue.PollWake

/-! # What `poll_at` and `poll_delay` answer, in microseconds

Both reads take a timestamp in signed microseconds and a deadline in whole
milliseconds. `PublicWakeAnswer` is their answer for every timestamp and every
deadline: none when there is no deadline, the time counted from when the
deadline is reached, and the deadline itself when it is later. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The time both reads count from: the caller's timestamp, or the stack's
clock when the timestamp is negative or in an earlier millisecond. -/
def readMicros (lastNow : U64) (timestamp : time.Instant) : Int :=
  if timestamp.micros.val < 0 ∨ timestamp.micros.val / 1000 < lastNow.val then instantMicros lastNow
  else timestamp.micros.val

/-- The answers of `poll_at` and `poll_delay` for the deadline `wake`. -/
inductive PublicWakeAnswer (lastNow : U64) (timestamp : time.Instant) (wake : U64) :
    Option time.Instant → Option time.Duration → Prop where
  | never (isMax : wake = core.num.U64.MAX) : PublicWakeAnswer lastNow timestamp wake none none
  | dueNow {at_ : time.Instant} {delay : time.Duration} (notMax : wake ≠ core.num.U64.MAX)
      (due : instantMicros wake ≤ readMicros lastNow timestamp)
      (at_eq : at_.micros.val = readMicros lastNow timestamp) (delay_eq : delay.micros = 0#u64) :
      PublicWakeAnswer lastNow timestamp wake (some at_) (some delay)
  | future {at_ : time.Instant} {delay : time.Duration} (notMax : wake ≠ core.num.U64.MAX)
      (later : readMicros lastNow timestamp < instantMicros wake)
      (at_eq : at_.micros.val = instantMicros wake)
      (delay_eq : (delay.micros.val : Int) = instantMicros wake - readMicros lastNow timestamp) :
      PublicWakeAnswer lastNow timestamp wake (some at_) (some delay)

/-- The two facade steps after the socket and stack deadlines answer exactly
`PublicWakeAnswer`, at any clock and any timestamp. -/
theorem public_wake_answer_of_formula (lastNow : U64) (timestamp : time.Instant) (wake now : U64)
    (clamped : ∀ raw, fictionet_core.clock.micros_to_ms timestamp.micros = ok raw →
      now = if raw < lastNow then lastNow else raw) :
    ∃ base at_ delay, facade.effective_micros lastNow timestamp.micros = ok base ∧
      facade.poll_at_micros base
        (if wake = core.num.U64.MAX then none else if wake < now then some now else some wake) = ok at_ ∧
      (match at_ with
        | none => ok none
        | some w => do let d ← facade.poll_delay_micros base w; ok (some d)) = ok delay ∧
      PublicWakeAnswer lastNow timestamp wake (at_.map fun w => { micros := w })
        (delay.map fun d => { micros := d }) := by
  obtain ⟨base, baseRun, baseVal⟩ := effective_micros_spec lastNow timestamp.micros
  change base.val = readMicros lastNow timestamp at baseVal
  by_cases never : wake = core.num.U64.MAX
  · exact ⟨base, none, none, baseRun, by simp [never, poll_at_micros_none], rfl, .never never⟩
  · obtain ⟨raw, rawRun, rawVal⟩ := CoreClock.micros_to_ms_spec timestamp.micros
    have nowEq := clamped raw rawRun
    let next : U64 := if wake < now then now else wake
    have nextEq : (if wake = core.num.U64.MAX then none else if wake < now then some now else some wake) =
        some next := by
      rw [ite_eq_right never]; dsimp only [next]; split <;> rfl
    have nowBase : instantMicros now ≤ base.val := by
      rw [baseVal, nowEq]
      unfold readMicros instantMicros
      rw [max_instant_micros_val]
      by_cases lt : raw < lastNow
      · have : raw.val < lastNow.val := lt
        rw [ite_eq_left lt]
        split <;> rename_i h
        · exact le_refl _
        · omega
      · have : ¬ raw.val < lastNow.val := lt
        rw [ite_eq_right lt]
        split <;> omega
    obtain ⟨at_, atRun, atVal⟩ := poll_at_micros_spec base (some next)
    obtain ⟨chosen, rfl, chosenNext⟩ : ∃ chosen, at_ = some chosen ∧
        chosen.val = max base.val (instantMicros next) := by
      cases at_ with
      | none => simp at atVal
      | some chosen => exact ⟨chosen, rfl, by simpa using atVal⟩
    have chosenVal : chosen.val = max base.val (instantMicros wake) := by
      have nextVal : instantMicros next = max (instantMicros now) (instantMicros wake) := by
        dsimp only [next]
        unfold instantMicros
        by_cases lt : wake < now
        · have : wake.val < now.val := lt
          rw [ite_eq_left lt]; omega
        · have : ¬ wake.val < now.val := lt
          rw [ite_eq_right lt]; omega
      rw [chosenNext, nextVal]; omega
    obtain ⟨d, dRun, dVal⟩ := poll_delay_micros_spec base chosen
    refine ⟨base, some chosen, some d, baseRun, by rw [nextEq]; exact atRun, by simp [dRun], ?_⟩
    by_cases due : instantMicros wake ≤ readMicros lastNow timestamp
    · have eq : chosen.val = base.val := by rw [chosenVal, baseVal]; exact max_eq_left due
      exact .dueNow never due (eq.trans baseVal) (UScalar.eq_of_val_eq (by
        have : (0#u64 : U64).val = 0 := rfl
        change d.val = _
        omega))
    · have later : readMicros lastNow timestamp < instantMicros wake := by omega
      have eq : chosen.val = instantMicros wake := by
        rw [chosenVal, baseVal]; exact max_eq_right (le_of_lt later)
      exact .future never later eq (by change (d.val : Int) = _; omega)

#print axioms public_wake_answer_of_formula

end StackGlue.Poll
