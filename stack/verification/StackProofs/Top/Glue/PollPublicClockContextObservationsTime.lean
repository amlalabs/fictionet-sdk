import StackProofs.Top.Glue.PollWake
import StackProofs.Effect.Time.MaxInstantMicros
import StackProofs.Effect.Time.MaxInstantMs

/-! # What `poll_at` and `poll_delay` answer, in microseconds

Both reads take a timestamp in signed microseconds and a deadline in whole
milliseconds. `PublicWakeAnswer` is their answer for every timestamp and every
deadline: none when there is no deadline, the time counted from when the
deadline is reached, and the deadline itself when it is later. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A time in milliseconds as microseconds, at most the largest instant. -/
def instantMicros (ms : U64) : Int := min ((ms.val : Int) * 1000) facade.MAX_INSTANT_MICROS.val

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

theorem max_instant_micros_val : facade.MAX_INSTANT_MICROS.val = 9223372036854775000 := by
  simp only [StackTime.max_instant_micros_eq]; rfl

theorem max_instant_ms_val : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
  simp only [StackTime.max_instant_ms_eq]; rfl

theorem ms_to_micros_val (ms : U64) :
    ∃ micros, facade.ms_to_micros ms = ok micros ∧ micros.val = instantMicros ms := by
  unfold facade.ms_to_micros instantMicros
  rw [max_instant_micros_val]
  by_cases big : ms > facade.MAX_INSTANT_MS
  · have : facade.MAX_INSTANT_MS.val < ms.val := big
    rw [max_instant_ms_val] at this
    exact ⟨facade.MAX_INSTANT_MICROS, by simp [big], by rw [max_instant_micros_val]; omega⟩
  · have le : ms.val ≤ facade.MAX_INSTANT_MS.val := by
      have : ¬ (facade.MAX_INSTANT_MS.val < ms.val) := big
      omega
    rw [max_instant_ms_val] at le
    have cast : (UScalar.hcast .I64 ms).val = (ms.val : Int) := by
      simpa [lift] using UScalar.hcast_inBounds_spec .I64 ms (by scalar_tac)
    obtain ⟨p, run, value⟩ := Library.ok_of_spec
      (I64.mul_spec (x := UScalar.hcast .I64 ms) (y := 1000#i64)
        (by rw [cast]; scalar_tac) (by rw [cast]; scalar_tac))
    refine ⟨p, by simp [big, lift, run], ?_⟩
    have thousand : (1000#i64 : I64).val = 1000 := rfl
    rw [cast, thousand] at value
    omega

theorem micros_to_ms_val (micros : I64) :
    ∃ ms, fictionet_core.clock.micros_to_ms micros = ok ms ∧
      (ms.val : Int) = if micros.val < 0 then 0 else micros.val / 1000 := by
  unfold fictionet_core.clock.micros_to_ms
  by_cases neg : micros < 0#i64
  · have : micros.val < 0 := neg
    exact ⟨0#u64, by simp [neg], by simp [this]⟩
  · have nonneg : ¬ micros.val < 0 := neg
    have cast : ((IScalar.hcast .U64 micros).val : Int) = micros.val := by
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]
      omega
    obtain ⟨q, run, value⟩ := Library.ok_of_spec
      (U64.div_spec (x := IScalar.hcast .U64 micros) (y := 1000#u64) (by decide))
    refine ⟨q, by simp [neg, lift, run], ?_⟩
    have : (1000#u64 : U64).val = 1000 := rfl
    rw [ite_eq_right nonneg, value, this, Int.natCast_ediv, cast]
    rfl

theorem effective_micros_val (lastNow : U64) (timestamp : time.Instant) :
    ∃ base, facade.effective_micros lastNow timestamp.micros = ok base ∧
      base.val = readMicros lastNow timestamp := by
  obtain ⟨ms, run, value⟩ := micros_to_ms_val timestamp.micros
  obtain ⟨floor, floorRun, floorValue⟩ := ms_to_micros_val lastNow
  unfold facade.effective_micros readMicros
  rw [run, Std.bind_ok]
  by_cases neg : timestamp.micros.val < 0
  · have : timestamp.micros < 0#i64 := neg
    exact ⟨floor, by simp [this, floorRun], by simp [neg, floorValue]⟩
  · rw [ite_eq_right neg] at value
    have notNeg : ¬ timestamp.micros < 0#i64 := neg
    by_cases behind : ms < lastNow
    · have : ms.val < lastNow.val := behind
      exact ⟨floor, by simp [behind, floorRun], by rw [ite_eq_left (Or.inr (by omega)), floorValue]⟩
    · have : ¬ ms.val < lastNow.val := behind
      exact ⟨timestamp.micros, by simp [behind, notNeg], by rw [ite_eq_right (by omega)]⟩

/-- `poll_delay_micros` is the distance to a deadline not before `base`, over
the whole range of `I64`. -/
theorem poll_delay_micros_val {base wake : I64} (order : base.val ≤ wake.val) :
    ∃ d, facade.poll_delay_micros base wake = ok d ∧ (d.val : Int) = wake.val - base.val := by
  unfold facade.poll_delay_micros
  by_cases le : wake ≤ base
  · have : wake.val ≤ base.val := le
    exact ⟨0#u64, by simp [le], by have : (0#u64 : U64).val = 0 := rfl; omega⟩
  · simp only [le, ↓reduceIte]
    by_cases side : (base ≥ 0#i64 || wake < 0#i64) = true
    · rw [ite_eq_left side]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at side
      have fits : wake.val - base.val ≤ I64.max := by
        rcases side with h | h
        · have : 0 ≤ base.val := h; scalar_tac
        · have : wake.val < 0 := h; scalar_tac
      obtain ⟨d, run, value⟩ := Library.ok_of_spec
        (I64.sub_spec (x := wake) (y := base) (by scalar_tac) fits)
      refine ⟨IScalar.hcast .U64 d, by simp [run], ?_⟩
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]
      omega
    · rw [ite_eq_right side]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at side
      have baseNeg : base.val < 0 := by have : ¬ 0 ≤ base.val := side.1; omega
      have wakeNonneg : 0 ≤ wake.val := by have : ¬ wake.val < 0 := side.2; omega
      obtain ⟨i, iRun, iVal⟩ := Library.ok_of_spec
        (I64.sub_spec (x := (-1)#i64) (y := base) (by scalar_tac) (by scalar_tac))
      have minusOne : ((-1)#i64 : I64).val = -1 := rfl
      rw [minusOne] at iVal
      have castI : ((IScalar.hcast .U64 i).val : Int) = i.val := by
        rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]; omega
      have castW : ((IScalar.hcast .U64 wake).val : Int) = wake.val := by
        rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt wakeNonneg (by scalar_tac)]; omega
      obtain ⟨a, aRun, aVal⟩ := Library.ok_of_spec
        (U64.add_spec (x := IScalar.hcast .U64 wake) (y := IScalar.hcast .U64 i) (by scalar_tac))
      have one : (1#u64 : U64).val = 1 := rfl
      obtain ⟨b, bRun, bVal⟩ := Library.ok_of_spec (U64.add_spec (x := a) (y := 1#u64) (by scalar_tac))
      exact ⟨b, by simp [iRun, lift, aRun, bRun], by omega⟩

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
  obtain ⟨base, baseRun, baseVal⟩ := effective_micros_val lastNow timestamp
  by_cases never : wake = core.num.U64.MAX
  · exact ⟨base, none, none, baseRun, by simp [never, facade.poll_at_micros], rfl, .never never⟩
  · obtain ⟨raw, rawRun, rawVal⟩ := micros_to_ms_val timestamp.micros
    have nowEq := clamped raw rawRun
    let next : U64 := if wake < now then now else wake
    have nextEq : (if wake = core.num.U64.MAX then none else if wake < now then some now else some wake) =
        some next := by
      rw [ite_eq_right never]; dsimp only [next]; split <;> rfl
    obtain ⟨w, wRun, wVal⟩ := ms_to_micros_val next
    have nowBase : instantMicros now ≤ base.val := by
      rw [baseVal, nowEq]
      unfold readMicros instantMicros
      rw [max_instant_micros_val]
      by_cases lt : raw < lastNow
      · have : raw.val < lastNow.val := lt
        rw [ite_eq_left lt]
        split <;> rename_i h
        · exact le_refl _
        · split at rawVal <;> omega
      · have : ¬ raw.val < lastNow.val := lt
        rw [ite_eq_right lt]
        split <;> rename_i h <;> split at rawVal <;> omega
    let chosen : I64 := if w < base then base else w
    have chosenVal : chosen.val = max base.val (instantMicros wake) := by
      have wNext : w.val = max (instantMicros now) (instantMicros wake) := by
        rw [wVal]; dsimp only [next]
        unfold instantMicros
        by_cases lt : wake < now
        · have : wake.val < now.val := lt
          rw [ite_eq_left lt]; omega
        · have : ¬ wake.val < now.val := lt
          rw [ite_eq_right lt]; omega
      dsimp only [chosen]
      by_cases lt : w < base
      · have : w.val < base.val := lt
        rw [ite_eq_left lt]; omega
      · have : ¬ w.val < base.val := lt
        rw [ite_eq_right lt]; omega
    have atRun : facade.poll_at_micros base (some next) = ok (some chosen) := by
      unfold facade.poll_at_micros
      dsimp only [chosen]
      rw [wRun, Std.bind_ok]
      split <;> rfl
    obtain ⟨d, dRun, dVal⟩ := poll_delay_micros_val (base := base) (wake := chosen)
      (by rw [chosenVal]; exact le_max_left _ _)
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
