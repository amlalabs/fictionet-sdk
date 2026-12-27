module

public import FictionetStack.Groups.facade_clamp_micros
public import FictionetStack.Groups.facade_effective_micros
public import FictionetStack.Groups.facade_ms_to_micros
public import FictionetStack.Groups.facade_poll_at_micros
public import FictionetStack.Groups.facade_poll_delay_micros
public import CoreProofs.Clock
public import StackProofs.Effect.Time.MaxInstantMicros
public import StackProofs.Effect.Time.MaxInstantMs
public import Table
import all FictionetStack.Groups.facade_clamp_micros
import all FictionetStack.Groups.facade_effective_micros
import all FictionetStack.Groups.facade_ms_to_micros
import all FictionetStack.Groups.facade_poll_at_micros
import all FictionetStack.Groups.facade_poll_delay_micros

@[expose] public section

/-! # The clock conversions of the facade

Public times are signed microseconds; the stack counts whole milliseconds. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace StackGlue.Poll

/-- Whole non-negative milliseconds corresponding to a signed microsecond
timestamp, matching `micros_to_ms`. -/
def microsToMsVal (micros : I64) : Nat :=
  if micros.val < 0 then 0 else micros.val.toNat / 1000

/-- A time in milliseconds as microseconds, at most the largest instant. -/
def instantMicros (ms : U64) : Int := min ((ms.val : Int) * 1000) facade.MAX_INSTANT_MICROS.val

theorem max_instant_micros_val : facade.MAX_INSTANT_MICROS.val = 9223372036854775000 := by
  rw [StackTime.max_instant_micros_eq]; rfl

theorem max_instant_ms_val : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
  rw [StackTime.max_instant_ms_eq]; rfl

/-- `micros_to_ms` always answers `microsToMsVal`, at most `facade.MAX_INSTANT_MS`. -/
theorem micros_to_ms_spec (micros : I64) :
    ∃ ms, fictionet_core.clock.micros_to_ms micros = ok ms ∧
      ms.val = microsToMsVal micros ∧ ms ≤ facade.MAX_INSTANT_MS := by
  obtain ⟨ms, run, value⟩ := CoreClock.micros_to_ms_spec micros
  refine ⟨ms, run, ?_, ?_⟩
  · unfold microsToMsVal
    split <;> omega
  · show ms.val ≤ facade.MAX_INSTANT_MS.val
    rw [max_instant_ms_val]
    have : micros.val ≤ 9223372036854775807 := by scalar_tac
    omega

/-- `ms_to_micros` always answers `instantMicros`. -/
theorem ms_to_micros_spec (ms : U64) :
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
    obtain ⟨p, run, value⟩ := ok_of_spec
      (I64.mul_spec (x := UScalar.hcast .I64 ms) (y := 1000#i64)
        (by rw [cast]; scalar_tac) (by rw [cast]; scalar_tac))
    refine ⟨p, by simp [big, lift, run], ?_⟩
    have thousand : (1000#i64 : I64).val = 1000 := rfl
    rw [cast, thousand] at value
    omega

/-- `facade.clamp_micros` always succeeds, computes `max last_now_ms (micros_to_ms raw_micros)`,
and preserves both monotonicity and the microsecond-to-millisecond clock invariant. -/
theorem clamp_micros_spec (prev_micros : I64) (last_now_ms : U64) (raw_micros : I64) :
    ∃ clamped, facade.clamp_micros prev_micros last_now_ms raw_micros = ok clamped ∧
      clamped.ms.val = max last_now_ms.val (microsToMsVal raw_micros) ∧
      clamped.ms_advanced = decide (last_now_ms.val < microsToMsVal raw_micros) ∧
      (clamped.ms_advanced = false → prev_micros.val ≤ clamped.micros.val) ∧
      (last_now_ms ≤ facade.MAX_INSTANT_MS →
        fictionet_core.clock.micros_to_ms prev_micros = ok last_now_ms →
        prev_micros.val ≤ clamped.micros.val ∧
        clamped.ms ≤ facade.MAX_INSTANT_MS ∧
        fictionet_core.clock.micros_to_ms clamped.micros = ok clamped.ms) := by
  obtain ⟨raw_ms, hraw, hrawVal, hrawMax⟩ := micros_to_ms_spec raw_micros
  unfold facade.clamp_micros
  rw [hraw, Std.bind_ok]
  by_cases hgt : raw_ms > last_now_ms
  · have hgtVal : last_now_ms.val < raw_ms.val := hgt
    refine ⟨{ micros := raw_micros, ms := raw_ms, ms_advanced := true }, by rw [ite_eq_left hgt],
      by dsimp only; omega, by dsimp only; simp [← hrawVal, hgtVal], fun h => (by cases h), fun _ hprev => ?_⟩
    obtain ⟨pm, hpm, hpmVal, _⟩ := micros_to_ms_spec prev_micros
    rw [hprev, ok.injEq] at hpm
    subst pm
    refine ⟨?_, hrawMax, hraw⟩
    dsimp only
    unfold microsToMsVal at hrawVal hpmVal
    split at hrawVal
    · omega
    · split at hpmVal
      · omega
      · have hltNat : prev_micros.val.toNat < raw_micros.val.toNat := by omega
        omega
  · rw [ite_eq_right hgt]
    have hleVal : raw_ms.val ≤ last_now_ms.val := by scalar_tac
    by_cases heq : raw_ms = last_now_ms
    · rw [ite_eq_left heq]
      by_cases hlt : raw_micros < prev_micros
      · refine ⟨{ micros := prev_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_left hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun _ => le_refl _, fun hmax hprev => ⟨le_refl _, hmax, hprev⟩⟩
      · refine ⟨{ micros := raw_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_right hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun _ => (by dsimp only; scalar_tac),
          fun hmax _ => ⟨by scalar_tac, hmax, by rwa [heq] at hraw⟩⟩
    · rw [ite_eq_right heq]
      obtain ⟨floor, hfl, hflSpec⟩ := ms_to_micros_spec last_now_ms
      have back (most : last_now_ms ≤ facade.MAX_INSTANT_MS) :
          fictionet_core.clock.micros_to_ms floor = ok last_now_ms := by
        obtain ⟨ms, run, value⟩ := CoreClock.micros_to_ms_spec floor
        have : last_now_ms.val ≤ facade.MAX_INSTANT_MS.val := most
        rw [max_instant_ms_val] at this
        unfold instantMicros at hflSpec
        rw [max_instant_micros_val] at hflSpec
        rw [run, show ms = last_now_ms from UScalar.eq_of_val_eq (by omega)]
      rw [hfl, Std.bind_ok]
      by_cases hlt : floor < prev_micros
      · refine ⟨{ micros := prev_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_left hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun _ => le_refl _, fun hmax hprev => ⟨le_refl _, hmax, hprev⟩⟩
      · refine ⟨{ micros := floor, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_right hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun _ => (by dsimp only; scalar_tac),
          fun hmax _ => ⟨by scalar_tac, hmax, back hmax⟩⟩

/-- The clamp gives the later of the two times when the earlier clock is in step with the
millisecond clock. -/
theorem clamp_micros_later {prev raw : I64} {last : U64} {clamped : facade.ClampedTime}
    (most : last ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms prev = ok last)
    (run : facade.clamp_micros prev last raw = ok clamped) :
    clamped.micros.val = max prev.val raw.val := by
  obtain ⟨rawMs, rawRun, rawVal, -⟩ := micros_to_ms_spec raw
  obtain ⟨prevMs, prevRun, prevVal, -⟩ := micros_to_ms_spec prev
  obtain rfl : prevMs = last := Eq.mp ok.injEq (prevRun.symm.trans timeRead)
  obtain ⟨floor, floorRun, floorVal⟩ := ms_to_micros_spec prevMs
  have mostVal : prevMs.val ≤ 9223372036854775 := by
    have : prevMs.val ≤ facade.MAX_INSTANT_MS.val := most
    rwa [max_instant_ms_val] at this
  unfold instantMicros at floorVal
  rw [max_instant_micros_val, Int.min_def] at floorVal
  unfold microsToMsVal at rawVal prevVal
  unfold facade.clamp_micros at run
  rw [rawRun, Std.bind_ok] at run
  rw [Int.max_def]
  by_cases later : rawMs > prevMs
  · rw [ite_eq_left later] at run
    obtain rfl := Eq.mp ok.injEq run
    have : prevMs.val < rawMs.val := later
    dsimp only
    split at rawVal <;> split at prevVal <;> split <;> omega
  · rw [ite_eq_right later] at run
    have notLater : ¬ prevMs.val < rawMs.val := later
    by_cases same : rawMs = prevMs
    · rw [ite_eq_left same] at run
      by_cases back : raw < prev
      · rw [ite_eq_left back] at run
        obtain rfl := Eq.mp ok.injEq run
        have : raw.val < prev.val := back
        dsimp only
        split <;> omega
      · rw [ite_eq_right back] at run
        obtain rfl := Eq.mp ok.injEq run
        have : ¬ raw.val < prev.val := back
        dsimp only
        split <;> omega
    · rw [ite_eq_right same, floorRun, Std.bind_ok] at run
      have earlier : rawMs.val < prevMs.val := by
        have : rawMs.val ≠ prevMs.val := fun h => same (UScalar.eq_of_val_eq h)
        omega
      by_cases below : floor < prev
      · rw [ite_eq_left below] at run
        obtain rfl := Eq.mp ok.injEq run
        dsimp only
        split at rawVal <;> split at prevVal <;> split <;> omega
      · rw [ite_eq_right below] at run
        obtain rfl := Eq.mp ok.injEq run
        have : ¬ floor.val < prev.val := below
        dsimp only
        split at rawVal <;> split at prevVal <;> split at floorVal <;> split <;> omega

/-- The time `poll_at` and `poll_delay` count from: the caller's, or the stack's clock when the
caller's is negative or in an earlier millisecond. -/
theorem effective_micros_spec (last_now_ms : U64) (raw : I64) :
    ∃ base, facade.effective_micros last_now_ms raw = ok base ∧
      base.val = if raw.val < 0 ∨ raw.val / 1000 < last_now_ms.val then instantMicros last_now_ms
        else raw.val := by
  obtain ⟨ms, run, value⟩ := CoreClock.micros_to_ms_spec raw
  obtain ⟨floor, floorRun, floorValue⟩ := ms_to_micros_spec last_now_ms
  unfold facade.effective_micros
  rw [run, Std.bind_ok]
  by_cases neg : raw.val < 0
  · have : raw < 0#i64 := neg
    exact ⟨floor, by simp [this, floorRun], by simp [neg, floorValue]⟩
  · have notNeg : ¬ raw < 0#i64 := neg
    by_cases behind : ms < last_now_ms
    · have : ms.val < last_now_ms.val := behind
      exact ⟨floor, by simp [behind, floorRun], by rw [ite_eq_left (Or.inr (by omega)), floorValue]⟩
    · have : ¬ ms.val < last_now_ms.val := behind
      exact ⟨raw, by simp [behind, notNeg], by rw [ite_eq_right (by omega)]⟩

/-- The instant of the next deadline, not before `base`; none without a deadline. -/
theorem poll_at_micros_spec (base : I64) (next_ms : Option U64) :
    ∃ wake, facade.poll_at_micros base next_ms = ok wake ∧
      wake.map (·.val) = next_ms.map fun ms => max base.val (instantMicros ms) := by
  unfold facade.poll_at_micros
  cases next_ms with
  | none => exact ⟨none, rfl, rfl⟩
  | some ms =>
    obtain ⟨w, run, value⟩ := ms_to_micros_spec ms
    simp only [run, Std.bind_ok, Option.map_some]
    by_cases lt : w < base
    · have : w.val < base.val := lt
      exact ⟨some base, by simp [lt], by simp only [Option.map_some, Option.some.injEq]; omega⟩
    · have : ¬ w.val < base.val := lt
      exact ⟨some w, by simp [lt], by simp only [Option.map_some, Option.some.injEq]; omega⟩

/-- Without a deadline there is no instant. -/
theorem poll_at_micros_none (base : I64) : facade.poll_at_micros base none = ok none := by
  obtain ⟨wake, run, value⟩ := poll_at_micros_spec base none
  rw [run]
  simpa using value

/-- The time from `base` to `wake`, 0 when `wake` is not later, over the whole range of `I64`. -/
theorem poll_delay_micros_spec (base wake : I64) :
    ∃ d, facade.poll_delay_micros base wake = ok d ∧ d.val = (wake.val - base.val).toNat := by
  unfold facade.poll_delay_micros
  by_cases le : wake ≤ base
  · have : wake.val ≤ base.val := le
    exact ⟨0#u64, by simp [le], by have : (0#u64 : U64).val = 0 := rfl; omega⟩
  · have later : base.val < wake.val := by have : ¬ wake.val ≤ base.val := le; omega
    simp only [le, ↓reduceIte]
    by_cases side : (base ≥ 0#i64 || wake < 0#i64) = true
    · rw [ite_eq_left side]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at side
      have fits : wake.val - base.val ≤ I64.max := by
        rcases side with h | h
        · have : 0 ≤ base.val := h; scalar_tac
        · have : wake.val < 0 := h; scalar_tac
      obtain ⟨d, run, value⟩ := ok_of_spec
        (I64.sub_spec (x := wake) (y := base) (by scalar_tac) fits)
      have castD : ((IScalar.hcast .U64 d).val : Int) = d.val := by
        rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]; omega
      exact ⟨IScalar.hcast .U64 d, by simp [run], by omega⟩
    · rw [ite_eq_right side]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at side
      have baseNeg : base.val < 0 := by have : ¬ 0 ≤ base.val := side.1; omega
      have wakeNonneg : 0 ≤ wake.val := by have : ¬ wake.val < 0 := side.2; omega
      obtain ⟨i, iRun, iVal⟩ := ok_of_spec
        (I64.sub_spec (x := (-1)#i64) (y := base) (by scalar_tac) (by scalar_tac))
      have minusOne : ((-1)#i64 : I64).val = -1 := rfl
      rw [minusOne] at iVal
      have castI : ((IScalar.hcast .U64 i).val : Int) = i.val := by
        rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]; omega
      have castW : ((IScalar.hcast .U64 wake).val : Int) = wake.val := by
        rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt wakeNonneg (by scalar_tac)]; omega
      obtain ⟨a, aRun, aVal⟩ := ok_of_spec
        (U64.add_spec (x := IScalar.hcast .U64 wake) (y := IScalar.hcast .U64 i) (by scalar_tac))
      have one : (1#u64 : U64).val = 1 := rfl
      obtain ⟨b, bRun, bVal⟩ := ok_of_spec (U64.add_spec (x := a) (y := 1#u64) (by scalar_tac))
      exact ⟨b, by simp [iRun, lift, aRun, bRun], by omega⟩

end StackGlue.Poll
