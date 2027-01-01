module

public import FictionetStack.Groups.facade_clamp
public import FictionetStack.Groups.facade_effective
public import FictionetStack.Groups.facade_later
public import FictionetStack.Groups.facade_poll_at
public import Millis
import Library
import all FictionetStack.Groups.facade_clamp
import all FictionetStack.Groups.facade_effective
import all FictionetStack.Groups.facade_later
import all FictionetStack.Groups.facade_poll_at

@[expose] public section

/-! # The clock conversions of the facade

A program's times count microseconds; the stack counts whole milliseconds. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A time in milliseconds as microseconds, at most the last moment of the clock. -/
def instantMicros (ms : U64) : Nat := min (ms.val * 1000) U64.max

theorem later_spec (a b : Time) :
    ∃ t, facade.later a b = ok t ∧ t.micros.val = max a.micros.val b.micros.val := by
  unfold facade.later
  simp only [Machines.as_micros_eq, bind_ok]
  split
  · exact ⟨a, rfl, by scalar_tac⟩
  · exact ⟨b, rfl, by scalar_tac⟩

/-- `facade.clamp` never sets either clock back, and gives the later of the two times when the
earlier one is in step with the millisecond clock. -/
theorem clamp_spec (prev : Time) (last : U64) (raw : Time) :
    ∃ clamped, facade.clamp prev last raw = ok clamped ∧
      clamped.ms.val = max last.val (raw.micros.val / 1000) ∧
      clamped.ms_advanced = decide (last.val < raw.micros.val / 1000) ∧
      (clamped.ms_advanced = false → prev.micros.val ≤ clamped.at.micros.val) ∧
      (prev.micros.val / 1000 = last.val →
        clamped.at.micros.val = max prev.micros.val raw.micros.val ∧
        clamped.at.micros.val / 1000 = clamped.ms.val) := by
  obtain ⟨ms, read, value⟩ := Machines.as_millis_spec raw
  unfold facade.clamp
  rw [read, bind_ok]
  split
  · exact ⟨_, rfl, by scalar_tac, by simp; scalar_tac, by simp, fun _ => by scalar_tac⟩
  · split
    · obtain ⟨t, run, later⟩ := later_spec prev raw
      exact ⟨_, by rw [run, bind_ok], by scalar_tac, by simp; scalar_tac, fun _ => by scalar_tac,
        fun _ => by scalar_tac⟩
    · obtain ⟨floor, made, start⟩ := Machines.from_millis_spec last
      obtain ⟨t, run, later⟩ := later_spec prev floor
      exact ⟨_, by rw [made, bind_ok, run, bind_ok], by scalar_tac, by simp; scalar_tac,
        fun _ => by scalar_tac, fun _ => by scalar_tac⟩

/-- From a time in step with the millisecond clock, `facade.clamp` gives the later of the two times, in step again. -/
theorem clamp_in_step {prev raw : Time} {last : U64} {clamped : facade.ClampedTime}
    (clamp : facade.clamp prev last raw = ok clamped) (read : Time.as_millis prev = ok last) :
    clamped.at.micros.val = max prev.micros.val raw.micros.val ∧ Time.as_millis clamped.at = ok clamped.ms := by
  obtain ⟨_, again, before⟩ := Machines.as_millis_spec prev
  cases Library.ok_inj (again.symm.trans read)
  obtain ⟨_, ran, -, -, -, inStep⟩ := clamp_spec prev last raw
  cases Library.ok_inj (ran.symm.trans clamp)
  obtain ⟨ms, now, after⟩ := Machines.as_millis_spec clamped.at
  have ⟨later, whole⟩ := inStep before.symm
  exact ⟨later, now.trans (congrArg ok (UScalar.eq_of_val_eq (after.trans whole)))⟩

/-- The time `poll_at` and `poll_delay` count from: the caller's, or the stack's clock when the
caller's is in an earlier millisecond. -/
theorem effective_spec (last : U64) (raw : Time) :
    ∃ base, facade.effective last raw = ok base ∧
      base.micros.val = if raw.micros.val / 1000 < last.val then instantMicros last
        else raw.micros.val := by
  obtain ⟨ms, read, value⟩ := Machines.as_millis_spec raw
  obtain ⟨floor, made, start⟩ := Machines.from_millis_spec last
  unfold facade.effective
  rw [read, bind_ok]
  by_cases early : ms < last
  · exact ⟨floor, by rw [ite_eq_left early, made], by rw [ite_eq_left (by scalar_tac), start, instantMicros]⟩
  · exact ⟨raw, by rw [ite_eq_right early], by rw [ite_eq_right (by scalar_tac)]⟩

/-- The moment of the next deadline, not before `base`; none without a deadline. -/
theorem poll_at_spec (base : Time) (next : Option U64) :
    ∃ wake, facade.poll_at base next = ok wake ∧
      wake.map (·.micros.val) = next.map fun ms => max base.micros.val (instantMicros ms) := by
  cases next with
  | none => exact ⟨none, rfl, rfl⟩
  | some ms =>
    obtain ⟨at_, made, start⟩ := Machines.from_millis_spec ms
    obtain ⟨t, run, later⟩ := later_spec base at_
    exact ⟨some t, by simp only [facade.poll_at, made, run, bind_ok],
      by rw [Option.map_some, Option.map_some, later, start, instantMicros]⟩

end StackGlue.Poll
