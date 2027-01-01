module
public import FictionetCore
import Library
import all FictionetCore.Groups.Time_as_micros
import all FictionetCore.Groups.Time_as_millis
import all FictionetCore.Groups.Time_from_micros
import all FictionetCore.Groups.Time_from_millis
import all FictionetCore.Groups.Time_LAST
import all FictionetCore.Groups.Time_ZERO
@[expose] public section

/-! # A time in whole milliseconds, for the engines that count them -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

theorem as_micros_eq (t : Time) : Time.as_micros t = ok t.micros := by rfl

/-- The moment that many microseconds after the clock's zero. -/
abbrev moment (micros : U64) : Time := ⟨micros⟩

theorem from_micros_eq (micros : U64) : Time.from_micros micros = ok (moment micros) := by rfl

theorem zero_eq : Time.ZERO = ok (moment 0#u64) := by rw [Time.ZERO, from_micros_eq]

/-- `Time::as_millis` rounds down. -/
theorem as_millis_spec (t : Time) :
    ∃ ms, Time.as_millis t = ok ms ∧ ms.val = t.micros.val / 1000 := by
  obtain ⟨ms, run, value⟩ := Library.ok_of_spec (U64.div_spec t.micros (y := 1000#u64) (by simp))
  exact ⟨ms, run, by simpa using value⟩

/-- `Time::from_millis` is the last moment where the clock has no such time. -/
theorem from_millis_spec (ms : U64) :
    ∃ t, Time.from_millis ms = ok t ∧ t.micros.val = min (ms.val * 1000) U64.max := by
  have last : core.num.U64.MAX.val = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
  obtain ⟨most, run, value⟩ :=
    Library.ok_of_spec (U64.div_spec core.num.U64.MAX (y := 1000#u64) (by simp))
  rw [last] at value
  unfold Time.from_millis
  rw [run, bind_ok]
  split
  · exact ⟨⟨core.num.U64.MAX⟩, by simp [Time.LAST], by rw [last]; scalar_tac⟩
  · obtain ⟨micros, times, product⟩ :=
      Library.ok_of_spec (U64.mul_spec (x := ms) (y := 1000#u64) (by scalar_tac))
    rw [times, bind_ok]
    exact ⟨⟨micros⟩, rfl, by scalar_tac⟩

end Machines
