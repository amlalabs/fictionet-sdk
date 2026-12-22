import FictionetStack.Groups.time_Duration_from_secs
import FictionetStack.Groups.time_mul_i64
import Library
import FictionetStack.Groups.time_Instant_from_millis
import FictionetStack.Groups.time_Instant_from_secs
import FictionetStack.Groups.time_Duration_from_millis

/-! # The time constructors answer for every argument

Each gives the nearest value its type holds: a count of microseconds past the
end is held at the end. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackTime

theorem mul_u64_eq (a b : U64) :
    ∃ p, time.mul_u64 a b = ok p ∧ p.val = min (a.val * b.val) U64.max := by
  unfold time.mul_u64
  have product (fits : a.val * b.val ≤ U64.max) :
      ∃ p, a * b = ok p ∧ p.val = min (a.val * b.val) U64.max := by
    obtain ⟨p, run, value⟩ := Library.ok_of_spec (U64.mul_spec (x := a) (y := b) fits)
    exact ⟨p, run, by rw [value]; omega⟩
  by_cases zero : b = 0#u64
  · subst zero
    simpa using product (by rw [show (0#u64 : U64).val = 0 from rfl]; omega)
  · have above : 0 < b.val := by scalar_tac
    obtain ⟨most, run, value⟩ := Library.ok_of_spec
      (U64.div_spec core.num.U64.MAX (y := b) (by omega))
    have top : core.num.U64.MAX.val = U64.max := by
      simp [core.num.U64.MAX, U64.rMax, U64.max, U64.numBits]
    rw [top] at value
    simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, ↓reduceIte, run, Std.bind_ok]
    by_cases past : a > most
    · refine ⟨core.num.U64.MAX, by simp only [past, ↓reduceIte], ?_⟩
      have more : U64.max / b.val < a.val := by rw [← value]; exact past
      have := (Nat.div_lt_iff_lt_mul above).mp more
      omega
    · have less : a.val ≤ U64.max / b.val := by rw [← value]; exact Nat.le_of_not_lt past
      simp only [past, ↓reduceIte]
      exact product ((Nat.le_div_iff_mul_le above).mp less)

theorem mul_i64_eq (a b : I64) (above : 0 < b.val) :
    ∃ p, time.mul_i64 a b = ok p ∧ p.val = max I64.min (min (a.val * b.val) I64.max) := by
  unfold time.mul_i64
  have checked := I64.checked_mul_bv_spec a b
  simp only [lift, Std.bind_ok]
  cases made : I64.checked_mul a b with
  | some p =>
    rw [show core.num.checked_mul_IScalar a b = some p from made] at checked
    refine ⟨p, rfl, ?_⟩
    have : p.val = a.val * b.val := by simp_all
    have : I64.min ≤ p.val ∧ p.val ≤ I64.max := by scalar_tac
    omega
  | none =>
    rw [show core.num.checked_mul_IScalar a b = none from made] at checked
    have outside : ¬ (I64.min ≤ a.val * b.val ∧ a.val * b.val ≤ I64.max) := by simp_all
    have positive : ¬ b < 0#i64 := by scalar_tac
    by_cases below : a < 0#i64
    · have negative : a.val < 0 := by scalar_tac
      have : a.val * b.val < 0 := Int.mul_neg_of_neg_of_pos negative above
      refine ⟨core.num.I64.MIN, by simp [below, positive], ?_⟩
      have : core.num.I64.MIN.val = I64.min := by
        simp [core.num.I64.MIN, I64.rMin, I64.min, I64.numBits]
      scalar_tac
    · have negative : 0 ≤ a.val := by scalar_tac
      have : 0 ≤ a.val * b.val := Int.mul_nonneg negative above.le
      refine ⟨core.num.I64.MAX, by simp [below, positive], ?_⟩
      have : core.num.I64.MAX.val = I64.max := by
        simp [core.num.I64.MAX, I64.rMax, I64.max, I64.numBits]
      scalar_tac

theorem duration_from_millis (millis : U64) :
    ∃ span, time.Duration.from_millis millis = ok span ∧
      span.micros.val = min (millis.val * 1000) U64.max := by
  obtain ⟨p, run, value⟩ := mul_u64_eq millis 1000#u64
  exact ⟨⟨p⟩, by simp only [time.Duration.from_millis, run, Std.bind_ok], value⟩

theorem duration_from_secs (secs : U64) :
    ∃ span, time.Duration.from_secs secs = ok span ∧
      span.micros.val = min (secs.val * 1000000) U64.max := by
  obtain ⟨p, run, value⟩ := mul_u64_eq secs 1000000#u64
  exact ⟨⟨p⟩, by simp only [time.Duration.from_secs, run, Std.bind_ok], value⟩

theorem instant_from_millis (millis : I64) :
    ∃ moment, time.Instant.from_millis millis = ok moment ∧
      moment.micros.val = max I64.min (min (millis.val * 1000) I64.max) := by
  obtain ⟨p, run, value⟩ := mul_i64_eq millis 1000#i64 (by decide)
  exact ⟨⟨p⟩, by simp only [time.Instant.from_millis, run, Std.bind_ok], value⟩

theorem instant_from_secs (secs : I64) :
    ∃ moment, time.Instant.from_secs secs = ok moment ∧
      moment.micros.val = max I64.min (min (secs.val * 1000000) I64.max) := by
  obtain ⟨p, run, value⟩ := mul_i64_eq secs 1000000#i64 (by decide)
  exact ⟨⟨p⟩, by simp only [time.Instant.from_secs, run, Std.bind_ok], value⟩

/-- Milliseconds whose microseconds the type holds are kept whole. -/
theorem duration_from_millis_whole {millis : U64} (fits : millis.val * 1000 ≤ U64.max) :
    ∃ span, time.Duration.from_millis millis = ok span ∧ span.micros.val = millis.val * 1000 := by
  obtain ⟨span, run, value⟩ := duration_from_millis millis
  exact ⟨span, run, by omega⟩

#print axioms duration_from_millis
#print axioms duration_from_secs
#print axioms instant_from_millis
#print axioms instant_from_secs

end StackTime
