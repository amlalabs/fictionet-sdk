import FictionetStack

/-! # Single-point monotonic clock clamp in `fictionet-stack`

Proves that `Stack`'s millisecond clock entry points (`clamped_now`,
`advance_clock`, `next_poll_ms`, and `poll_delay_ms`) never panic (`= ok`),
enforce the monotonic watermark `max(raw_now_ms, self.last_now)` matching
`base/core/verification/RfcRefines.lean`'s `clock`, are idempotent on backwards or
equal timestamps, and compute poll deadlines and delays safely with saturating
arithmetic. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace StackClock

/-- Maximum of two unsigned 64-bit millisecond timestamps. -/
def maxU64 (a b : U64) : U64 :=
  if a < b then b else a

private theorem maxU64_ge_right (a b : U64) : b.val ≤ (maxU64 a b).val := by
  unfold maxU64
  by_cases h : a < b
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hnot : ¬ (a.val < b.val) := h
    omega

private theorem maxU64_ge_left (a b : U64) : a.val ≤ (maxU64 a b).val := by
  unfold maxU64
  by_cases h : a < b
  · simp only [h, ↓reduceIte]
    have hlt : a.val < b.val := h
    omega
  · simp [h]

private theorem maxU64_eq_right_of_le (a b : U64) (h : a.val ≤ b.val) :
    maxU64 a b = b := by
  unfold maxU64
  by_cases hlt : a < b
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hnot : ¬ (a.val < b.val) := hlt
    exact UScalar.eq_of_val_eq (by omega)

/-- `Stack.clamped_now` always succeeds and returns `max(raw_now_ms, s.last_now)`. -/
theorem clamped_now_eq (s : Stack) (raw : U64) :
    Stack.clamped_now s raw = ok (maxU64 raw s.last_now) := by
  unfold Stack.clamped_now maxU64
  by_cases h : raw < s.last_now <;> simp [h]

/-- `Stack.clamped_now` never returns a timestamp earlier than `s.last_now` or `raw`. -/
theorem clamped_now_bounds (s : Stack) (raw : U64) :
    ∃ now, Stack.clamped_now s raw = ok now ∧
      s.last_now.val ≤ now.val ∧ raw.val ≤ now.val :=
  ⟨maxU64 raw s.last_now, clamped_now_eq s raw,
    maxU64_ge_right raw s.last_now, maxU64_ge_left raw s.last_now⟩

/-- `Stack.advance_clock` always succeeds, updates `last_now` to
    `max(raw_now_ms, s.last_now)`, and never regresses the clock. -/
theorem advance_clock_spec (s : Stack) (raw : U64) :
    Stack.advance_clock s raw =
      ok (maxU64 raw s.last_now, { s with last_now := maxU64 raw s.last_now }) := by
  unfold Stack.advance_clock
  rw [clamped_now_eq]
  simp only [Std.bind_tc_ok, Std.bind_ok]

/-- Calling `Stack.advance_clock` with a timestamp `raw ≤ s.last_now` leaves
    `s` unchanged and returns `s.last_now`. -/
theorem advance_clock_backwards (s : Stack) (raw : U64) (h : raw.val ≤ s.last_now.val) :
    Stack.advance_clock s raw = ok (s.last_now, s) := by
  rw [advance_clock_spec, maxU64_eq_right_of_le raw s.last_now h]

/-- Calling `Stack.advance_clock` twice with any timestamps never regresses `last_now`. -/
theorem advance_clock_monotone (s : Stack) (r1 r2 : U64) :
    ∃ n1 s1 n2 s2,
      Stack.advance_clock s r1 = ok (n1, s1) ∧
      Stack.advance_clock s1 r2 = ok (n2, s2) ∧
      s.last_now.val ≤ n1.val ∧ n1.val ≤ n2.val ∧
      s1.last_now = n1 ∧ s2.last_now = n2 :=
  ⟨maxU64 r1 s.last_now, { s with last_now := maxU64 r1 s.last_now },
    maxU64 r2 (maxU64 r1 s.last_now),
    { s with last_now := maxU64 r2 (maxU64 r1 s.last_now) },
    advance_clock_spec s r1, advance_clock_spec _ r2,
    maxU64_ge_right r1 s.last_now, maxU64_ge_right r2 (maxU64 r1 s.last_now),
    rfl, rfl⟩

/-- Whenever `Stack.lower_wake s` succeeds, `Stack.next_poll_ms` never panics
    for any `raw_now_ms` (including backwards timestamps) and any `transport_wake`,
    and any returned deadline is at least `max(raw_now_ms, s.last_now)`. -/
theorem next_poll_ms_spec (s : Stack) (raw transport_wake lower : U64)
    (hlower : Stack.lower_wake s = ok lower) :
    ∃ res, Stack.next_poll_ms s raw transport_wake = ok res ∧
      ∀ deadline, res = some deadline →
        (maxU64 raw s.last_now).val ≤ deadline.val := by
  unfold Stack.next_poll_ms
  simp only [clamped_now_eq, hlower, Std.bind_tc_ok, Std.bind_ok]
  set now := maxU64 raw s.last_now
  set earliest := if lower < transport_wake then lower else transport_wake
  have hearliest :
      (if lower < transport_wake then ok lower else ok transport_wake) = ok earliest := by
    by_cases h : lower < transport_wake <;> simp [earliest, h]
  simp only [hearliest, Std.bind_tc_ok, Std.bind_ok]
  by_cases hmax : earliest = core.num.U64.MAX
  · refine ⟨none, by simp [hmax], ?_⟩
    intro deadline hnone
    cases hnone
  · by_cases hlt : earliest < now
    · refine ⟨some now, by simp [hmax, hlt], ?_⟩
      intro deadline hsome
      cases hsome
      exact Nat.le_refl _
    · refine ⟨some earliest, by simp [hmax, hlt], ?_⟩
      intro deadline hsome
      cases hsome
      have hnot : ¬ (earliest.val < now.val) := hlt
      omega

/-- Whenever `Stack.lower_wake s` succeeds, `Stack.poll_delay_ms` never panics
    for any `raw_now_ms` (including backwards timestamps) and any `transport_wake`. -/
theorem poll_delay_ms_total (s : Stack) (raw transport_wake lower : U64)
    (hlower : Stack.lower_wake s = ok lower) :
    ∃ delay, Stack.poll_delay_ms s raw transport_wake = ok delay := by
  obtain ⟨res, hnext, _⟩ := next_poll_ms_spec s raw transport_wake lower hlower
  unfold Stack.poll_delay_ms
  simp only [clamped_now_eq, hnext, Std.bind_tc_ok, Std.bind_ok]
  cases res with
  | none => exact ⟨none, rfl⟩
  | some deadline =>
    exact ⟨some (core.num.U64.saturating_sub deadline (maxU64 raw s.last_now)), by
      simp only [lift, Std.bind_tc_ok, Std.bind_ok]⟩

end StackClock
