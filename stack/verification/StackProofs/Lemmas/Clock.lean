import FictionetStack
import CallTime
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.AdvanceClock
import StackProofs.Effect.Stack.NextPollMs
import StackProofs.Effect.Stack.PollDelayMs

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

namespace StackClock

variable {R MB : Usize}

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
theorem clamped_now_eq (s : Stack R MB) (raw : U64) :
    Stack.clamped_now s raw = ok (maxU64 raw s.last_now) := by
  rw [StackEffect.clamped_now_eq]
  unfold maxU64
  by_cases h : raw < s.last_now <;> simp [h]

/-- `Stack.clamped_now` never returns a timestamp earlier than `s.last_now` or `raw`. -/
theorem clamped_now_bounds (s : Stack R MB) (raw : U64) :
    ∃ now, Stack.clamped_now s raw = ok now ∧
      s.last_now.val ≤ now.val ∧ raw.val ≤ now.val :=
  ⟨maxU64 raw s.last_now, clamped_now_eq s raw,
    maxU64_ge_right raw s.last_now, maxU64_ge_left raw s.last_now⟩

/-- `Stack.advance_clock` always succeeds, updates `last_now` to
    `max(raw_now_ms, s.last_now)`, and ticks `s.ip.host.now` whenever
    either IPv4 or IPv6 has a learned path MTU (leaving `s.ip` untouched
    when neither has learned a path MTU). -/
theorem advance_clock_spec (s : Stack R MB) (raw : U64) :
    ∃ h1,
      Stack.advance_clock s raw =
        ok (maxU64 raw s.last_now,
            { s with last_now := maxU64 raw s.last_now, ip := { s.ip with host := h1 } }) ∧
      h1 = { s.ip.host with now := h1.now } ∧
      (s.ip.host.has_pmtu4 = false → s.ip.host.has_pmtu6 = false → h1 = s.ip.host) ∧
      ((s.ip.host.has_pmtu4 || s.ip.host.has_pmtu6) = true →
        h1.now.val = max (min (maxU64 raw s.last_now).val (U64.max - 1)) s.ip.host.now.val) := by
  rw [StackEffect.advance_clock_eq]
  rw [clamped_now_eq, Std.bind_ok]
  set now := maxU64 raw s.last_now
  unfold fictionet_layer_ip.Host.path_mtu_clock
  cases hp : (s.ip.host.has_pmtu4 || s.ip.host.has_pmtu6) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    exact ⟨s.ip.host, rfl, rfl, fun _ _ => rfl, fun h => by cases h⟩
  | true =>
    simp only [↓reduceIte]
    unfold fictionet_layer_ip.Host.tick
    rw [Machines.call_time_eq now, Std.bind_ok]
    have hc_val : (Machines.callNow now).val = min now.val (U64.max - 1) :=
      Machines.callNow_val now
    by_cases hgt : Machines.callNow now > s.ip.host.now
    · have hgtv : s.ip.host.now.val < (Machines.callNow now).val := hgt
      simp only [hgt, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
      refine ⟨{ s.ip.host with now := Machines.callNow now }, rfl, rfl,
        fun h4 h6 => by simp [h4, h6] at hp,
        fun _ => by change (Machines.callNow now).val = _; rw [hc_val]; omega⟩
    · have hlev : (Machines.callNow now).val ≤ s.ip.host.now.val := by
        have : ¬ (s.ip.host.now.val < (Machines.callNow now).val) := hgt; omega
      simp only [hgt, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
      refine ⟨s.ip.host, rfl, rfl,
        fun h4 h6 => by simp [h4, h6] at hp,
        fun _ => by rw [← hc_val]; omega⟩

/-- Calling `Stack.advance_clock` with a timestamp `raw ≤ s.last_now` when
    neither path MTU cache is active leaves `s` unchanged and returns `s.last_now`. -/
theorem advance_clock_backwards (s : Stack R MB) (raw : U64) (h : raw.val ≤ s.last_now.val)
    (h4 : s.ip.host.has_pmtu4 = false) (h6 : s.ip.host.has_pmtu6 = false) :
    Stack.advance_clock s raw = ok (s.last_now, s) := by
  obtain ⟨h1, hrun, _, hidle, _⟩ := advance_clock_spec s raw
  rw [hidle h4 h6, maxU64_eq_right_of_le raw s.last_now h] at hrun
  exact hrun

/-- Calling `Stack.advance_clock` twice with any timestamps never regresses `last_now`. -/
theorem advance_clock_monotone (s : Stack R MB) (r1 r2 : U64) :
    ∃ n1 s1 n2 s2,
      Stack.advance_clock s r1 = ok (n1, s1) ∧
      Stack.advance_clock s1 r2 = ok (n2, s2) ∧
      s.last_now.val ≤ n1.val ∧ n1.val ≤ n2.val ∧
      s1.last_now = n1 ∧ s2.last_now = n2 := by
  obtain ⟨h1, hr1, _, _, _⟩ := advance_clock_spec s r1
  set s1 : Stack R MB := { s with last_now := maxU64 r1 s.last_now, ip := { s.ip with host := h1 } }
  obtain ⟨h2, hr2, _, _, _⟩ := advance_clock_spec s1 r2
  set s2 : Stack R MB := { s1 with last_now := maxU64 r2 s1.last_now, ip := { s1.ip with host := h2 } }
  exact ⟨maxU64 r1 s.last_now, s1, maxU64 r2 s1.last_now, s2, hr1, hr2,
    maxU64_ge_right r1 s.last_now, maxU64_ge_right r2 s1.last_now, rfl, rfl⟩

/-- Whenever `Stack.lower_wake s` succeeds, `Stack.next_poll_ms` never panics
    for any `raw_now_ms` (including backwards timestamps) and any `transport_wake`,
    and any returned deadline is at least `max(raw_now_ms, s.last_now)`. -/
theorem next_poll_ms_spec (s : Stack R MB) (raw transport_wake lower : U64)
    (hlower : Stack.lower_wake s = ok lower) :
    ∃ res, Stack.next_poll_ms s raw transport_wake = ok res ∧
      ∀ deadline, res = some deadline →
        (maxU64 raw s.last_now).val ≤ deadline.val := by
  rw [StackEffect.next_poll_ms_eq]
  simp only [clamped_now_eq, hlower, Std.bind_ok]
  set now := maxU64 raw s.last_now
  set earliest := if lower < transport_wake then lower else transport_wake
  have hearliest :
      (if lower < transport_wake then ok lower else ok transport_wake) = ok earliest := by
    by_cases h : lower < transport_wake <;> simp [earliest, h]
  simp only [hearliest, Std.bind_ok]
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
theorem poll_delay_ms_total (s : Stack R MB) (raw transport_wake lower : U64)
    (hlower : Stack.lower_wake s = ok lower) :
    ∃ delay, Stack.poll_delay_ms s raw transport_wake = ok delay := by
  obtain ⟨res, hnext, _⟩ := next_poll_ms_spec s raw transport_wake lower hlower
  rw [StackEffect.poll_delay_ms_eq]
  simp only [clamped_now_eq, hnext, Std.bind_ok]
  cases res with
  | none => exact ⟨none, rfl⟩
  | some deadline =>
    exact ⟨some (core.num.U64.saturating_sub deadline (maxU64 raw s.last_now)), by
      simp only [lift, Std.bind_ok]⟩

end StackClock
