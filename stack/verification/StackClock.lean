import FictionetStack.Groups.Stack_clamped_now
import FictionetStack.Groups.tx_Stack_ip_head_waits_on_link

/-! # Single-point monotonic clock clamp in `fictionet-stack`

Proves that `Stack`'s millisecond clock entry points (`clamped_now`,
`advance_clock`, `next_poll_ms`, and `poll_delay_ms`) never panic (`= ok`),
enforce the monotonic watermark `max(raw_now_ms, self.last_now)` matching
`core/verification/RfcRefines.lean`'s `clock`, change nothing on backwards or
equal timestamps but the IP host's path-MTU clock (`Host.path_mtu_clock`,
which `advance_clock` runs at every call), and compute poll deadlines and
delays safely with saturating arithmetic.

`Stack` is generic in its memory (`A: IpMemory`, `L: LinkMemory`); the
statements hold for every memory, through the section's variables. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace StackClock

variable {A L A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe LA LN LO LN6 LR6 LD6 LOw LOU : Type}
  (ipM : fictionet_layer_ip.memory.Memory A A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
  (linkM : fictionet_layer_link.memory.Memory L LA LN LO LN6 LR6 LD6 LOw LOU)

local notation "StackT" =>
  Stack A L A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe LA LN LO LN6 LR6 LD6 LOw LOU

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
theorem clamped_now_eq (s : StackT) (raw : U64) :
    Stack.clamped_now ipM linkM s raw = ok (maxU64 raw s.last_now) := by
  unfold Stack.clamped_now maxU64
  by_cases h : raw < s.last_now <;> simp [h]

/-- `Stack.clamped_now` never returns a timestamp earlier than `s.last_now` or `raw`. -/
theorem clamped_now_bounds (s : StackT) (raw : U64) :
    ∃ now, Stack.clamped_now ipM linkM s raw = ok now ∧
      s.last_now.val ≤ now.val ∧ raw.val ≤ now.val :=
  ⟨maxU64 raw s.last_now, clamped_now_eq ipM linkM s raw,
    maxU64_ge_right raw s.last_now, maxU64_ge_left raw s.last_now⟩

private theorem ok_of_spec' {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The IP host's path-MTU clock always succeeds. -/
theorem path_mtu_clock_ok
    (h : fictionet_layer_ip.Host A A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) :
    ∃ h', fictionet_layer_ip.Host.path_mtu_clock ipM h now = ok h' := by
  obtain ⟨c, hc⟩ : ∃ c, fictionet_core.layer.call_time now = ok c := by
    unfold fictionet_core.layer.call_time
    split
    · exact ⟨_, rfl⟩
    · have h1 : (1#u64).val ≤ core.num.U64.MAX.val := by
        have : core.num.U64.MAX.val = U64.max := by simp [U64.max, U64.numBits]; rfl
        rw [this]; simp [U64.max, U64.numBits]
      obtain ⟨z, hz, -⟩ := ok_of_spec' (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) h1)
      exact ⟨z, hz⟩
  rcases hl : h.learned_pmtu with ⟨b, b1⟩
  unfold fictionet_layer_ip.Host.path_mtu_clock fictionet_layer_ip.Host.tick
  rw [hl]
  by_cases hb : (b || b1) = true
  · have hb' : b = true ∨ b1 = true := by simpa using hb
    by_cases hg : c > h.now
    · have hg' : h.now.val < c.val := hg
      simp [hb', hc, hg']
    · have hg' : ¬ h.now.val < c.val := hg
      simp [hb', hc, hg']
  · have hb' : ¬ (b = true ∨ b1 = true) := by simpa using hb
    simp [hb']

/-- `Stack.advance_clock` always succeeds, updates `last_now` to
    `max(raw_now_ms, s.last_now)`, never regresses the clock, and changes
    nothing else but the IP host's path-MTU clock, run at that time. -/
theorem advance_clock_spec (s : StackT) (raw : U64) :
    ∃ h, fictionet_layer_ip.Host.path_mtu_clock ipM s.ip.host (maxU64 raw s.last_now) = ok h ∧
    Stack.advance_clock ipM linkM s raw =
      ok (maxU64 raw s.last_now,
        { s with last_now := maxU64 raw s.last_now, ip := { s.ip with host := h } }) := by
  obtain ⟨h, hh⟩ := path_mtu_clock_ok ipM s.ip.host (maxU64 raw s.last_now)
  refine ⟨h, hh, ?_⟩
  unfold Stack.advance_clock
  rw [clamped_now_eq]
  simp only [Std.bind_tc_ok, Std.bind_ok, hh]

/-- Calling `Stack.advance_clock` with a timestamp `raw ≤ s.last_now`
    returns `s.last_now` and leaves `s` unchanged but for the IP host's
    path-MTU clock, run at `s.last_now`. -/
theorem advance_clock_backwards (s : StackT) (raw : U64) (h : raw.val ≤ s.last_now.val) :
    ∃ host, fictionet_layer_ip.Host.path_mtu_clock ipM s.ip.host s.last_now = ok host ∧
    Stack.advance_clock ipM linkM s raw = ok (s.last_now, { s with ip := { s.ip with host := host } }) := by
  obtain ⟨host, hh, hadv⟩ := advance_clock_spec ipM linkM s raw
  rw [maxU64_eq_right_of_le raw s.last_now h] at hh hadv
  exact ⟨host, hh, hadv⟩

/-- Calling `Stack.advance_clock` twice with any timestamps never regresses `last_now`. -/
theorem advance_clock_monotone (s : StackT) (r1 r2 : U64) :
    ∃ n1 s1 n2 s2,
      Stack.advance_clock ipM linkM s r1 = ok (n1, s1) ∧
      Stack.advance_clock ipM linkM s1 r2 = ok (n2, s2) ∧
      s.last_now.val ≤ n1.val ∧ n1.val ≤ n2.val ∧
      s1.last_now = n1 ∧ s2.last_now = n2 := by
  obtain ⟨h1, _, hadv1⟩ := advance_clock_spec ipM linkM s r1
  obtain ⟨h2, _, hadv2⟩ := advance_clock_spec ipM linkM
    { s with last_now := maxU64 r1 s.last_now, ip := { s.ip with host := h1 } } r2
  exact ⟨_, _, _, _, hadv1, hadv2,
    maxU64_ge_right r1 s.last_now, maxU64_ge_right r2 (maxU64 r1 s.last_now), rfl, rfl⟩

/-- Whenever `Stack.lower_wake s` succeeds, `Stack.next_poll_ms` never panics
    for any `raw_now_ms` (including backwards timestamps) and any `transport_wake`,
    and any returned deadline is at least `max(raw_now_ms, s.last_now)`. -/
theorem next_poll_ms_spec (s : StackT) (raw transport_wake lower : U64)
    (hlower : Stack.lower_wake ipM linkM s = ok lower) :
    ∃ res, Stack.next_poll_ms ipM linkM s raw transport_wake = ok res ∧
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
theorem poll_delay_ms_total (s : StackT) (raw transport_wake lower : U64)
    (hlower : Stack.lower_wake ipM linkM s = ok lower) :
    ∃ delay, Stack.poll_delay_ms ipM linkM s raw transport_wake = ok delay := by
  obtain ⟨res, hnext, _⟩ := next_poll_ms_spec ipM linkM s raw transport_wake lower hlower
  unfold Stack.poll_delay_ms
  simp only [clamped_now_eq, hnext, Std.bind_tc_ok, Std.bind_ok]
  cases res with
  | none => exact ⟨none, rfl⟩
  | some deadline =>
    exact ⟨some (core.num.U64.saturating_sub deadline (maxU64 raw s.last_now)), by
      simp only [lift, Std.bind_tc_ok, Std.bind_ok]⟩

end StackClock
