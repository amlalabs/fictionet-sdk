module

public import StackProofs.Effect.Facade.Clock
public import StackProofs.Effect.Stack.ClampedNow

@[expose] public section

/-! # Facade timestamp conversion and monotonic clock forwarding -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetFacade

/-- `micros_to_ms` is monotonically non-decreasing across all `i64` inputs. -/
theorem micros_to_ms_monotone (a b : I64) (hle : a.val ≤ b.val) :
    ∃ ma mb, fictionet_core.clock.micros_to_ms a = ok ma ∧ fictionet_core.clock.micros_to_ms b = ok mb ∧
      ma.val ≤ mb.val := by
  obtain ⟨ma, hma, va⟩ := CoreClock.micros_to_ms_spec a
  obtain ⟨mb, hmb, vb⟩ := CoreClock.micros_to_ms_spec b
  exact ⟨ma, mb, hma, hmb, by omega⟩

/-- Converting any non-negative microsecond instant to milliseconds and back
    never overshoots the original instant. -/
theorem ms_to_micros_roundtrip_le (raw : I64) (hnn : 0 ≤ raw.val) :
    ∃ ms back, fictionet_core.clock.micros_to_ms raw = ok ms ∧ facade.ms_to_micros ms = ok back ∧
      0 ≤ back.val ∧ back.val ≤ raw.val := by
  obtain ⟨ms, hms, hms_val⟩ := CoreClock.micros_to_ms_spec raw
  obtain ⟨back, hback, hback_val⟩ := ms_to_micros_spec ms
  unfold instantMicros at hback_val
  rw [max_instant_micros_val] at hback_val
  exact ⟨ms, back, hms, hback, by omega, by omega⟩

/-- Composing `facade.clamp_micros` with `Stack.advance_clock`: forwarding any
    microsecond timestamp into `Stack` advances `last_now` monotonically to
    `max(micros_to_ms raw, s.last_now)` without panicking. -/
theorem facade_clock_forwarding_sound {R MB : Usize} (s : Stack R MB) (prev_micros raw_micros : I64) :
    ∃ raw_ms ct next_ms s',
      fictionet_core.clock.micros_to_ms raw_micros = ok raw_ms ∧
      facade.clamp_micros prev_micros s.last_now raw_micros = ok ct ∧
      Stack.advance_clock s ct.ms = ok (next_ms, s') ∧
      next_ms = ct.ms ∧
      s'.last_now = ct.ms ∧
      s.last_now.val ≤ s'.last_now.val ∧
      raw_ms.val ≤ s'.last_now.val := by
  obtain ⟨raw_ms, hraw, raw_val, _⟩ := micros_to_ms_spec raw_micros
  obtain ⟨ct, hct, ct_val, _⟩ := clamp_micros_spec prev_micros s.last_now raw_micros
  have hge_last : s.last_now.val ≤ ct.ms.val := by omega
  have hge_raw : raw_ms.val ≤ ct.ms.val := by omega
  have hadv : ∃ h1, Stack.advance_clock s ct.ms =
      ok (ct.ms, { s with last_now := ct.ms, ip := { s.ip with host := h1 } }) := by
    rw [StackEffect.advance_clock_eq, StackEffect.clampedNow]
    have hnot : ¬ (ct.ms < s.last_now) := by
      intro hlt; have : ct.ms.val < s.last_now.val := hlt; omega
    simp only [hnot, ↓reduceIte]
    -- `advance_clock` no longer advances IP's path MTU clock: IP's host is as it was.
    exact ⟨s.ip.host, rfl⟩
  obtain ⟨h1, hadv⟩ := hadv
  exact ⟨raw_ms, ct, ct.ms, { s with last_now := ct.ms, ip := { s.ip with host := h1 } },
    hraw, hct, hadv, rfl, rfl, hge_last, hge_raw⟩

end NetFacade
