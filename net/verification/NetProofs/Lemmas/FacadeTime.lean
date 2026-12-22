module

public import FictionetStack
public import CallTime
public import Table
public import StackProofs.Effect.Stack.ClampedNow
public import StackProofs.Effect.Time.MaxInstantMicros
public import StackProofs.Effect.Time.MaxInstantMs
import all FictionetCore.Groups.clock_micros_to_ms
import all FictionetStack.Groups.facade_clamp_micros
import all FictionetStack.Groups.facade_effective_micros
import all FictionetStack.Groups.facade_ms_to_micros
import all FictionetStack.Groups.facade_poll_at_micros
import all FictionetStack.Groups.facade_poll_delay_micros

@[expose] public section

/-! # Facade timestamp conversion and monotonic clock forwarding -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace NetFacade

private theorem signed_bounds (x : I64) :
    -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 := by
  constructor <;> scalar_tac

private theorem u64_bound (x : U64) : x.val ≤ 18446744073709551615 := by
  scalar_tac

private theorem max_instant_ms_val :
    facade.MAX_INSTANT_MS.val = 9223372036854775 := by
  simp only [StackTime.max_instant_ms_eq]
  rfl

private theorem max_instant_micros_val :
    facade.MAX_INSTANT_MICROS.val = 9223372036854775000 := by
  simp only [StackTime.max_instant_micros_eq]
  rfl

private theorem iscalar_hcast_u64_val (x : I64) (hnn : 0 ≤ x.val) :
    ((IScalar.hcast .U64 x).val : Int) = x.val := by
  have h := IScalar.hcast_inBounds_spec .U64 x (by scalar_tac)
  simpa [lift] using h

private theorem uscalar_hcast_i64_val (x : U64) (hle : x.val ≤ 9223372036854775807) :
    (UScalar.hcast .I64 x).val = (x.val : Int) := by
  have h := UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
  simpa [lift] using h

/-! ## 1. Single-point monotonic clock forwarding -/

/-- `micros_to_ms` never panics and returns `0` for negative timestamps or
    `micros / 1000` for non-negative timestamps. -/
theorem micros_to_ms_spec (micros : I64) :
    ∃ ms, fictionet_core.clock.micros_to_ms micros = ok ms ∧
      (micros.val < 0 → ms = 0#u64) ∧
      (0 ≤ micros.val → ms.val = micros.val.toNat / 1000) := by
  unfold fictionet_core.clock.micros_to_ms
  split
  · rename_i hneg
    refine ⟨0#u64, rfl, fun _ => rfl, ?_⟩
    intro hnn; have : micros.val < 0 := hneg; omega
  · rename_i hnot
    have hnn : 0 ≤ micros.val := by have : ¬ (micros.val < 0) := hnot; omega
    have hcast := iscalar_hcast_u64_val micros hnn
    obtain ⟨q, hq, hqv⟩ := ok_of_spec
      (U64.div_spec (x := IScalar.hcast .U64 micros) (y := 1000#u64) (by scalar_tac))
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [lift, Std.bind_ok, hq]
    · intro hlt; omega
    · intro _
      have : (IScalar.hcast .U64 micros).val = micros.val.toNat := by omega
      rw [hqv, this]; rfl

/-- `micros_to_ms` is monotonically non-decreasing across all `i64` inputs. -/
theorem micros_to_ms_monotone (a b : I64) (hle : a.val ≤ b.val) :
    ∃ ma mb, fictionet_core.clock.micros_to_ms a = ok ma ∧ fictionet_core.clock.micros_to_ms b = ok mb ∧
      ma.val ≤ mb.val := by
  obtain ⟨ma, hma, ha_neg, ha_nn⟩ := micros_to_ms_spec a
  obtain ⟨mb, hmb, hb_neg, hb_nn⟩ := micros_to_ms_spec b
  refine ⟨ma, mb, hma, hmb, ?_⟩
  by_cases ha : a.val < 0
  · rw [ha_neg ha]; exact Nat.zero_le _
  · have hb : 0 ≤ b.val := by omega
    rw [ha_nn (by omega), hb_nn hb]
    exact Nat.div_le_div_right (by omega)

/-- `ms_to_micros` never panics or overflows, returning a non-negative
    microsecond timestamp saturated at `MAX_INSTANT_MICROS`. -/
theorem ms_to_micros_spec (ms : U64) :
    ∃ u, facade.ms_to_micros ms = ok u ∧
      0 ≤ u.val ∧ u.val ≤ facade.MAX_INSTANT_MICROS.val ∧
      (ms.val ≤ facade.MAX_INSTANT_MS.val → u.val = (ms.val : Int) * 1000) ∧
      (facade.MAX_INSTANT_MS.val < ms.val → u = facade.MAX_INSTANT_MICROS) := by
  unfold facade.ms_to_micros
  split
  · rename_i hgt
    have hlt : facade.MAX_INSTANT_MS.val < ms.val := hgt
    refine ⟨facade.MAX_INSTANT_MICROS, rfl, ?_, le_refl _, ?_, fun _ => rfl⟩
    · rw [max_instant_micros_val]; omega
    · intro hle; omega
  · rename_i hnot
    have hle : ms.val ≤ facade.MAX_INSTANT_MS.val := by
      have : ¬ (facade.MAX_INSTANT_MS.val < ms.val) := hnot
      omega
    have hms_le : ms.val ≤ 9223372036854775 := by
      rw [← max_instant_ms_val]; exact hle
    have hcast := uscalar_hcast_i64_val ms (by omega)
    obtain ⟨u, hu, huv⟩ := ok_of_spec
      (I64.mul_spec (x := UScalar.hcast .I64 ms) (y := 1000#i64)
        (by rw [hcast]; scalar_tac) (by rw [hcast]; scalar_tac))
    have hu_eq : u.val = (ms.val : Int) * 1000 := by
      simpa [hcast] using huv
    refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lift, Std.bind_ok, hu]
    · omega
    · rw [max_instant_micros_val]; omega
    · intro _; exact hu_eq
    · intro hlt; omega

/-- Converting any non-negative microsecond instant to milliseconds and back
    never overshoots the original instant. -/
theorem ms_to_micros_roundtrip_le (raw : I64) (hnn : 0 ≤ raw.val) :
    ∃ ms back, fictionet_core.clock.micros_to_ms raw = ok ms ∧ facade.ms_to_micros ms = ok back ∧
      0 ≤ back.val ∧ back.val ≤ raw.val := by
  obtain ⟨ms, hms, _, hms_val⟩ := micros_to_ms_spec raw
  obtain ⟨back, hback, hback_nn, _, hback_eq, _⟩ := ms_to_micros_spec ms
  have hms_eq : ms.val = raw.val.toNat / 1000 := hms_val hnn
  have hraw_b := signed_bounds raw
  have hms_bound : ms.val ≤ facade.MAX_INSTANT_MS.val := by
    rw [max_instant_ms_val, hms_eq]
    omega
  refine ⟨ms, back, hms, hback, hback_nn, ?_⟩
  rw [hback_eq hms_bound, hms_eq]
  omega

/-- `clamp_micros` never panics for any inputs, enforces `ms = max(raw_ms, last_now_ms)`,
    sets `ms_advanced ↔ last_now_ms < ms`, and prevents sub-millisecond regression
    whenever the millisecond watermark does not strictly advance. -/
theorem clamp_micros_spec (prev_micros : I64) (last_now_ms : U64) (raw_micros : I64) :
    ∃ raw_ms ct,
      fictionet_core.clock.micros_to_ms raw_micros = ok raw_ms ∧
      facade.clamp_micros prev_micros last_now_ms raw_micros = ok ct ∧
      last_now_ms.val ≤ ct.ms.val ∧
      raw_ms.val ≤ ct.ms.val ∧
      (ct.ms_advanced = true ↔ last_now_ms.val < ct.ms.val) ∧
      (ct.ms_advanced = false → prev_micros.val ≤ ct.micros.val) := by
  obtain ⟨raw_ms, hraw, _, _⟩ := micros_to_ms_spec raw_micros
  unfold facade.clamp_micros
  simp only [hraw, Std.bind_ok]
  split
  · rename_i hgt
    have hlt : last_now_ms.val < raw_ms.val := hgt
    refine ⟨raw_ms, ⟨raw_micros, raw_ms, true⟩, rfl, rfl,
      Nat.le_of_lt hlt, le_refl _, by simp [hlt], fun h => by cases h⟩
  · rename_i hnot_gt
    have hle : raw_ms.val ≤ last_now_ms.val := by
      have : ¬ (last_now_ms.val < raw_ms.val) := hnot_gt
      omega
    split
    · rename_i heq
      split
      · refine ⟨raw_ms, ⟨prev_micros, last_now_ms, false⟩, rfl, rfl,
          le_refl _, by rw [heq], by simp, fun _ => le_refl _⟩
      · rename_i hnot_lt
        have hge : prev_micros.val ≤ raw_micros.val := by
          have : ¬ (raw_micros.val < prev_micros.val) := hnot_lt
          omega
        refine ⟨raw_ms, ⟨raw_micros, last_now_ms, false⟩, rfl, rfl,
          le_refl _, by rw [heq], by simp, fun _ => hge⟩
    · obtain ⟨floor, hfloor, _, _, _, _⟩ := ms_to_micros_spec last_now_ms
      simp only [hfloor, Std.bind_ok]
      split
      · refine ⟨raw_ms, ⟨prev_micros, last_now_ms, false⟩, rfl, rfl,
          le_refl _, hle, by simp, fun _ => le_refl _⟩
      · rename_i hnot_fl
        have hge : prev_micros.val ≤ floor.val := by
          have : ¬ (floor.val < prev_micros.val) := hnot_fl
          omega
        refine ⟨raw_ms, ⟨floor, last_now_ms, false⟩, rfl, rfl,
          le_refl _, hle, by simp, fun _ => hge⟩

/-- `effective_micros` never panics, is always non-negative, and is always at
    least `ms_to_micros last_now_ms` for any representable `last_now_ms`. -/
theorem effective_micros_spec (last_now_ms : U64) (raw_micros : I64) :
    ∃ eff floor,
      facade.ms_to_micros last_now_ms = ok floor ∧
      facade.effective_micros last_now_ms raw_micros = ok eff ∧
      0 ≤ eff.val ∧
      (last_now_ms.val ≤ facade.MAX_INSTANT_MS.val → floor.val ≤ eff.val) := by
  obtain ⟨raw_ms, hraw, _, hraw_nn⟩ := micros_to_ms_spec raw_micros
  obtain ⟨floor, hfloor, hfl_nn, _, hfl_eq, _⟩ := ms_to_micros_spec last_now_ms
  unfold facade.effective_micros
  simp only [hraw, Std.bind_ok]
  split
  · exact ⟨floor, floor, hfloor, hfloor, hfl_nn, fun _ => le_refl _⟩
  · rename_i hnot
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
    have hnn : 0 ≤ raw_micros.val := by have : ¬ (raw_micros.val < 0) := hnot.1; omega
    have hge : last_now_ms.val ≤ raw_ms.val := by
      have : ¬ (raw_ms.val < last_now_ms.val) := hnot.2; omega
    refine ⟨raw_micros, floor, hfloor, rfl, hnn, ?_⟩
    intro hrep
    rw [hfl_eq hrep]
    have hms_eq := hraw_nn hnn
    omega

/-- `poll_at_micros` never panics and every returned microsecond deadline is
    at least `base_micros`. -/
theorem poll_at_micros_spec (base_micros : I64) (next_ms : Option U64) :
    ∃ res, facade.poll_at_micros base_micros next_ms = ok res ∧
      ∀ w, res = some w → base_micros.val ≤ w.val := by
  unfold facade.poll_at_micros
  cases next_ms with
  | none =>
    refine ⟨none, rfl, ?_⟩
    intro w hw; cases hw
  | some at_ms =>
    obtain ⟨w, hw, _, _, _, _⟩ := ms_to_micros_spec at_ms
    simp only [hw, Std.bind_ok]
    split
    · refine ⟨some base_micros, rfl, ?_⟩
      intro x hx; cases hx; exact le_refl _
    · rename_i hnot
      have hge : base_micros.val ≤ w.val := by
        have : ¬ (w.val < base_micros.val) := hnot; omega
      refine ⟨some w, rfl, ?_⟩
      intro x hx; cases hx; exact hge

/-- `poll_delay_micros` never panics or overflows across the entire
    `I64.min..=I64.max` range, returning exact `max(0, wake - base)`. -/
theorem poll_delay_micros_spec (base_micros wake_micros : I64) :
    ∃ delay, facade.poll_delay_micros base_micros wake_micros = ok delay ∧
      (wake_micros.val ≤ base_micros.val → delay = 0#u64) ∧
      (base_micros.val < wake_micros.val →
        (delay.val : Int) = wake_micros.val - base_micros.val) := by
  unfold facade.poll_delay_micros
  have hb_b := signed_bounds base_micros
  have hw_b := signed_bounds wake_micros
  split
  · rename_i hle
    have hle' : wake_micros.val ≤ base_micros.val := hle
    refine ⟨0#u64, rfl, fun _ => rfl, fun hlt => by omega⟩
  · rename_i hnot_le
    have hlt : base_micros.val < wake_micros.val := by
      have : ¬ (wake_micros.val ≤ base_micros.val) := hnot_le; omega
    split
    · rename_i hsame
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsame
      have hdiff_bounds : I64.min ≤ wake_micros.val - base_micros.val ∧
          wake_micros.val - base_micros.val ≤ I64.max := by
        cases hsame with
        | inl h =>
          have hb : 0 ≤ base_micros.val := h
          constructor <;> scalar_tac
        | inr h =>
          have hw : wake_micros.val < 0 := h
          constructor <;> scalar_tac
      obtain ⟨d, hd, hdv⟩ := ok_of_spec
        (I64.sub_spec (x := wake_micros) (y := base_micros) hdiff_bounds.1 hdiff_bounds.2)
      have hcast := iscalar_hcast_u64_val d (by omega)
      refine ⟨IScalar.hcast .U64 d, ?_, fun h => by omega, fun _ => by rw [hcast, hdv]⟩
      simp only [hd, Std.bind_ok]
    · rename_i hdiff
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hdiff
      have hb_neg : base_micros.val < 0 := by have : ¬ (0 ≤ base_micros.val) := hdiff.1; omega
      have hw_nn : 0 ≤ wake_micros.val := by have : ¬ (wake_micros.val < 0) := hdiff.2; omega
      obtain ⟨neg_i, hneg_i, hneg_iv⟩ := ok_of_spec
        (I64.sub_spec (x := (-1)#i64) (y := base_micros) (by scalar_tac) (by scalar_tac))
      have hneg_val : neg_i.val = -1 - base_micros.val := by
        rw [hneg_iv]; rfl
      have hneg_cast := iscalar_hcast_u64_val neg_i (by omega)
      have hw_cast := iscalar_hcast_u64_val wake_micros hw_nn
      obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
        (U64.add_spec (x := IScalar.hcast .U64 wake_micros) (y := IScalar.hcast .U64 neg_i)
          (by scalar_tac))
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
        (U64.add_spec (x := s1) (y := 1#u64) (by scalar_tac))
      have hs2_val : s2.val = s1.val + 1 := by simpa using hs2v
      refine ⟨s2, ?_, fun h => by omega, ?_⟩
      · simp only [hneg_i, lift, Std.bind_ok, hs1, hs2]
      · intro _
        have : (s2.val : Int) = (s1.val : Int) + 1 := by omega
        have : (s1.val : Int) = ((IScalar.hcast .U64 wake_micros).val : Int) +
            ((IScalar.hcast .U64 neg_i).val : Int) := by omega
        omega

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
  obtain ⟨raw_ms, ct, hraw, hct, hge_last, hge_raw, _, _⟩ :=
    clamp_micros_spec prev_micros s.last_now raw_micros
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
