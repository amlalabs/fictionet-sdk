import Library
import FictionetStack.Groups.Stack_clamped_now
import StackProofs.Effect.Time.MaxInstantMs
import FictionetCore.Groups.clock_micros_to_ms
import FictionetStack.Groups.facade_MAX_INSTANT_MS
import FictionetStack.Groups.facade_clamp_micros
import FictionetStack.Groups.facade_ms_to_micros

/-! Exact independent proofs for the signed public clock and its monotone conversion. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Whole non-negative milliseconds corresponding to a signed microsecond
timestamp, matching `micros_to_ms`. -/
def microsToMsVal (micros : I64) : Nat :=
  if micros.val < 0 then 0 else micros.val.toNat / 1000

/-- `micros_to_ms` always succeeds with value `microsToMsVal micros`
bounded by `facade.MAX_INSTANT_MS`. -/
theorem micros_to_ms_spec (micros : I64) :
    ∃ ms, fictionet_core.clock.micros_to_ms micros = ok ms ∧
      ms.val = microsToMsVal micros ∧ ms ≤ facade.MAX_INSTANT_MS := by
  unfold fictionet_core.clock.micros_to_ms microsToMsVal
  simp only [StackTime.max_instant_ms_eq]
  by_cases hneg : micros < 0#i64
  · have hlt : micros.val < 0 := hneg
    refine ⟨0#u64, by simp [hneg], by rw [ite_eq_left hlt]; rfl, by decide⟩
  · have hge : ¬ (micros.val < 0) := hneg
    have hnn : 0 ≤ micros.val := by omega
    simp only [hneg, ↓reduceIte, lift, Std.bind_ok]
    have hcast : ((IScalar.hcast .U64 micros).val : Int) = micros.val := by
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt hnn (by scalar_tac)]
      omega
    obtain ⟨q, hq, hqVal⟩ := Library.ok_of_spec
      (U64.div_spec (x := IScalar.hcast .U64 micros) (y := 1000#u64) (by decide))
    refine ⟨q, hq, ?_, ?_⟩
    · rw [ite_eq_right hge, hqVal]
      have hnat : (IScalar.hcast .U64 micros).val = micros.val.toNat := by omega
      rw [hnat]
      rfl
    · show q.val ≤ 9223372036854775
      rw [hqVal]
      have hnat : (IScalar.hcast .U64 micros).val = micros.val.toNat := by omega
      rw [hnat]
      have h1000 : (1000#u64 : U64).val = 1000 := rfl
      rw [h1000]
      scalar_tac

/-- `facade.ms_to_micros` always succeeds, and for `ms ≤ MAX_INSTANT_MS`
yields `ms * 1000` whose `micros_to_ms` round-trips back to `ms`. -/
theorem ms_to_micros_spec (ms : U64) :
    ∃ us, facade.ms_to_micros ms = ok us ∧
      (ms ≤ facade.MAX_INSTANT_MS → us.val = (ms.val : Int) * 1000 ∧
        fictionet_core.clock.micros_to_ms us = ok ms) := by
  unfold facade.ms_to_micros
  simp only [StackTime.max_instant_ms_eq]
  by_cases hgt : ms > 9223372036854775#u64
  · refine ⟨facade.MAX_INSTANT_MICROS, by simp [hgt], fun hle => ?_⟩
    have : ms.val > 9223372036854775 := hgt
    have : ms.val ≤ 9223372036854775 := hle
    omega
  · simp only [hgt, ↓reduceIte, lift, Std.bind_ok]
    have hle : ms.val ≤ 9223372036854775 := by scalar_tac
    have hcast : (UScalar.hcast .I64 ms).val = (ms.val : Int) := by
      have h := UScalar.hcast_inBounds_spec .I64 ms (by scalar_tac)
      simpa [lift] using h
    obtain ⟨us, hus, husVal⟩ := Library.ok_of_spec
      (I64.mul_spec (x := UScalar.hcast .I64 ms) (y := 1000#i64)
        (by rw [hcast]; scalar_tac) (by rw [hcast]; scalar_tac))
    refine ⟨us, hus, fun _ => ?_⟩
    have husEq : us.val = (ms.val : Int) * 1000 := by
      rw [husVal, hcast]
      rfl
    obtain ⟨ms', hms', hval, _⟩ := micros_to_ms_spec us
    refine ⟨husEq, ?_⟩
    have heq : ms' = ms := UScalar.eq_of_val_eq (by
      rw [hval]
      unfold microsToMsVal
      rw [husEq]
      have hnn : ¬ ((ms.val : Int) * 1000 < 0) := by omega
      rw [ite_eq_right hnn]
      omega)
    rwa [heq] at hms'

/-- `facade.clamp_micros` always succeeds, computes `max last_now_ms (micros_to_ms raw_micros)`,
and preserves both monotonicity and the microsecond-to-millisecond clock invariant. -/
theorem clamp_micros_spec (prev_micros : I64) (last_now_ms : U64) (raw_micros : I64) :
    ∃ clamped, facade.clamp_micros prev_micros last_now_ms raw_micros = ok clamped ∧
      clamped.ms.val = max last_now_ms.val (microsToMsVal raw_micros) ∧
      clamped.ms_advanced = decide (last_now_ms.val < microsToMsVal raw_micros) ∧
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
      by dsimp only; omega, by dsimp only; simp [← hrawVal, hgtVal], fun _ hprev => ?_⟩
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
          fun hmax hprev => ⟨le_refl _, hmax, hprev⟩⟩
      · refine ⟨{ micros := raw_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_right hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun hmax _ => ⟨by scalar_tac, hmax, by rwa [heq] at hraw⟩⟩
    · rw [ite_eq_right heq]
      obtain ⟨floor, hfl, hflSpec⟩ := ms_to_micros_spec last_now_ms
      rw [hfl, Std.bind_ok]
      by_cases hlt : floor < prev_micros
      · refine ⟨{ micros := prev_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_left hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun hmax hprev => ⟨le_refl _, hmax, hprev⟩⟩
      · refine ⟨{ micros := floor, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_right hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun hmax _ => ⟨by scalar_tac, hmax, (hflSpec hmax).2⟩⟩

end StackGlue.Poll
