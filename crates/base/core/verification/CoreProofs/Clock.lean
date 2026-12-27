module

public import FictionetCore.Groups.clock_micros_to_ms
public import Table
import all FictionetCore.Groups.clock_micros_to_ms

@[expose] public section

/-! # The value of `clock::micros_to_ms` -/

open Aeneas Aeneas.Std Result
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace CoreClock

/-- A signed time in microseconds as whole milliseconds; a negative time is 0. -/
theorem micros_to_ms_spec (micros : I64) :
    ∃ ms, fictionet_core.clock.micros_to_ms micros = ok ms ∧
      ms.val = micros.val.toNat / 1000 := by
  unfold fictionet_core.clock.micros_to_ms
  by_cases neg : micros < 0#i64
  · have : micros.val < 0 := neg
    exact ⟨0#u64, by simp [neg], by
      rw [Int.toNat_of_nonpos (by omega)]; rfl⟩
  · have nonneg : ¬ micros.val < 0 := neg
    have cast : (IScalar.hcast .U64 micros).val = micros.val.toNat := by
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]
    obtain ⟨q, run, value⟩ := ok_of_spec
      (U64.div_spec (x := IScalar.hcast .U64 micros) (y := 1000#u64) (by decide))
    exact ⟨q, by simp [neg, lift, run], by rw [value, cast]; rfl⟩

end CoreClock
