import LinkLayer.Effect.Discovery.Apply6

/-! # The Link resolution serial

The translated allocator increments the serial and skips zero. Before
rollover each new incomplete episode also advances the serial strictly. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace LinkEffect

theorem nextResolution_ne_zero (serial : U64) : nextResolution serial ≠ 0#u64 := by
  unfold nextResolution core.cmp.impls.OrdU64.max
  split <;> scalar_tac

theorem nextResolution_before_rollover (serial : U64) (room : serial.val < U64.max) :
    (nextResolution serial).val = serial.val + 1 := by
  have increment : (core.num.U64.wrapping_add serial 1#u64).val = serial.val + 1 := by
    rw [core.num.U64.wrapping_add_val_eq]
    have one : (1#u64).val = 1 := rfl
    rw [one, Nat.mod_eq_of_lt (by scalar_tac)]
  unfold nextResolution core.cmp.impls.OrdU64.max
  split <;> scalar_tac

/-- A token allocated before rollover differs from every token at or
below the old serial. -/
theorem nextResolution_fresh_before_rollover {serial earlier : U64}
    (room : serial.val < U64.max) (issued : earlier.val ≤ serial.val) :
    nextResolution serial ≠ earlier := by
  intro equal
  have increment := nextResolution_before_rollover serial room
  rw [equal] at increment
  omega

/-- The allocator can reuse a token after rollover. -/
theorem nextResolution_reuses_first :
    nextResolution core.num.U64.MAX = nextResolution 0#u64 := by
  decide

end LinkEffect
