module

public import FictionetCore.Groups.layer_call_time
public import Table
import all FictionetCore.Groups.layer_call_time

@[expose] public section

/-! # The time a call runs at

`fictionet_core::layer::call_time` is the time a layer call at `now` runs at: `now`, or `u64::MAX - 1`
for `u64::MAX`, so no time a layer records is the deadline that never comes. Every layer reads its
clock through it; `callNow` is its value, and `Machines.callTime` (`RfcRefines`) the same time as the
RFC clock reads it. -/

open Aeneas Aeneas.Std Result
open TableProofs (ok_of_spec)

namespace Machines

/-- The time a call at `now` runs at (`fictionet_core::layer::call_time`). -/
def callNow (now : U64) : U64 :=
  if now.val < U64.max then now else 18446744073709551614#u64

private theorem u64_max_eq : core.num.U64.MAX.val = U64.max := by
  simp [U64.max, U64.numBits]; rfl

theorem call_time_eq (now : U64) : fictionet_core.layer.call_time now = ok (callNow now) := by
  unfold fictionet_core.layer.call_time callNow
  by_cases hlt : now.val < U64.max
  · have h' : now < core.num.U64.MAX := by
      show now.val < core.num.U64.MAX.val
      rw [u64_max_eq]; exact hlt
    simp only [h', hlt, ↓reduceIte]
  · have h' : ¬ now < core.num.U64.MAX := by
      show ¬ now.val < core.num.U64.MAX.val
      rw [u64_max_eq]; exact hlt
    simp only [h', hlt, ↓reduceIte]
    obtain ⟨t, et, tv⟩ := ok_of_spec
      (UScalar.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [u64_max_eq]; simp [U64.max, U64.numBits]))
    rw [et, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [tv.1, u64_max_eq]
    simp [U64.max, U64.numBits]

theorem callNow_val (now : U64) : (callNow now).val = min now.val (U64.max - 1) := by
  unfold callNow
  split <;> rename_i hlt
  · have : now.val ≤ U64.max - 1 := by omega
    simp [Nat.min_eq_left this]
  · have hb : now.val ≤ U64.max := by scalar_tac
    have : now.val = U64.max := by omega
    rw [this]
    simp [U64.max, U64.numBits]

/-- A call at a time below `u64::MAX` runs at that time. -/
theorem callNow_of_lt {now : U64} (h : now.val < U64.max) : callNow now = now := by
  unfold callNow; simp only [h, ↓reduceIte]

/-- A call at the time `call_time` gave runs at that time. -/
theorem callNow_callNow (now : U64) : callNow (callNow now) = callNow now :=
  callNow_of_lt (by
    have : 0 < U64.max := by simp [U64.max, U64.numBits]
    rw [callNow_val]; omega)

/-- A call at a time not past a clock `t` leaves `t` where it is. -/
theorem not_callNow_gt {now t : U64} (h : min now.val (U64.max - 1) ≤ t.val) : ¬ (callNow now > t) := by
  intro later
  have : t.val < (callNow now).val := later
  have := callNow_val now
  omega

end Machines
