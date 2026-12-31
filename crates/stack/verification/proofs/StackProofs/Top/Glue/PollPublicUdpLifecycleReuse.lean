import FictionetStack.Groups.sockets_row_u32
import Library

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The exact constructor width witness covers every index the public add
scan can visit, including partially occupied tables. -/
theorem row_u32_below_representable {at_ capacity : Usize} {top : U32}
    (capacityOk : sockets.row_u32 capacity = ok (some top)) (inside : at_ ≤ capacity) :
    sockets.row_u32 at_ = ok (some (UScalar.cast .U32 at_)) := by
  unfold sockets.row_u32 at capacityOk ⊢
  simp only [lift, Std.bind_ok] at capacityOk ⊢
  have capOk : capacity ≤ (UScalar.cast .Usize core.num.U32.MAX : Usize) := by
    by_contra bad
    have tooLarge := lt_of_not_ge bad
    rw [ite_eq_left tooLarge] at capacityOk
    cases Library.ok_inj capacityOk
  rw [ite_eq_right (not_lt_of_ge (inside.trans capOk))]

theorem row_u32_cast_back {slot : Usize} {row : U32} (hR32 : sockets.row_u32 slot = ok (some row)) :
    slot = UScalar.cast .Usize row := by
    have hSlotCast : slot = UScalar.cast .Usize row := by
      unfold sockets.row_u32 at hR32
      simp only [lift, Std.bind_ok] at hR32
      split at hR32
      · cases Library.ok_inj hR32
      · rename_i hNotGt
        have hRowEq : UScalar.cast UScalarTy.U32 slot = row := Option.some.inj (Library.ok_inj hR32)
        rw [← hRowEq]
        apply UScalar.eq_of_val_eq
        have hLeMax : slot.val ≤ core.num.U32.MAX.val := by
          have hB32 : core.num.U32.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
            have hM32 : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
            rw [hM32]
            cases System.Platform.numBits_eq with
            | inl hnb => simp [UScalarTy.numBits, hnb]
            | inr hnb => simp [UScalarTy.numBits, hnb]
          have hCastMax : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = core.num.U32.MAX.val := by
            rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hB32]
          have : ¬ (slot.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val) := hNotGt
          omega
        have h1 : (UScalar.cast UScalarTy.U32 slot : U32).val = slot.val := by
          have h32 : 2 ^ UScalarTy.U32.numBits = 2 ^ 32 := rfl
          have hM32 : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
          rw [UScalar.cast_val_eq, h32, Nat.mod_eq_of_lt (by omega)]
        rw [UScalar.cast_val_eq, h1, Nat.mod_eq_of_lt slot.hmax]
    exact hSlotCast

/-- A place past the rows a handle can name. -/
theorem row_u32_none {at_ : Usize} (found : sockets.row_u32 at_ = ok none) (row : U32) :
    (UScalar.cast .Usize row : Usize) ≠ at_ := by
  unfold sockets.row_u32 at found
  simp only [lift, Std.bind_ok] at found
  split at found
  · rename_i large
    intro same
    have top : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = core.num.U32.MAX.val := U32.cast_Usize_val_eq _
    have large' : core.num.U32.MAX.val < at_.val := by rw [← top]; exact large
    have value := congrArg UScalar.val same
    rw [U32.cast_Usize_val_eq] at value
    have max : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
    have small : row.val < 2 ^ 32 := row.hBounds
    omega
  · cases Library.ok_inj found

#print axioms row_u32_cast_back
end StackGlue.Poll
