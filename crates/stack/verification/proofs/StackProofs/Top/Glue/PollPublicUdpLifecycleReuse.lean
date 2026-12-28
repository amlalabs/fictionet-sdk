import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import StackProofs.Top.Glue.PollPublicUdpLifecycleSettled

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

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

#print axioms row_u32_cast_back
end StackGlue.Poll
