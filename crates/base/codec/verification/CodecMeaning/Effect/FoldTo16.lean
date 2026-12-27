module

public import FictionetCodec.Groups.checksum_fold_to_16
import Library
import all FictionetCodec.Groups.checksum_fold_to_16

/-! # `checksum::fold_to_16`, the one place proofs read it

`fold_to_16` folds a 64-bit sum down to 32 bits and then down to 16 bits by
rotating, wrapping-adding, and shifting right.

`fold_to_16_eq` gives its exact answer as `foldTo16Value`. This is the only
file that unfolds `checksum.fold_to_16`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- First 32-bit fold step of `checksum::fold_to_16`. -/
def foldTo32 (sum : U64) : U32 :=
  UScalar.cast .U32
    (UScalar.mk
      ((core.num.U64.wrapping_add sum (core.num.U64.rotate_left sum 32#u32)).bv >>> 32) : U64)

/-- The 16-bit folded value produced by `checksum::fold_to_16`. -/
def foldTo16Value (sum : U64) : U16 :=
  UScalar.cast .U16
    (UScalar.mk
      ((core.num.U32.wrapping_add (foldTo32 sum)
        (core.num.U32.rotate_left (foldTo32 sum) 16#u32)).bv >>> 16) : U32)

/-- `checksum::fold_to_16` folds a 64-bit sum down to 16 bits. -/
theorem fold_to_16_eq (sum : U64) :
    checksum.fold_to_16 sum = ok (foldTo16Value sum) := by
  unfold checksum.fold_to_16 foldTo16Value
  simp only [lift, bind_ok]
  obtain ⟨hi32, hshr1, _, hbv1⟩ := Library.ok_of_spec
    (U64.ShiftRight_IScalar_spec
      (core.num.U64.wrapping_add sum (core.num.U64.rotate_left sum 32#u32))
      32#i32 (by decide) (by decide))
  have hhi32 : hi32 =
      (UScalar.mk
        ((core.num.U64.wrapping_add sum (core.num.U64.rotate_left sum 32#u32)).bv >>> 32) : U64) :=
    (UScalar.eq_equiv_bv_eq _ _).mpr hbv1
  have hhalf : UScalar.cast .U32 hi32 = foldTo32 sum := by
    unfold foldTo32
    rw [hhi32]
  rw [hshr1, bind_ok, hhalf]
  obtain ⟨hi16, hshr2, _, hbv2⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec
      (core.num.U32.wrapping_add (foldTo32 sum) (core.num.U32.rotate_left (foldTo32 sum) 16#u32))
      16#i32 (by decide) (by decide))
  have hhi16 : hi16 =
      (UScalar.mk
        ((core.num.U32.wrapping_add (foldTo32 sum)
          (core.num.U32.rotate_left (foldTo32 sum) 16#u32)).bv >>> 16) : U32) :=
    (UScalar.eq_equiv_bv_eq _ _).mpr hbv2
  rw [hshr2, bind_ok, hhi16]

end CodecEffect
