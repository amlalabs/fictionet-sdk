module

public import SimdSpec.Mask
public import SimdSpec.Words
import all FictionetSimd.Groups.dispatch_add_16
import all FictionetSimd.Groups.dispatch_and_16
import all FictionetSimd.Groups.dispatch_eq_16
import all FictionetSimd.Groups.dispatch_lt_16
import all FictionetSimd.Groups.dispatch_mask
import all FictionetSimd.Groups.dispatch_or_16
import all FictionetSimd.Groups.dispatch_shl32_16
import all FictionetSimd.Groups.dispatch_shr32_16
import all FictionetSimd.Groups.dispatch_shuffle
import all FictionetSimd.Groups.dispatch_sub_16
import all FictionetSimd.Groups.dispatch_subs_16

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_simd

namespace SimdSpec

/-- The translated sixteen-lane entry point implements the plain shuffle. -/
@[step] theorem shuffle16_spec (table index : plain.Bytes 16#usize) :
    dispatch.shuffle table index ⦃ r => lanes r = Lanes.shuffle (lanes table) (lanes index) ⦄ := by
  rw [dispatch.shuffle]
  exact shuffle_spec table index (by decide)

/-- The translated sixteen-lane entry point implements the plain lane mask. -/
@[step] theorem mask16_spec (value : plain.Bytes 16#usize) :
    dispatch.mask value ⦃ r => r.val = Lanes.mask (lanes value) ⦄ := by
  rw [dispatch.mask]
  exact mask_spec value (by decide)

/-- The translated sixteen-byte entry point computes the wrapping sum of its byte lanes. -/
@[step] theorem add_16_spec (left right : plain.Bytes 16#usize) :
    dispatch.add_16 left right ⦃ r => lanes r = Lanes.add (lanes left) (lanes right) ⦄ := by
  rw [dispatch.add_16]
  exact add_spec left right

/-- The translated sixteen-byte entry point computes the wrapping difference of its byte lanes. -/
@[step] theorem sub_16_spec (left right : plain.Bytes 16#usize) :
    dispatch.sub_16 left right ⦃ r => lanes r = Lanes.sub (lanes left) (lanes right) ⦄ := by
  rw [dispatch.sub_16]
  exact sub_spec left right

/-- The translated sixteen-byte entry point subtracts its byte lanes with saturation at zero. -/
@[step] theorem subs_16_spec (left right : plain.Bytes 16#usize) :
    dispatch.subs_16 left right ⦃ r => lanes r = Lanes.subs (lanes left) (lanes right) ⦄ := by
  rw [dispatch.subs_16]
  exact subs_spec left right

/-- The translated sixteen-byte entry point computes the AND of its byte lanes. -/
@[step] theorem and_16_spec (left right : plain.Bytes 16#usize) :
    dispatch.and_16 left right ⦃ r => lanes r = Lanes.and (lanes left) (lanes right) ⦄ := by
  rw [dispatch.and_16]
  exact and_spec left right

/-- The translated sixteen-byte entry point compares its byte lanes for equality. -/
@[step] theorem eq_16_spec (left right : plain.Bytes 16#usize) :
    dispatch.eq_16 left right ⦃ r => lanes r = Lanes.eq (lanes left) (lanes right) ⦄ := by
  rw [dispatch.eq_16]
  exact eq_spec left right

/-- The translated sixteen-byte entry point compares its byte lanes in unsigned order. -/
@[step] theorem lt_16_spec (left right : plain.Bytes 16#usize) :
    dispatch.lt_16 left right ⦃ r => lanes r = Lanes.lt (lanes left) (lanes right) ⦄ := by
  rw [dispatch.lt_16]
  exact lt_spec left right

/-- The translated sixteen-byte entry point computes the OR of its byte lanes. -/
@[step] theorem or_16_spec (left right : plain.Bytes 16#usize) :
    dispatch.or_16 left right ⦃ r => lanes r = Lanes.or (lanes left) (lanes right) ⦄ := by
  rw [dispatch.or_16]
  exact or_spec left right

/-- The translated sixteen-byte entry point shifts each 32-bit word left. -/
@[step] theorem shl32_16_spec (K : U32) (value : plain.Bytes 16#usize) :
    dispatch.shl32_16 K value ⦃ r => lanes r = Lanes.shl32 (lanes value) K.val ⦄ := by
  rw [dispatch.shl32_16]
  exact shl32_spec K value (by decide)

/-- The translated sixteen-byte entry point shifts each 32-bit word right. -/
@[step] theorem shr32_16_spec (K : U32) (value : plain.Bytes 16#usize) :
    dispatch.shr32_16 K value ⦃ r => lanes r = Lanes.shr32 (lanes value) K.val ⦄ := by
  rw [dispatch.shr32_16]
  exact shr32_spec K value (by decide)

end SimdSpec
