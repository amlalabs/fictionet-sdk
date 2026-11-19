module

public import SimdSpec.Mask
public import SimdSpec.Words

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
