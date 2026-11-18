module

public import SimdSpec.Mask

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

end SimdSpec
