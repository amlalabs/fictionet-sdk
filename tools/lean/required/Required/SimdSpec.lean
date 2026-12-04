import RestsOnFoundations
import SimdSpec.Lanes
import SimdSpec.Transfer
import SimdSpec.Lowest
import SimdSpec.Mask
import SimdSpec.Dispatch
import SimdSpec.Words
import SimdSpec.Published

/-! The release theorems of the library `simdSpec`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  SimdSpec.add_spec
  SimdSpec.and_spec
  SimdSpec.eq_spec
  SimdSpec.load_spec
  SimdSpec.lowest_spec
  SimdSpec.lt_spec
  SimdSpec.mask_spec
  SimdSpec.mask16_spec
  SimdSpec.or_spec
  SimdSpec.or_16_spec
  SimdSpec.shl32_spec
  SimdSpec.shl32_16_spec
  SimdSpec.shr32_spec
  SimdSpec.shr32_16_spec
  SimdSpec.shuffle_spec
  SimdSpec.shuffle16_spec
  SimdSpec.splat_spec
  SimdSpec.store_spec
  SimdSpec.sub_spec
  SimdSpec.subs_spec
  SimdSpec.Published.armMask_mask
  SimdSpec.Published.pmovmskb_mask
  SimdSpec.Published.por_or
  SimdSpec.Published.pslld_shl32
  SimdSpec.Published.psrld_shr32
  SimdSpec.Published.pshufb_shuffle
  SimdSpec.Published.tbl_shuffle
