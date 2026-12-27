module

public import FictionetCodec.Groups.checksum_sum_le
import all FictionetCodec.Groups.checksum_sum_le

/-! # `checksum::sum_le`, the one place proofs read it

`sum_le` dispatches to `sum_le_halves`.

`sum_le_eq` gives its exact equation. This is the only file that unfolds
`checksum.sum_le`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- `checksum::sum_le` delegates directly to `checksum::sum_le_halves`. -/
theorem sum_le_eq (bytes : Slice U8) :
    checksum.sum_le bytes = checksum.sum_le_halves bytes := by
  unfold checksum.sum_le
  rfl

end CodecEffect
