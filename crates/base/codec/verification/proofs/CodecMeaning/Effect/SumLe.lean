module

public import FictionetCodec.Groups.checksum_USE_WIDENED
import all FictionetCodec.Groups.checksum_USE_WIDENED

/-! # `checksum::sum_le`, the one place proofs read it

`sum_le_eq` exposes the two branches of `checksum.sum_le` and leaves the
target choice closed. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

theorem sum_le_eq (bytes : Slice U8) :
    checksum.sum_le bytes =
      if checksum.USE_WIDENED then checksum.sum_le_widened bytes
      else checksum.sum_le_halves bytes := by
  unfold checksum.sum_le
  rfl

end CodecEffect
