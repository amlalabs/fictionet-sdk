module

public import FictionetCodec.Groups.checksum_swapped
import all FictionetCodec.Groups.checksum_swapped

/-! # `checksum::swapped`, the one place proofs read it

`swapped` exchanges the two bytes of a 16-bit sum via an 8-bit rotation.

`swapped_eq` gives its exact answer. This is the only file that unfolds
`checksum.swapped`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- `checksum::swapped` rotates the 16-bit sum by eight bits. -/
theorem swapped_eq (sum : U16) :
    checksum.swapped sum = ok (core.num.U16.rotate_left sum 8#u32) := by
  unfold checksum.swapped
  rfl

end CodecEffect
