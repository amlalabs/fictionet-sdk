module

public import FictionetCodec.Groups.checksum_complement
public import FictionetCodec.Groups.checksum_internet_long
import all FictionetCodec.Groups.checksum_internet_long

/-! # `checksum::internet_long`, the one place proofs read it

`internet_long` sums any slice in `BLOCK_BYTES` blocks with `total_blocks` and
finishes the checksum with `complement`.

`internet_long_eq` gives its exact equation. This is the only file that unfolds
`checksum.internet_long`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- `checksum::internet_long` runs `total_blocks` followed by `complement`. -/
theorem internet_long_eq (bytes : Slice U8) :
    checksum.internet_long bytes =
      (do
        let total ← checksum.total_blocks bytes
        checksum.complement bytes total) := by
  unfold checksum.internet_long
  rfl

end CodecEffect
