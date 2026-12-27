module

public import FictionetCodec.Groups.checksum_Internet_of_total
public import CodecMeaning.Effect.FoldTo16
import all FictionetCodec.Groups.checksum_Internet_of_total

/-! # `checksum::Internet::of_total`, the one place proofs read it

`of_total` folds a 64-bit running total down to 16 bits with `fold_to_16` and
starts an `Internet` checksum state with that sum and no pending odd byte.

`internet_of_total_eq` gives its exact answer. This is the only file that
unfolds `checksum.Internet.of_total`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- `checksum::Internet::of_total` folds `total` to 16 bits and clears `odd`. -/
theorem internet_of_total_eq (total : U64) :
    checksum.Internet.of_total total =
      ok (checksum.Internet.mk (foldTo16Value total) none) := by
  unfold checksum.Internet.of_total
  rw [fold_to_16_eq, bind_ok]

end CodecEffect
