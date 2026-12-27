module

public import FictionetCodec.Groups.checksum_le_pair
import all FictionetCodec.Groups.checksum_le_pair

/-! # `checksum::le_pair`, the one place proofs read it

`le_pair` reads the first two bytes of a slice with `byte_in` and widens the
little-endian `U16` they form to `U64`.

`le_pair_eq` gives its exact equation using `lePairValue`. This is the only
file that unfolds `checksum.le_pair`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_codec

set_option autoImplicit false

namespace CodecEffect

/-- The 64-bit little-endian value formed from two bytes. -/
def lePairValue (b0 b1 : U8) : U64 :=
  core.convert.num.FromU64U16.from
    (core.num.U16.from_le_bytes (Std.Array.make 2#usize [b0, b1]))

/-- `checksum::le_pair` reads bytes 0 and 1 with `byte_in` and forms `lePairValue`. -/
theorem le_pair_eq (pair : Slice U8) :
    checksum.le_pair pair =
      (do
        let b0 ← checksum.byte_in pair 0#usize
        let b1 ← checksum.byte_in pair 1#usize
        ok (lePairValue b0 b1)) := by
  unfold checksum.le_pair lePairValue
  simp only [lift, bind_ok]

end CodecEffect
