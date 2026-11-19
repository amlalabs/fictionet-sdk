module

import CodecMeaning.ChecksumSimd

open Aeneas Aeneas.Std Result Wire fictionet_codec Library

namespace CodecMeaning.ChecksumSimd

/-- Twice the first RFC 1071 §3 example, followed by a final odd byte.
This exercises a whole vector, carry folding and high-byte padding. -/
example :
    let bytes := Slice.from ([0#u8, 1#u8, 242#u8, 3#u8, 244#u8, 245#u8, 246#u8, 247#u8,
      0#u8, 1#u8, 242#u8, 3#u8, 244#u8, 245#u8, 246#u8, 247#u8, 1#u8]) (by scalar_tac)
    ∃ result, checksum.vector.internet_simd bytes = ok result ∧ result.val = 17178 := by
  intro bytes
  obtain ⟨result, hresult, hval⟩ := ok_of_spec (internet_simd_spec bytes)
  exact ⟨result, hresult, hval.trans (by decide +kernel)⟩

end CodecMeaning.ChecksumSimd
