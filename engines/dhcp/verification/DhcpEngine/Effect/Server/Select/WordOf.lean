import DhcpEngine.Effect.Server.Lib

/-! # `select::word_of`, the one place proofs read it

`word_of value`: the big-endian word (`values::be32`) of four octets, none
for any other length. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerSelect

/-- `word_of` of four octets: their word. -/
theorem word_of_four (s : Slice U8) (w : U32) (h4 : s.val.length = 4)
    (hw : values.be32 s 0#usize = ok w) :
    server.select.word_of s = ok (some w) := by
  unfold server.select.word_of
  have hl : Slice.len s = 4#usize := UScalar.eq_of_val_eq (by simpa using h4)
  simp only [hl, ↓reduceIte, hw, bind_ok]

/-- `word_of` of any other length: none. -/
theorem word_of_other (s : Slice U8) (h4 : s.val.length ≠ 4) :
    server.select.word_of s = ok none := by
  unfold server.select.word_of
  have hl : ¬ (Slice.len s = 4#usize) := fun he => h4 (by
    have := congrArg UScalar.val he
    simpa using this)
  simp only [hl, ↓reduceIte]

end DhcpServerSelect
