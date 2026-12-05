import FictionetEngineDns

/-! # `message::octet`, the one place proofs read it

`octet` answers the octet at `at`, or `0` past the end. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

/-- The effect lemma of `message::octet`: the octet at `at`, `0` past the end. -/
theorem octet_eq (bytes : Slice Std.U8) (at_ : Std.Usize) :
    message.octet bytes at_ = ok (bytes.val[at_.val]?.getD 0#u8) := by
  unfold message.octet
  by_cases h : at_ < Slice.len bytes
  · have hl : at_.val < bytes.val.length := by scalar_tac
    simp [h, Slice.index_usize, List.getElem?_eq_getElem hl]
  · have hl : bytes.val.length ≤ at_.val := by scalar_tac
    simp only [h, ↓reduceIte, List.getElem?_eq_none hl, Option.getD_none]

@[step] theorem octet_spec (bytes : Slice Std.U8) (at_ : Std.Usize) :
    message.octet bytes at_ ⦃ b => b = bytes.val[at_.val]?.getD 0#u8 ⦄ := by
  rw [octet_eq]; simp

/-- The octet at a position inside the bytes. -/
theorem octet_of_lt {bytes : Slice Std.U8} {at_ : Std.Usize} (h : at_.val < bytes.length) :
    message.octet bytes at_ = ok (bytes.val[at_.val]'h) := by
  rw [octet_eq, List.getElem?_eq_getElem h]; rfl

/-- `0` past the end. -/
theorem octet_of_ge {bytes : Slice Std.U8} {at_ : Std.Usize} (h : bytes.length ≤ at_.val) :
    message.octet bytes at_ = ok 0#u8 := by
  rw [octet_eq, List.getElem?_eq_none h]; rfl

end DnsEffect.Message
