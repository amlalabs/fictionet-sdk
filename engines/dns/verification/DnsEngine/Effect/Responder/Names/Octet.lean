import FictionetEngineDns

/-! # `responder::names::octet`, the one place proofs read it

`octet` answers the octet at `at`, or `0` past the end. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Names

/-- The effect lemma of `responder::names::octet`: the octet at `at`, `0` past the end. -/
theorem octet_eq (x : Slice Std.U8) (at_ : Std.Usize) :
    responder.names.octet x at_ = ok (x.val[at_.val]?.getD 0#u8) := by
  unfold responder.names.octet
  by_cases h : at_ < Slice.len x
  · have hl : at_.val < x.val.length := by scalar_tac
    simp [h, Slice.index_usize, List.getElem?_eq_getElem hl]
  · have hl : x.val.length ≤ at_.val := by scalar_tac
    simp only [h, ↓reduceIte, List.getElem?_eq_none hl, Option.getD_none]

@[step] theorem octet_spec (x : Slice Std.U8) (at_ : Std.Usize) :
    responder.names.octet x at_ ⦃ b => b = x.val[at_.val]?.getD 0#u8 ⦄ := by
  rw [octet_eq]; simp

/-- The octet at a position inside the octets. -/
theorem octet_of_lt {x : Slice Std.U8} {at_ : Std.Usize} (h : at_.val < x.length) :
    responder.names.octet x at_ = ok (x.val[at_.val]'h) := by
  rw [octet_eq, List.getElem?_eq_getElem h]; rfl

/-- `0` past the end. -/
theorem octet_of_ge {x : Slice Std.U8} {at_ : Std.Usize} (h : x.length ≤ at_.val) :
    responder.names.octet x at_ = ok 0#u8 := by
  rw [octet_eq, List.getElem?_eq_none h]; rfl

end DnsEffect.Responder.Names
