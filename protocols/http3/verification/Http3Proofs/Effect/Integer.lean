import Http3Proofs.Lemmas.Integer
import QuicProofs.Effect.Integer

set_option autoImplicit false

/-! # Effect lemmas for QUIC's `varint::Integer` reader

Adapts `QuicIntegerEffect`'s specs for `quic.varint.Integer` (`EMPTY`, `byte`)
to HTTP/3's `IntFresh`, `IntAt`, `IntNext` predicates, and owns `VarInt.parser`,
`reset`, `default`, and `next`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic Wire

namespace Http3Rfc

theorem empty_fresh : IntFresh quic.varint.Integer.EMPTY :=
  ⟨QuicIntegerEffect.integer_empty_have, QuicIntegerEffect.integer_empty_given,
   QuicIntegerEffect.integer_empty_out⟩

theorem parser_eq : quic.varint.VarInt.parser = ok quic.varint.Integer.EMPTY := rfl

theorem reset_eq (s : quic.varint.Integer) :
    quic.varint.Integer.Insts.Fictionet_codecParseParseVarIntFlaw.reset s =
      ok quic.varint.Integer.EMPTY := rfl

theorem default_eq :
    quic.varint.Integer.Insts.CoreDefaultDefault.default = ok quic.varint.Integer.EMPTY := rfl

theorem int_next_eq (s : quic.varint.Integer) :
    quic.varint.Integer.Insts.Fictionet_codecParseParseVarIntFlaw.next s =
      ok (s.out, { s with out := none }) := rfl

/-- The first octet: it selects the width and gives the low six bits. -/
theorem byte_fresh (s : quic.varint.Integer) (hs : IntFresh s) (b : U8) :
    ∃ s', quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s b = ok s' ∧
      IntNext s' b [] := by
  obtain ⟨s', hrun, hdone, hmid⟩ := Library.ok_of_spec
    (QuicIntegerEffect.byte_fresh_spec s hs.have_ hs.given hs.out b)
  refine ⟨s', hrun, ?_⟩
  rcases (show widthOf b = 1 ∨ 1 < widthOf b by have := widthOf_pos b; omega) with hw | hw
  · obtain ⟨x, hx⟩ := hdone hw
    exact Or.inl ⟨{
      width_eq := by simp [hw]
      varint := x
      out_eq := hx.out_eq
      val_eq := by simpa [accOf_nil] using hx.val_eq
      varint_width := by rw [hx.width_eq, hw]
    }⟩
  · have hm := hmid hw
    exact Or.inr {
      value := by simpa [accOf_nil, beNat] using hm.val_eq
      have_ := by simpa using hm.have_eq
      width := hm.width_eq
      short := by simpa [widthOf] using hm.lt_width
      given := hm.given_false
      out := hm.out_none
    }

/-- A further octet: it is appended to the value. -/
theorem byte_more (s : quic.varint.Integer) (b : U8) (t : List U8) (hs : IntAt s b t)
    (c : U8) :
    ∃ s', quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s c = ok s' ∧
      IntNext s' b (t ++ [c]) := by
  have hm0 : QuicIntegerEffect.Mid s b t := {
    have_eq := hs.have_
    width_eq := hs.width
    lt_width := hs.short
    given_false := hs.given
    out_none := hs.out
    val_eq := hs.value
  }
  obtain ⟨s', hrun, hdone, hmid⟩ := Library.ok_of_spec
    (QuicIntegerEffect.byte_mid_spec s b t c hm0)
  refine ⟨s', hrun, ?_⟩
  by_cases hw : t.length + 2 = widthOf b
  · obtain ⟨x, hx⟩ := hdone hw
    exact Or.inl ⟨{
      width_eq := by simp; omega
      varint := x
      out_eq := hx.out_eq
      val_eq := by simpa [accOf] using hx.val_eq
      varint_width := hx.width_eq
    }⟩
  · have hlt : t.length + 2 < widthOf b := by have := hs.short; omega
    have hm := hmid hlt
    exact Or.inr {
      value := by simpa [accOf] using hm.val_eq
      have_ := by simpa using hm.have_eq
      width := hm.width_eq
      short := by simpa [widthOf] using hm.lt_width
      given := hm.given_false
      out := hm.out_none
    }

end Http3Rfc
