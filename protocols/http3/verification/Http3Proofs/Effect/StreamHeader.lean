import Http3Proofs.Lemmas.Common

set_option autoImplicit false

/-! # Effect lemmas for `http3.StreamHeader.parser` and `http3.ReadStreamHeader`

Single owning `Effect` module for `http3.StreamHeader.parser`,
`http3.ReadStreamHeader.EMPTY`, `http3.ReadStreamHeader.{full, byte,
advance_byte, next}`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.StreamHeader

/-- One octet to the stream header reader. -/
noncomputable abbrev shByte := http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte

/-- Fields of a fresh `ReadStreamHeader` state. -/
structure StreamHeaderFresh (s : http3.ReadStreamHeader) : Prop where
  int_fresh : IntOn s.integer []
  kind_none : s.kind = none
  used_zero : s.used.val = 0
  done_false : s.done = false
  out_none : s.out = none

theorem sh_parser_eff : ∃ s, http3.StreamHeader.parser = ok s ∧ StreamHeaderFresh s := by
  unfold http3.StreamHeader.parser http3.ReadStreamHeader.EMPTY
  rw [parser_eq, bind_ok]
  exact ⟨_, rfl, {
    int_fresh := empty_on
    kind_none := rfl
    used_zero := rfl
    done_false := rfl
    out_none := rfl
  }⟩

theorem sh_next_eq (s : http3.ReadStreamHeader) :
    http3.ReadStreamHeader.Insts.Fictionet_codecParseParseStreamHeaderFlaw.next s =
      ok (s.out, { s with out := none }) := by
  simp [http3.ReadStreamHeader.Insts.Fictionet_codecParseParseStreamHeaderFlaw.next]

theorem full_open (s : http3.ReadStreamHeader) (hd : s.done = false) (ho : s.out = none) :
    http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  simp [http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.full, hd, ho,
    core.option.Option.is_some]

theorem byte_given (s : http3.ReadStreamHeader) (hd : s.done = true) (b : U8) :
    shByte s b = ok s := by
  simp [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte,
    http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.full, hd]

theorem sh_advance_none (s : http3.ReadStreamHeader) (c : U8) (m : Usize)
    (hm : Usize.checked_add s.used 1#usize = some m)
    (hd : s.done = false) (ho : s.out = none)
    (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s.integer c = ok i)
    (hout : i.out = none) :
    shByte s c = ok { s with integer := { i with out := none }, used := m } := by
  simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadStreamHeader.advance_byte, lift, hm, core.option.Option.ok_or,
    Library.result_branch_ok, hi]
  rw [int_next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_none]
  simp only [bind_ok, Library.result_branch_ok, uncurry_apply_pair]

theorem sh_advance_kind_push (s : http3.ReadStreamHeader) (c : U8) (m : Usize)
    (hm : Usize.checked_add s.used 1#usize = some m)
    (hd : s.done = false) (ho : s.out = none) (hk : s.kind = none)
    (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s.integer c = ok i)
    (v : quic.varint.VarInt) (hout : i.out = some (.Ok (.Last v))) (h1 : v.value = 1#u64) :
    shByte s c = ok { s with integer := quic.varint.Integer.EMPTY, kind := some v, used := m } := by
  simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadStreamHeader.advance_byte, lift, hm, core.option.Option.ok_or,
    Library.result_branch_ok, hi]
  rw [int_next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_last]
  simp only [bind_ok, Library.result_branch_ok, hk, h1, ↓reduceIte]
  rw [reset_eq]
  simp only [bind_ok, uncurry_apply_pair]

theorem sh_advance_kind_other (s : http3.ReadStreamHeader) (c : U8) (m : Usize)
    (hm : Usize.checked_add s.used 1#usize = some m)
    (hd : s.done = false) (ho : s.out = none) (hk : s.kind = none)
    (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s.integer c = ok i)
    (v : quic.varint.VarInt) (hout : i.out = some (.Ok (.Last v))) (h1 : ¬ v.value = 1#u64) :
    shByte s c = ok { s with
      integer := { i with out := none }, used := m, done := true
      out := some (.Ok (.Last { http3.StreamHeader.EMPTY with kind := v, push_id := none })) } := by
  simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadStreamHeader.advance_byte, lift, hm, core.option.Option.ok_or,
    Library.result_branch_ok, hi]
  rw [int_next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_last]
  simp only [bind_ok, Library.result_branch_ok, hk, h1, ↓reduceIte, uncurry_apply_pair]

theorem sh_advance_push_done (s : http3.ReadStreamHeader) (c : U8) (m : Usize)
    (hm : Usize.checked_add s.used 1#usize = some m)
    (hd : s.done = false) (ho : s.out = none) (k : quic.varint.VarInt) (hk : s.kind = some k)
    (i : quic.varint.Integer)
    (hi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte s.integer c = ok i)
    (v : quic.varint.VarInt) (hout : i.out = some (.Ok (.Last v))) :
    shByte s c = ok { s with
      integer := { i with out := none }, used := m, done := true
      out := some (.Ok (.Last { http3.StreamHeader.EMPTY with kind := k, push_id := some v })) } := by
  simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadStreamHeader.advance_byte, lift, hm, core.option.Option.ok_or,
    Library.result_branch_ok, hi]
  rw [int_next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_last]
  simp only [bind_ok, Library.result_branch_ok, hk, uncurry_apply_pair]

end Http3Rfc.StreamHeader
