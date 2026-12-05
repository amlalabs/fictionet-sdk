import Http3Proofs.Effect.Kinds
import Http3Proofs.Effect.PutInt

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Effect lemmas for `http3.FrameHeader` pair rules, parser, and emitter

Single owning `Effect` module for:
- `http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.{first, second, of, parts}`
- `http3.FrameHeader.parser`
- `http3.pair_emitter`, `http3.FrameHeader.emitter` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Kinds

namespace Http3Rfc.Frame

/-- The pair rules of a frame header. -/
noncomputable abbrev FPI := http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair

/-- The frame header's first rule: a reserved HTTP/2 type is refused (section 7.2.8). -/
theorem header_first (x : quic.varint.VarInt) :
    FPI.first x = ok (if Http3Spec.isReservedH2FrameType x.value.val then .Err .Kind else .Ok ()) := by
  simp only [http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.first, allowed_kind_spec, bind_ok]
  cases Http3Spec.isReservedH2FrameType x.value.val <;> rfl

/-- The frame header's second rule: a payload of one integer has one to eight octets. -/
theorem header_second (x y : quic.varint.VarInt) :
    FPI.second x y = ok (if OneInt x.value.val ∧ ¬ (1 ≤ y.value.val ∧ y.value.val ≤ 8) then .Err .Length else .Ok ()) := by
  simp only [http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.second, allowed_length_eq, bind_ok]
  by_cases h : OneInt x.value.val <;> by_cases h2 : (1 ≤ y.value.val ∧ y.value.val ≤ 8) <;>
    simp [h, h2]

theorem header_of (x y : quic.varint.VarInt) :
    FPI.of x y = ok { http3.FrameHeader.EMPTY with kind := x, length := y } := rfl

theorem first_total (x : quic.varint.VarInt) : ∃ r, FPI.first x = ok r := ⟨_, header_first x⟩
theorem second_total (x y : quic.varint.VarInt) : ∃ r, FPI.second x y = ok r :=
  ⟨_, header_second x y⟩
theorem of_total (x y : quic.varint.VarInt) : ∃ t, FPI.of x y = ok t := ⟨_, header_of x y⟩

theorem frameHeader_parser_eq : http3.FrameHeader.parser = http3.ReadPair.new FPI := rfl

theorem frameHeader_emitter_ok_eff (H : http3.FrameHeader)
    (hnr : Http3Spec.isReservedH2FrameType H.kind.value.val = false)
    (hlen : OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)
    (pk pl : quic.varint.PutInteger)
    (hek : quic.varint.VarInt.emitter H.kind = ok (.Ok pk))
    (hel : quic.varint.VarInt.emitter H.length = ok (.Ok pl))
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hs : fictionet_codec.parse.Seq.new pk pl = ok s) :
    http3.FrameHeader.emitter H = ok (.Ok s) := by
  have h1 : FPI.first H.kind = ok (.Ok ()) := by rw [header_first, hnr]; rfl
  have h2 : FPI.second H.kind H.length = ok (.Ok ()) := by
    rw [header_second]
    have : ¬ (OneInt H.kind.value.val ∧ ¬ (1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)) :=
      fun ⟨ho, hn⟩ => hn (hlen ho)
    simp only [this, ↓reduceIte]
  simp only [FPI] at h1 h2
  simp only [http3.FrameHeader.emitter, http3.pair_emitter,
    http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.parts, bind_ok, uncurry_apply_pair,
    h1, h2, Library.result_branch_ok, hek, hel, hs]

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  rw [bind_tc_eq] at h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- Inversion of `http3.FrameHeader.emitter H = ok (.Ok s)`. -/
structure HeaderEmitInv (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) where
  not_reserved : Http3Spec.isReservedH2FrameType H.kind.value.val = false
  one_int_len : OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8
  pk : quic.varint.PutInteger
  pl : quic.varint.PutInteger
  kind_ok : quic.varint.VarInt.emitter H.kind = ok (.Ok pk)
  len_ok : quic.varint.VarInt.emitter H.length = ok (.Ok pl)
  seq_eq : fictionet_codec.parse.Seq.new pk pl = ok s

theorem frameHeader_emitter_inv_eff (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (h : http3.FrameHeader.emitter H = ok (.Ok s)) :
    Nonempty (HeaderEmitInv H s) := by
  have h1 := header_first H.kind
  have h2 := header_second H.kind H.length
  simp only [FPI] at h1 h2
  simp only [http3.FrameHeader.emitter, http3.pair_emitter,
    http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.parts, bind_ok, uncurry_apply_pair,
    h1, h2] at h
  by_cases hr : Http3Spec.isReservedH2FrameType H.kind.value.val = true
  · simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [Bool.not_eq_true] at hr
  by_cases hn : OneInt H.kind.value.val ∧ ¬ (1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)
  · simp [hr, hn, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [hr, hn, Bool.false_eq_true, ↓reduceIte, Library.result_branch_ok, bind_ok] at h
  obtain ⟨r1, h1', hrest1⟩ := bind_ok_inv h
  rcases r1 with p1 | e1
  · simp only [Library.result_branch_ok, bind_ok] at hrest1
    obtain ⟨r2, h2', hrest2⟩ := bind_ok_inv hrest1
    rcases r2 with p2 | e2
    · simp only [Library.result_branch_ok, bind_ok] at hrest2
      obtain ⟨s', hs', -, -⟩ := seq_new_spec p1 p2
      rw [hs', bind_ok, ok.injEq, core.result.Result.Ok.injEq] at hrest2
      subst hrest2
      exact ⟨{
        not_reserved := hr
        one_int_len := fun ho => by by_contra hc; exact hn ⟨ho, hc⟩
        pk := p1
        pl := p2
        kind_ok := h1'
        len_ok := h2'
        seq_eq := hs'
      }⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch, residual_flaw] at hrest2
  · simp [core.result.Result.Insts.CoreOpsTry.branch, residual_flaw] at hrest1

end Http3Rfc.Frame
