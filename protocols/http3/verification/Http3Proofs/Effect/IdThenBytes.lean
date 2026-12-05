import Http3Proofs.Effect.PutInt
import CodecRfc.Span

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Effect lemmas for `http3.id_then_bytes`, `PushPromise.emitter`, and `PriorityUpdate.emitter`

Single owning `Effect` module for `http3.id_then_bytes`,
`http3.PushPromise.emitter`, and `http3.PriorityUpdate.emitter`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.FrameEmit

theorem id_then_bytes_ok (v : quic.varint.VarInt) (sp : fictionet_codec.parse.Span)
    (bytes sl : Slice U8) (p : quic.varint.PutInteger)
    (hp : quic.varint.VarInt.emitter v = ok (.Ok p))
    (hsl : fictionet_codec.parse.Span.of sp bytes = ok (some sl))
    (pb : fictionet_codec.emit.PutBytes) (hpb : fictionet_codec.emit.PutBytes.new sl = ok pb)
    (q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes)
    (hq : fictionet_codec.parse.Seq.new p pb = ok q) :
    http3.id_then_bytes v sp bytes = ok (.Ok q) := by
  simp only [http3.id_then_bytes, hp, Library.result_branch_ok, bind_ok, hsl,
    core.option.Option.ok_or, hpb, hq]

theorem pushPromise_emitter_eq (pp : http3.PushPromise) (bytes : Slice U8) :
    http3.PushPromise.emitter pp bytes = http3.id_then_bytes pp.push_id pp.field_section bytes := rfl

theorem priorityUpdate_emitter_eq (p : http3.PriorityUpdate) (bytes : Slice U8) :
    http3.PriorityUpdate.emitter p bytes = http3.id_then_bytes p.element p.value bytes := rfl

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  rw [bind_tc_eq] at h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- Inversion of `http3.id_then_bytes v sp bytes = ok (.Ok q)`. -/
structure IdThenBytesInv (v : quic.varint.VarInt) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8)
    (q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes) where
  p : quic.varint.PutInteger
  sl : Slice U8
  pb : fictionet_codec.emit.PutBytes
  int_ok : quic.varint.VarInt.emitter v = ok (.Ok p)
  span_eq : fictionet_codec.parse.Span.of sp bytes = ok (some sl)
  put_eq : fictionet_codec.emit.PutBytes.new sl = ok pb
  seq_eq : fictionet_codec.parse.Seq.new p pb = ok q

theorem id_then_bytes_inv (v : quic.varint.VarInt) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8)
    (q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes)
    (h : http3.id_then_bytes v sp bytes = ok (.Ok q)) :
    Nonempty (IdThenBytesInv v sp bytes q) := by
  unfold http3.id_then_bytes at h
  obtain ⟨r1, h1, h1'⟩ := bind_ok_inv h
  rcases r1 with p | e
  · simp only [Library.result_branch_ok, bind_ok] at h1'
    obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
    rcases o with _ | sl
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        residual_flaw] at h1'
    · obtain ⟨pb, hpb, -⟩ := putBytes_new_spec sl
      obtain ⟨q', hq', -, -⟩ := seq_new_spec p pb
      simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
        hpb, hq', ok.injEq, core.result.Result.Ok.injEq] at h1'
      subst h1'
      exact ⟨{ p := p, sl := sl, pb := pb, int_ok := h1, span_eq := ho, put_eq := hpb, seq_eq := hq' }⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, residual_flaw] at h1'

end Http3Rfc.FrameEmit
