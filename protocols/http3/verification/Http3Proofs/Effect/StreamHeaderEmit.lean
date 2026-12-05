import Http3Proofs.Effect.PutInt

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Effect lemmas for `http3.StreamHeader.emitter` and `http3.PutStreamHeader.emit`

Single owning `Effect` module for `http3.StreamHeader.emitter` and
`http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.PutInt

namespace Http3Rfc.StreamEmit

theorem putStreamHeader_emit_kind (p p' : quic.varint.PutInteger) (out out' : Slice U8)
    (n : Usize) (done : Bool)
    (h : quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, done), p', out')) :
    http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit (.Kind p) out =
      ok ((n, done), .Kind p', out') := by
  simp only [http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit]
  rw [h]
  simp only [bind_ok, uncurry_apply_pair]

theorem putStreamHeader_emit_push
    (s s' : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (out out' : Slice U8) (n : Usize) (done : Bool)
    (h : (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit).emit s out = ok ((n, done), s', out')) :
    http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit (.Push s) out =
      ok ((n, done), .Push s', out') := by
  simp only [http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit]
  simp only [fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit] at h
  rw [h]
  simp only [bind_ok, uncurry_apply_pair]

theorem streamHeader_emitter_none (h : http3.StreamHeader) (hpid : h.push_id = none)
    (h1 : ¬ h.kind.value = 1#u64) (pk : quic.varint.PutInteger)
    (hek : quic.varint.VarInt.emitter h.kind = ok (.Ok pk)) :
    http3.StreamHeader.emitter h = ok (.Ok (.Kind pk)) := by
  simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte, hek, bind_ok,
    Library.result_branch_ok]

theorem streamHeader_emitter_some (h : http3.StreamHeader) (id : quic.varint.VarInt)
    (hpid : h.push_id = some id) (h1 : h.kind.value = 1#u64)
    (pk pi : quic.varint.PutInteger)
    (hek : quic.varint.VarInt.emitter h.kind = ok (.Ok pk))
    (hei : quic.varint.VarInt.emitter id = ok (.Ok pi))
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hs : fictionet_codec.parse.Seq.new pk pi = ok s) :
    http3.StreamHeader.emitter h = ok (.Ok (.Push s)) := by
  simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte, hek, hei, bind_ok,
    Library.result_branch_ok, hs]

theorem streamHeader_emitter_err_none (h : http3.StreamHeader) (hpid : h.push_id = none)
    (h1 : h.kind.value = 1#u64) :
    http3.StreamHeader.emitter h = ok (.Err .Size) := by
  simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte]

theorem streamHeader_emitter_err_some (h : http3.StreamHeader) (id : quic.varint.VarInt)
    (hpid : h.push_id = some id) (h1 : ¬ h.kind.value = 1#u64) :
    http3.StreamHeader.emitter h = ok (.Err .Size) := by
  simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte]

end Http3Rfc.StreamEmit
