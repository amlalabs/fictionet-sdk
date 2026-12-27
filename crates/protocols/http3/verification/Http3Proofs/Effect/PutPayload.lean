import Http3Proofs.Effect.PutInt

set_option autoImplicit false

/-! # Effect lemmas for `http3.PutPayload.emit`

Single owning `Effect` module for
`http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.FrameEmit

/-- The writer of a payload. -/
noncomputable abbrev PI := http3.PutPayload.Insts.Fictionet_codecEmitEmit

theorem putPayload_emit_bytes (p p' : fictionet_codec.emit.PutBytes) (out out' : Slice U8)
    (n : Usize) (done : Bool)
    (h : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, done), p', out')) :
    PI.emit (.Bytes p) out = ok ((n, done), .Bytes p', out') := by
  simp only [http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  rw [h]
  simp only [bind_ok, uncurry_apply_pair]

theorem putPayload_emit_id (p p' : quic.varint.PutInteger) (out out' : Slice U8)
    (n : Usize) (done : Bool)
    (h : quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit.emit p out = ok ((n, done), p', out')) :
    PI.emit (.Id p) out = ok ((n, done), .Id p', out') := by
  simp only [http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  rw [h]
  simp only [bind_ok, uncurry_apply_pair]

theorem putPayload_emit_pushPromise
    (s s' : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes)
    (out out' : Slice U8) (n : Usize) (done : Bool)
    (h : (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit).emit s out = ok ((n, done), s', out')) :
    PI.emit (.PushPromise s) out = ok ((n, done), .PushPromise s', out') := by
  simp only [http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  simp only at h
  rw [h]
  simp only [bind_ok, uncurry_apply_pair]

theorem putPayload_emit_priorityUpdate
    (s s' : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes)
    (out out' : Slice U8) (n : Usize) (done : Bool)
    (h : (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit).emit s out = ok ((n, done), s', out')) :
    PI.emit (.PriorityUpdate s) out = ok ((n, done), .PriorityUpdate s', out') := by
  simp only [http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  simp only at h
  rw [h]
  simp only [bind_ok, uncurry_apply_pair]

end Http3Rfc.FrameEmit
