import Http3Proofs.Effect.StreamHeaderEmit
import Http3.Facts.ProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Writing a unidirectional stream header (RFC 9114 sections 6.2, 6.2.2, 6.2.3)

`StreamHeader::emitter` against `Http3Spec.EncodesUniHeader`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.PutInt

namespace Http3Rfc.StreamEmit

theorem kind_writes (p : quic.varint.PutInteger) (W : Wire.Bytes)
    (h : CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) :
    CodecMeaning.Writes http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit (.Kind p) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ p, e = .Kind p ∧
    CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) ?_ ⟨p, rfl, h⟩
  rintro e W ⟨p, rfl, hp⟩ out
  obtain ⟨st⟩ := emit_step_of hp out
  refine emit_step_mk (I := http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit)
    (R := fun e W => ∃ p, e = .Kind p ∧
      CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) ?_
  exact {
    n := st.n
    done := st.done
    e' := http3.PutStreamHeader.Kind st.e'
    out' := st.out'
    emitted := putStreamHeader_emit_kind p st.e' out st.out' st.n st.done st.emitted
    len_eq := st.len_eq
    out_eq := st.out_eq
    done_iff := st.done_iff
    cont := ⟨st.e', rfl, st.cont⟩
  }

theorem push_writes (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (W : Wire.Bytes)
    (h : CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit) s W) :
    CodecMeaning.Writes http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit (.Push s) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ s, e = .Push s ∧
    CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit) s W) ?_ ⟨s, rfl, h⟩
  rintro e W ⟨s, rfl, hs⟩ out
  obtain ⟨st⟩ := emit_step_of hs out
  refine emit_step_mk (I := http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit)
    (R := fun e W => ∃ s, e = .Push s ∧
      CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
        quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
        quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit) s W) ?_
  exact {
    n := st.n
    done := st.done
    e' := http3.PutStreamHeader.Push st.e'
    out' := st.out'
    emitted := putStreamHeader_emit_push s st.e' out st.out' st.n st.done st.emitted
    len_eq := st.len_eq
    out_eq := st.out_eq
    done_iff := st.done_iff
    cont := ⟨st.e', rfl, st.cont⟩
  }

/-- Result of emitting a complete byte sequence in one call with enough room. -/
structure EmitWhole {S : Type} (I : fictionet_codec.emit.Emit S) (e : S) (W : Wire.Bytes)
    (out : Slice U8) where
  n : Usize
  e' : S
  out' : Slice U8
  emitted : I.emit e out = ok ((n, true), e', out')
  len_eq : n.val = W.length
  out_len : out'.val.length = out.val.length
  take_eq : out'.val.take n.val = W

/-- One call with room for all of `W` writes `W` and says it is done. -/
theorem whole {S : Type} {I : fictionet_codec.emit.Emit S} {e : S} {W : Wire.Bytes}
    (h : CodecMeaning.Writes I e W) (out : Slice U8) (hroom : W.length ≤ out.val.length) :
    Nonempty (EmitWhole I e W out) := by
  obtain ⟨st⟩ := emit_step_of h out
  have hn : st.n.val = W.length := by rw [st.len_eq]; omega
  have hd : st.done = true := st.done_iff.mpr hn
  exact ⟨{
    n := st.n
    e' := st.e'
    out' := st.out'
    emitted := by rw [← hd]; exact st.emitted
    len_eq := hn
    out_len := by rw [st.out_eq, hn]; simp; omega
    take_eq := by rw [st.out_eq, hn, List.take_left' (by simp)]; simp
  }⟩

/-- Result of `VarInt::emitter` on a valid variable-length integer. -/
structure IntWritesResult (v : quic.varint.VarInt) where
  p : quic.varint.PutInteger
  bytes : Wire.Bytes
  emitted : quic.varint.VarInt.emitter v = ok (.Ok p)
  writes : CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p bytes
  len_eq : bytes.length = v.width.val
  encodes : Http3Spec.VarintEncoding v.value.val (octs bytes)

/-- The integer's encoding in its width, when the width holds it. -/
theorem int_writes (v : quic.varint.VarInt)
    (hv : ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) :
    Nonempty (IntWritesResult v) := by
  obtain ⟨k, hw, hlt⟩ := hv
  obtain ⟨p, hp, hat⟩ := emitter_ok v k hw hlt
  have hput := put_writes p _ _ hat
  rw [hw] at hput
  exact ⟨{
    p := p
    bytes := encOf k.val v.value.val
    emitted := hp
    writes := hput
    len_eq := by simp [encOf, hw]
    encodes := encOf_encodes k v.value.val hlt
  }⟩

end Http3Rfc.StreamEmit

namespace Http3Rfc

/-- An octet as the specs read it. -/
local notation "OCTS" l => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) l

/-- Sections 6.2, 6.2.2 and 6.2.3, sender side. For a stream header whose
integers each fit their width (RFC 9000 section 16), and that carries a
push ID exactly when its type is the push stream type, `StreamHeader::emitter`
gives a writer that, in one call with room for the header, writes an
encoding of the stream header the spec gives its type and push ID, and
says it is done. -/
theorem stream_header_emit_rfc (h : http3.StreamHeader)
    (hk : ∃ k : Fin 4, h.kind.width.val = 2 ^ k.val ∧ h.kind.value.val < 2 ^ (8 * 2 ^ k.val - 2))
    (hp : ∀ id, h.push_id = some id →
      ∃ k : Fin 4, id.width.val = 2 ^ k.val ∧ id.value.val < 2 ^ (8 * 2 ^ k.val - 2))
    (hc : h.kind.value.val = Http3Spec.StreamType.push ↔ h.push_id.isSome = true) :
    ∃ put, http3.StreamHeader.emitter h = ok (.Ok put) ∧
      ∀ out : Slice U8,
        h.kind.width.val + (match h.push_id with | some id => id.width.val | none => 0) ≤
          out.val.length →
        ∃ (n : Usize) (put' : http3.PutStreamHeader) (out' : Slice U8),
          http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit put out = ok ((n, true), put', out') ∧
          n.val = h.kind.width.val + (match h.push_id with | some id => id.width.val | none => 0) ∧
          out'.val.length = out.val.length ∧
          Http3Spec.EncodesUniHeader
            (match h.push_id with
              | some id => .push id.value.val
              | none =>
                if h.kind.value.val = Http3Spec.StreamType.control then .control
                else if h.kind.value.val = Http3Spec.StreamType.qpackEncoder then .qpack true
                else if h.kind.value.val = Http3Spec.StreamType.qpackDecoder then .qpack false
                else if Http3Spec.isGrease h.kind.value.val then .reserved h.kind.value.val
                else .unknown h.kind.value.val)
            (OCTS (out'.val.take n.val)) := by
  obtain ⟨iw⟩ := StreamEmit.int_writes h.kind hk
  rcases hpid : h.push_id with _ | id
  · have h1 : ¬ h.kind.value = 1#u64 := by
      intro e
      have := hc.mp (by rw [e]; rfl)
      rw [hpid] at this; cases this
    have h1v : h.kind.value.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    refine ⟨.Kind iw.p, StreamEmit.streamHeader_emitter_none h hpid h1 iw.p iw.emitted,
      fun out hroom => ?_⟩
    simp only [Nat.add_zero] at hroom ⊢
    obtain ⟨w⟩ := StreamEmit.whole (StreamEmit.kind_writes iw.p iw.bytes iw.writes)
      out (by rw [iw.len_eq]; exact hroom)
    exists w.n, w.e', w.out'
    refine ⟨w.emitted, by rw [w.len_eq, iw.len_eq], w.out_len, ?_⟩
    rw [w.take_eq]
    have hvk := iw.encodes
    simp only [Http3Spec.StreamType.control, Http3Spec.StreamType.qpackEncoder,
      Http3Spec.StreamType.qpackDecoder]
    by_cases h0 : h.kind.value.val = 0
    · simp only [h0, ↓reduceIte, Http3Spec.EncodesUniHeader, Http3Spec.StreamType.control]
      rw [h0] at hvk; exact hvk
    by_cases h2 : h.kind.value.val = 2
    · simp only [h0, h2, ↓reduceIte, Http3Spec.EncodesUniHeader, Http3Spec.StreamType.qpackEncoder]
      rw [h2] at hvk; exact hvk
    by_cases h3 : h.kind.value.val = 3
    · simp only [h0, h2, h3, ↓reduceIte, Http3Spec.EncodesUniHeader,
        Http3Spec.StreamType.qpackDecoder]
      rw [h3] at hvk; exact hvk
    by_cases hg : Http3Spec.isGrease h.kind.value.val = true
    · simp only [h0, h2, h3, hg, ↓reduceIte, Http3Spec.EncodesUniHeader]
      exact ⟨trivial, hvk⟩
    · simp only [h0, h2, h3, hg, Bool.false_eq_true, ↓reduceIte, Http3Spec.EncodesUniHeader,
        Http3Spec.StreamType.control, Http3Spec.StreamType.push, Http3Spec.StreamType.qpackEncoder,
        Http3Spec.StreamType.qpackDecoder]
      refine ⟨h0, h1v, h2, ?_⟩
      exact ⟨h3, hvk⟩
  · have h1v : h.kind.value.val = 1 := hc.mpr (by rw [hpid]; rfl)
    have h1 : h.kind.value = 1#u64 := UScalar.eq_of_val_eq (by rw [h1v]; rfl)
    obtain ⟨ii⟩ := StreamEmit.int_writes id (hp id hpid)
    obtain ⟨s, hs, -, -⟩ := seq_new_spec iw.p ii.p
    refine ⟨.Push s, StreamEmit.streamHeader_emitter_some h id hpid h1 iw.p ii.p iw.emitted
      ii.emitted s hs, fun out hroom => ?_⟩
    simp only at hroom ⊢
    obtain ⟨w⟩ := StreamEmit.whole
      (StreamEmit.push_writes s (iw.bytes ++ ii.bytes)
        (CodecMeaning.seq_writes _ _ iw.writes ii.writes s hs))
      out (by simp [iw.len_eq, ii.len_eq]; exact hroom)
    exists w.n, w.e', w.out'
    refine ⟨w.emitted, by rw [w.len_eq]; simp [iw.len_eq, ii.len_eq], w.out_len, ?_⟩
    rw [w.take_eq]
    exists octs iw.bytes, octs ii.bytes
    refine ⟨?_, ii.encodes, by simp⟩
    have hvk := iw.encodes
    rw [h1v] at hvk
    exact hvk

/-- Section 6.2.2: only a push stream carries a push ID, and it always
does: a header with a push ID on another type, or none on the push type,
is refused. -/
theorem stream_header_emit_refuses (h : http3.StreamHeader)
    (hc : ¬ (h.kind.value.val = Http3Spec.StreamType.push ↔ h.push_id.isSome = true)) :
    http3.StreamHeader.emitter h = ok (.Err .Size) := by
  rcases hpid : h.push_id with _ | id
  · have h1v : h.kind.value.val = 1 := by
      by_contra hn; rw [hpid] at hc; simp [Http3Spec.StreamType.push, hn] at hc
    have h1 : h.kind.value = 1#u64 := UScalar.eq_of_val_eq (by rw [h1v]; rfl)
    exact StreamEmit.streamHeader_emitter_err_none h hpid h1
  · have h1v : h.kind.value.val ≠ 1 := by
      intro e; rw [hpid] at hc; simp [Http3Spec.StreamType.push, e] at hc
    have h1 : ¬ h.kind.value = 1#u64 := fun e => h1v (by rw [e]; rfl)
    exact StreamEmit.streamHeader_emitter_err_some h id hpid h1

#print axioms Http3Rfc.stream_header_emit_rfc

end Http3Rfc
