import Http3Proofs.Lemmas.PutInt
import Http3.Facts.ProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Writing a unidirectional stream header (RFC 9114 sections 6.2, 6.2.2, 6.2.3)

`StreamHeader::emitter` against `Http3Spec.EncodesUniHeader`:

* `stream_header_emit_rfc`: for a header whose integers each fit their
  width, with a push ID exactly when its type is the push stream type,
  the emitter writes, in one call with room for it, an encoding of the
  stream header the spec gives that type (control, push with its push ID,
  QPACK encoder or decoder, reserved, or unknown) and says it is done.
* `stream_header_emit_refuses`: a push ID on any type but push, or none on
  push, is refused. -/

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
  obtain ⟨n, done, e', out', h1, h2, h3, h4, h5⟩ := hp.step out
  refine ⟨n, done, .Kind e', out', ?_, h2, h3, h4, ⟨e', rfl, h5⟩⟩
  simp only [http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit]
  rw [show quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit.emit p out = _ from h1]
  simp only [bind_ok, uncurry_apply_pair]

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
  obtain ⟨n, done, e', out', h1, h2, h3, h4, h5⟩ := hs.step out
  refine ⟨n, done, .Push e', out', ?_, h2, h3, h4, ⟨e', rfl, h5⟩⟩
  simp only [http3.PutStreamHeader.Insts.Fictionet_codecEmitEmit.emit]
  rw [show fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ s out = _ from h1]
  simp only [bind_ok, uncurry_apply_pair]

/-- One call with room for all of `W` writes `W` and says it is done. -/
theorem whole {S : Type} {I : fictionet_codec.emit.Emit S} {e : S} {W : Wire.Bytes}
    (h : CodecMeaning.Writes I e W) (out : Slice U8) (hroom : W.length ≤ out.val.length) :
    ∃ (n : Usize) (e' : S) (out' : Slice U8), I.emit e out = ok ((n, true), e', out') ∧
      n.val = W.length ∧ out'.val.length = out.val.length ∧ out'.val.take n.val = W := by
  obtain ⟨n, done, e', out', h1, h2, h3, h4, -⟩ := h.step out
  have hn : n.val = W.length := by rw [h2]; omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨n, e', out', h1, hn, ?_, ?_⟩
  · rw [h3, hn]; simp; omega
  · rw [h3, hn, List.take_left' (by simp)]
    simp

/-- The integer's encoding in its width, when the width holds it. -/
theorem int_writes (v : quic.varint.VarInt)
    (hv : ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) :
    ∃ p W, quic.varint.VarInt.emitter v = ok (.Ok p) ∧
      CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W ∧
      W.length = v.width.val ∧ Http3Spec.VarintEncoding v.value.val (octs W) := by
  obtain ⟨k, hw, hlt⟩ := hv
  obtain ⟨p, hp, hat⟩ := emitter_ok v k hw hlt
  have hput := put_writes p _ _ hat
  rw [hw] at hput
  exact ⟨p, encOf k.val v.value.val, hp, hput, by simp [encOf, hw],
    encOf_encodes k v.value.val hlt⟩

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
  obtain ⟨pk, Wk, hek, hwk, hlk, hvk⟩ := StreamEmit.int_writes h.kind hk
  rcases hpid : h.push_id with _ | id
  · have h1 : ¬ h.kind.value = 1#u64 := by
      intro e
      have := hc.mp (by rw [e]; rfl)
      rw [hpid] at this; cases this
    have h1v : h.kind.value.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    refine ⟨.Kind pk, ?_, fun out hroom => ?_⟩
    · simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte, hek, bind_ok,
        Library.result_branch_ok]
    · simp only [Nat.add_zero] at hroom ⊢
      obtain ⟨n, e', out', h1', hn, hl, ht⟩ := StreamEmit.whole (StreamEmit.kind_writes pk Wk hwk)
        out (by rw [hlk]; exact hroom)
      refine ⟨n, e', out', h1', by rw [hn, hlk], hl, ?_⟩
      rw [ht]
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
        exact ⟨h0, h1v, h2, h3, hvk⟩
  · have h1v : h.kind.value.val = 1 := hc.mpr (by rw [hpid]; rfl)
    have h1 : h.kind.value = 1#u64 := UScalar.eq_of_val_eq (by rw [h1v]; rfl)
    obtain ⟨pi, Wi, hei, hwi, hli, hvi⟩ := StreamEmit.int_writes id (hp id hpid)
    let s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger :=
      { first := pk, second := pi, on_second := false, given := false, ended := false }
    have hs : fictionet_codec.parse.Seq.new pk pi = ok s := rfl
    refine ⟨.Push s, ?_, fun out hroom => ?_⟩
    · simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte, hek, hei, bind_ok,
        Library.result_branch_ok, hs]
    · simp only at hroom ⊢
      obtain ⟨n, e', out', h1', hn, hl, ht⟩ := StreamEmit.whole
        (StreamEmit.push_writes s (Wk ++ Wi) (CodecMeaning.seq_writes _ _ hwk hwi s hs))
        out (by simp [hlk, hli]; exact hroom)
      refine ⟨n, e', out', h1', by rw [hn]; simp [hlk, hli], hl, ?_⟩
      rw [ht]
      refine ⟨octs Wk, octs Wi, ?_, hvi, by simp⟩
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
    simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte]
  · have h1v : h.kind.value.val ≠ 1 := by
      intro e; rw [hpid] at hc; simp [Http3Spec.StreamType.push, e] at hc
    have h1 : ¬ h.kind.value = 1#u64 := fun e => h1v (by rw [e]; rfl)
    simp only [http3.StreamHeader.emitter, hpid, h1, ↓reduceIte]

#print axioms Http3Rfc.stream_header_emit_rfc

end Http3Rfc
