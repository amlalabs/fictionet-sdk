import Http3Proofs.Lemmas.StreamEmit
import Http3Proofs.Lemmas.SettingsEmit
import Http3Proofs.Effect.PutPayload
import Http3Proofs.Effect.FrameEmit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Writing a frame (RFC 9114 sections 7.1, 7.2)

`Frame::emitter` against `Http3Spec.EncodesFrame`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.PutInt Http3Rfc.StreamEmit Http3Rfc.Kinds

namespace Http3Rfc.FrameEmit

/-- The writer of a frame header. -/
noncomputable abbrev HI := fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
  quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit

/-- The writer of a frame. -/
noncomputable abbrev FI := fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit HI PI

theorem bytes_writes (pb : fictionet_codec.emit.PutBytes) (W : Wire.Bytes)
    (h : CodecMeaning.Writes fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit pb W) :
    CodecMeaning.Writes PI (.Bytes pb) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ p, e = .Bytes p ∧
    CodecMeaning.Writes fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit p W) ?_ ⟨pb, rfl, h⟩
  rintro e W ⟨p, rfl, hp⟩ out
  obtain ⟨st⟩ := emit_step_of hp out
  refine emit_step_mk (I := PI) (R := fun e W => ∃ p, e = .Bytes p ∧
    CodecMeaning.Writes fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit p W) ?_
  exact {
    n := st.n, done := st.done, e' := http3.PutPayload.Bytes st.e', out' := st.out'
    emitted := putPayload_emit_bytes p st.e' out st.out' st.n st.done st.emitted
    len_eq := st.len_eq, out_eq := st.out_eq, done_iff := st.done_iff
    cont := ⟨st.e', rfl, st.cont⟩
  }

theorem id_writes (p : quic.varint.PutInteger) (W : Wire.Bytes)
    (h : CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) :
    CodecMeaning.Writes PI (.Id p) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ p, e = .Id p ∧
    CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) ?_ ⟨p, rfl, h⟩
  rintro e W ⟨p, rfl, hp⟩ out
  obtain ⟨st⟩ := emit_step_of hp out
  refine emit_step_mk (I := PI) (R := fun e W => ∃ p, e = .Id p ∧
    CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) ?_
  exact {
    n := st.n, done := st.done, e' := http3.PutPayload.Id st.e', out' := st.out'
    emitted := putPayload_emit_id p st.e' out st.out' st.n st.done st.emitted
    len_eq := st.len_eq, out_eq := st.out_eq, done_iff := st.done_iff
    cont := ⟨st.e', rfl, st.cont⟩
  }

theorem promise_writes
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes) (W : Wire.Bytes)
    (h : CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) s W) :
    CodecMeaning.Writes PI (.PushPromise s) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ s, e = .PushPromise s ∧
    CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) s W) ?_ ⟨s, rfl, h⟩
  rintro e W ⟨s, rfl, hs⟩ out
  obtain ⟨st⟩ := emit_step_of hs out
  refine emit_step_mk (I := PI) (R := fun e W => ∃ s, e = .PushPromise s ∧
    CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) s W) ?_
  exact {
    n := st.n, done := st.done, e' := http3.PutPayload.PushPromise st.e', out' := st.out'
    emitted := putPayload_emit_pushPromise s st.e' out st.out' st.n st.done st.emitted
    len_eq := st.len_eq, out_eq := st.out_eq, done_iff := st.done_iff
    cont := ⟨st.e', rfl, st.cont⟩
  }

theorem priority_writes
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes) (W : Wire.Bytes)
    (h : CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) s W) :
    CodecMeaning.Writes PI (.PriorityUpdate s) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ s, e = .PriorityUpdate s ∧
    CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) s W) ?_ ⟨s, rfl, h⟩
  rintro e W ⟨s, rfl, hs⟩ out
  obtain ⟨st⟩ := emit_step_of hs out
  refine emit_step_mk (I := PI) (R := fun e W => ∃ s, e = .PriorityUpdate s ∧
    CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) s W) ?_
  exact {
    n := st.n, done := st.done, e' := http3.PutPayload.PriorityUpdate st.e', out' := st.out'
    emitted := putPayload_emit_priorityUpdate s st.e' out st.out' st.n st.done st.emitted
    len_eq := st.len_eq, out_eq := st.out_eq, done_iff := st.done_iff
    cont := ⟨st.e', rfl, st.cont⟩
  }

/-- Result of emitting a valid frame header. -/
structure HeaderEmitResult (H : http3.FrameHeader) where
  s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger
  Wk : Wire.Bytes
  Wl : Wire.Bytes
  emitted : http3.FrameHeader.emitter H = ok (.Ok s)
  writes : CodecMeaning.Writes HI s (Wk ++ Wl)
  kind_len : Wk.length = H.kind.width.val
  len_len : Wl.length = H.length.width.val
  kind_enc : Http3Spec.VarintEncoding H.kind.value.val (octs Wk)
  len_enc : Http3Spec.VarintEncoding H.length.value.val (octs Wl)

/-- The writer of a frame header whose type is not reserved by HTTP/2 and
whose length is one HTTP/3 permits for its type. -/
theorem header_emit (H : http3.FrameHeader)
    (hnr : Http3Spec.isReservedH2FrameType H.kind.value.val = false)
    (hlen : OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)
    (hk : ∃ k : Fin 4, H.kind.width.val = 2 ^ k.val ∧ H.kind.value.val < 2 ^ (8 * 2 ^ k.val - 2))
    (hl : ∃ k : Fin 4, H.length.width.val = 2 ^ k.val ∧
      H.length.value.val < 2 ^ (8 * 2 ^ k.val - 2)) :
    Nonempty (HeaderEmitResult H) := by
  obtain ⟨ik⟩ := int_writes H.kind hk
  obtain ⟨il⟩ := int_writes H.length hl
  obtain ⟨s, hs, -, -⟩ := seq_new_spec ik.p il.p
  exact ⟨{
    s := s
    Wk := ik.bytes
    Wl := il.bytes
    emitted := Frame.frameHeader_emitter_ok_eff H hnr hlen ik.p il.p ik.emitted il.emitted s hs
    writes := CodecMeaning.seq_writes _ _ ik.writes il.writes s hs
    kind_len := ik.len_eq
    len_len := il.len_eq
    kind_enc := ik.encodes
    len_enc := il.encodes
  }⟩

/-- One call with room for the frame writes it. -/
theorem frame_whole (sh : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (pp : http3.PutPayload) (Wh Wp : Wire.Bytes) (hh : CodecMeaning.Writes HI sh Wh)
    (hp : CodecMeaning.Writes PI pp Wp)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new sh pp = ok put)
    (out : Slice U8) (hroom : Wh.length + Wp.length ≤ out.val.length) :
    Nonempty (EmitWhole FI put (Wh ++ Wp) out) :=
  whole (CodecMeaning.seq_writes _ _ hh hp put hput) out (by simp; omega)

theorem span_some (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (h : sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length) :
    ∃ sl : Slice U8, fictionet_codec.parse.Span.of sp bytes = ok (some sl) ∧
      sl.val = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val) := by
  obtain ⟨o, ho, hos, hov⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
  obtain ⟨sl, rfl⟩ := Option.isSome_iff_exists.mp (hos.mpr h)
  have hsl := hov sl rfl
  simp only [Wire.Span.of, Wire.Span.len] at hsl
  exact ⟨sl, ho, hsl⟩

theorem bytes_put (sl : Slice U8) (pb : fictionet_codec.emit.PutBytes)
    (hpb : fictionet_codec.emit.PutBytes.new sl = ok pb) :
    CodecMeaning.Writes PI (.Bytes pb) sl.val :=
  bytes_writes pb sl.val (CodecMeaning.putBytes_writes sl pb hpb)

theorem width_usize (v : quic.varint.VarInt) :
    (UScalar.cast UScalarTy.Usize v.width).val = v.width.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have : v.width.val < 256 := by scalar_tac
  have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
  omega

/-- The last step of every case: the emitter's writer writes the frame's
octets, which encode it. -/
theorem assemble (f : http3.Frame) (bytes : Slice U8) (F : Http3Spec.Frame)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (Wk Wl : Wire.Bytes) (pp : http3.PutPayload) (Wp : Wire.Bytes)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new s pp = ok put)
    (he : http3.Frame.emitter f bytes = ok (.Ok put))
    (hh : CodecMeaning.Writes HI s (Wk ++ Wl)) (hp : CodecMeaning.Writes PI pp Wp)
    (hvk : Http3Spec.VarintEncoding F.type (octs Wk))
    (hvl : Http3Spec.VarintEncoding Wp.length (octs Wl))
    (hpe : Http3Spec.PayloadEncoding F (octs Wp)) :
    ∃ put, http3.Frame.emitter f bytes = ok (.Ok put) ∧
      ∀ out : Slice U8, Wk.length + Wl.length + Wp.length ≤ out.val.length →
        ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
            (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
          (out' : Slice U8), FI.emit put out = ok ((n, true), put', out') ∧
          n.val = Wk.length + Wl.length + Wp.length ∧ out'.val.length = out.val.length ∧
          Http3Spec.EncodesFrame F (octs (out'.val.take n.val)) := by
  refine ⟨put, he, fun out hroom => ?_⟩
  obtain ⟨w⟩ := frame_whole s pp (Wk ++ Wl) Wp hh hp put hput out (by simp; omega)
  exists w.n, w.e', w.out'
  refine ⟨w.emitted, by rw [w.len_eq, List.length_append, List.length_append], w.out_len, ?_⟩
  rw [w.take_eq]
  exists octs Wk, octs Wl, octs Wp
  refine ⟨hvk, hpe, by simpa using hvl, by simp⟩

/-- Result of `emit_spanned`. -/
structure EmitSpannedResult (f : http3.Frame) (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) where
  sl : Slice U8
  pb : fictionet_codec.emit.PutBytes
  put : fictionet_codec.parse.Seq
    (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload
  val_eq : sl.val = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)
  put_eq : fictionet_codec.emit.PutBytes.new sl = ok pb
  seq_eq : fictionet_codec.parse.Seq.new s (.Bytes pb) = ok put
  emitted : http3.Frame.emitter f bytes = ok (.Ok put)

/-- `Frame::emitter` on a frame whose payload is spanned octets. -/
theorem emit_spanned (f : http3.Frame) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8) (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter f.header = ok (.Ok s))
    (hpl : SpannedPayload f.payload sp)
    (hfits : http3.Payload.fits f.payload f.header.kind.value = ok true)
    (hspan : sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length)
    (hlen : f.header.length.value.val = sp.end.val - sp.start.val) :
    Nonempty (EmitSpannedResult f sp bytes s) := by
  obtain ⟨z, hz, hzv⟩ := span_len_spec sp
  obtain ⟨sl, hsl, hslv⟩ := span_some sp bytes hspan
  obtain ⟨pb, hpb, -⟩ := putBytes_new_spec sl
  obtain ⟨put, hput, -, -⟩ := seq_new_spec s (http3.PutPayload.Bytes pb)
  exact ⟨{
    sl := sl, pb := pb, put := put
    val_eq := hslv, put_eq := hpb, seq_eq := hput
    emitted := emit_spanned_eff f sp bytes sl s hes hpl hfits z hz (by rw [hlen, hzv]) hsl pb hpb put hput
  }⟩

/-- Result of `emit_push`. -/
structure EmitPushResult (f : http3.Frame) (pp : http3.PushPromise) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (p : quic.varint.PutInteger) where
  sl : Slice U8
  pb : fictionet_codec.emit.PutBytes
  q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes
  put : fictionet_codec.parse.Seq
    (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload
  val_eq : sl.val = (bytes.val.drop pp.field_section.start.val).take
      (pp.field_section.end.val - pp.field_section.start.val)
  put_eq : fictionet_codec.emit.PutBytes.new sl = ok pb
  inner_seq : fictionet_codec.parse.Seq.new p pb = ok q
  outer_seq : fictionet_codec.parse.Seq.new s (.PushPromise q) = ok put
  emitted : http3.Frame.emitter f bytes = ok (.Ok put)

/-- `Frame::emitter` on a `PUSH_PROMISE`. -/
theorem emit_push (f : http3.Frame) (pp : http3.PushPromise) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter f.header = ok (.Ok s))
    (hpl : f.payload = .PushPromise pp)
    (hfits : http3.Payload.fits f.payload f.header.kind.value = ok true)
    (p : quic.varint.PutInteger) (hp : quic.varint.VarInt.emitter pp.push_id = ok (.Ok p))
    (hspan : pp.field_section.start.val ≤ pp.field_section.end.val ∧
      pp.field_section.end.val ≤ bytes.val.length)
    (hlen : f.header.length.value.val =
      pp.push_id.width.val + (pp.field_section.end.val - pp.field_section.start.val))
    (hmax : f.header.length.value.val ≤ Usize.max) :
    Nonempty (EmitPushResult f pp bytes s p) := by
  obtain ⟨z, hz, hzv⟩ := span_len_spec pp.field_section
  obtain ⟨sl, hsl, hslv⟩ := span_some pp.field_section bytes hspan
  obtain ⟨pb, hpb, -⟩ := putBytes_new_spec sl
  obtain ⟨q, hq, -, -⟩ := seq_new_spec p pb
  obtain ⟨put, hput, -, -⟩ := seq_new_spec s (http3.PutPayload.PushPromise q)
  have hsum : (core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize pp.push_id.width) z).val =
      pp.push_id.width.val + (pp.field_section.end.val - pp.field_section.start.val) := by
    rw [Library.usize_sat_add_val, width_usize, hzv]
    exact Nat.min_eq_right (by omega)
  have hid := id_then_bytes_ok pp.push_id pp.field_section bytes sl p hp hsl pb hpb q hq
  exact ⟨{
    sl := sl, pb := pb, q := q, put := put
    val_eq := hslv, put_eq := hpb, inner_seq := hq, outer_seq := hput
    emitted := emit_push_eff f pp bytes s hes hpl hfits z hz (by rw [hlen, hsum]) q hid put hput
  }⟩

end Http3Rfc.FrameEmit
