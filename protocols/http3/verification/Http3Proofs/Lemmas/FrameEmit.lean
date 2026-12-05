import Http3Proofs.Lemmas.StreamEmit
import Http3Proofs.Lemmas.SettingsEmit
import Http3Proofs.Lemmas.FrameSteps

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Writing a frame (RFC 9114 sections 7.1, 7.2)

`Frame::emitter` against `Http3Spec.EncodesFrame`: for a frame the spec lets
a sender send (`SendableFrame`), represented by a `Frame` whose spans hold
its octets and whose header length is its payload's, the emitter gives a
writer that writes an encoding of it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.PutInt Http3Rfc.StreamEmit

namespace Http3Rfc.FrameEmit

/-- The writer of a frame header. -/
noncomputable abbrev HI := fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
  quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit

/-- The writer of a payload. -/
noncomputable abbrev PI := http3.PutPayload.Insts.Fictionet_codecEmitEmit

/-- The writer of a frame. -/
noncomputable abbrev FI := fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit HI PI

theorem bytes_writes (pb : fictionet_codec.emit.PutBytes) (W : Wire.Bytes)
    (h : CodecMeaning.Writes fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit pb W) :
    CodecMeaning.Writes PI (.Bytes pb) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ p, e = .Bytes p ∧
    CodecMeaning.Writes fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit p W) ?_ ⟨pb, rfl, h⟩
  rintro e W ⟨p, rfl, hp⟩ out
  obtain ⟨n, done, e', out', h1, h2, h3, h4, h5⟩ := hp.step out
  refine ⟨n, done, .Bytes e', out', ?_, h2, h3, h4, ⟨e', rfl, h5⟩⟩
  simp only [PI, http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  rw [show fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit p out = _ from h1]
  simp only [bind_ok, uncurry_apply_pair]

theorem id_writes (p : quic.varint.PutInteger) (W : Wire.Bytes)
    (h : CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) :
    CodecMeaning.Writes PI (.Id p) W := by
  refine CodecMeaning.writes_of_step (fun e W => ∃ p, e = .Id p ∧
    CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W) ?_ ⟨p, rfl, h⟩
  rintro e W ⟨p, rfl, hp⟩ out
  obtain ⟨n, done, e', out', h1, h2, h3, h4, h5⟩ := hp.step out
  refine ⟨n, done, .Id e', out', ?_, h2, h3, h4, ⟨e', rfl, h5⟩⟩
  simp only [PI, http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  rw [show quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit.emit p out = _ from h1]
  simp only [bind_ok, uncurry_apply_pair]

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
  obtain ⟨n, done, e', out', h1, h2, h3, h4, h5⟩ := hs.step out
  refine ⟨n, done, .PushPromise e', out', ?_, h2, h3, h4, ⟨e', rfl, h5⟩⟩
  simp only [PI, http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  rw [show fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ s out = _ from h1]
  simp only [bind_ok, uncurry_apply_pair]

/-- The writer of a frame header whose type is not reserved by HTTP/2 and
whose length is one HTTP/3 permits for its type. -/
theorem header_emit (H : http3.FrameHeader)
    (hnr : Http3Spec.isReservedH2FrameType H.kind.value.val = false)
    (hlen : Frame.OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)
    (hk : ∃ k : Fin 4, H.kind.width.val = 2 ^ k.val ∧ H.kind.value.val < 2 ^ (8 * 2 ^ k.val - 2))
    (hl : ∃ k : Fin 4, H.length.width.val = 2 ^ k.val ∧
      H.length.value.val < 2 ^ (8 * 2 ^ k.val - 2)) :
    ∃ s Wk Wl, http3.FrameHeader.emitter H = ok (.Ok s) ∧ CodecMeaning.Writes HI s (Wk ++ Wl) ∧
      Wk.length = H.kind.width.val ∧ Wl.length = H.length.width.val ∧
      Http3Spec.VarintEncoding H.kind.value.val (octs Wk) ∧
      Http3Spec.VarintEncoding H.length.value.val (octs Wl) := by
  obtain ⟨pk, Wk, hek, hwk, hlk, hvk⟩ := int_writes H.kind hk
  obtain ⟨pl, Wl, hel, hwl, hll, hvl⟩ := int_writes H.length hl
  let s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger :=
    { first := pk, second := pl, on_second := false, given := false, ended := false }
  have hs : fictionet_codec.parse.Seq.new pk pl = ok s := rfl
  have h1 : Frame.FPI.first H.kind = ok (.Ok ()) := by rw [Frame.header_first, hnr]; rfl
  have h2 : Frame.FPI.second H.kind H.length = ok (.Ok ()) := by
    rw [Frame.header_second]
    have : ¬ (Frame.OneInt H.kind.value.val ∧ ¬ (1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)) :=
      fun ⟨ho, hn⟩ => hn (hlen ho)
    simp only [this, ↓reduceIte]
  refine ⟨s, Wk, Wl, ?_, CodecMeaning.seq_writes _ _ hwk hwl s hs, hlk, hll, hvk, hvl⟩
  simp only [Frame.FPI] at h1 h2
  simp only [http3.FrameHeader.emitter, http3.pair_emitter,
    http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.parts, bind_ok, uncurry_apply_pair,
    h1, h2, Library.result_branch_ok, hek, hel, hs]

/-- One call with room for the frame writes it. -/
theorem frame_whole (sh : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (pp : http3.PutPayload) (Wh Wp : Wire.Bytes) (hh : CodecMeaning.Writes HI sh Wh)
    (hp : CodecMeaning.Writes PI pp Wp)
    (out : Slice U8) (hroom : Wh.length + Wp.length ≤ out.val.length) :
    ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
        (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
      (out' : Slice U8), FI.emit ⟨sh, pp, false, false, false⟩ out = ok ((n, true), put', out') ∧
      n.val = Wh.length + Wp.length ∧ out'.val.length = out.val.length ∧
      out'.val.take n.val = Wh ++ Wp := by
  obtain ⟨n, e', out', h1, hn, hl, ht⟩ :=
    whole (CodecMeaning.seq_writes _ _ hh hp ⟨sh, pp, false, false, false⟩ rfl) out (by simp; omega)
  exact ⟨n, e', out', h1, by rw [hn]; simp, hl, ht⟩

theorem usize_sat_sub (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

theorem cast64 (z : Usize) : (UScalar.cast .U64 z).val = z.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have : z.val ≤ Usize.max := by scalar_tac
  have : Usize.max ≤ 2 ^ 64 - 1 := by
    cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.numBits, *]
  have h64 : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
  rw [h64]
  omega

theorem span_len (sp : fictionet_codec.parse.Span) :
    ∃ z : Usize, fictionet_codec.parse.Span.len sp = ok z ∧ z.val = sp.end.val - sp.start.val :=
  ⟨_, rfl, usize_sat_sub _ _⟩


theorem u64_bne (x y : U64) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem span_some (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (h : sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length) :
    ∃ sl : Slice U8, fictionet_codec.parse.Span.of sp bytes = ok (some sl) ∧
      sl.val = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val) := by
  obtain ⟨o, ho, hos, hov⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
  obtain ⟨sl, rfl⟩ := Option.isSome_iff_exists.mp (hos.mpr h)
  have hsl := hov sl rfl
  simp only [Wire.Span.of, Wire.Span.len] at hsl
  exact ⟨sl, ho, hsl⟩

theorem bytes_put (sl : Slice U8) :
    CodecMeaning.Writes PI (.Bytes ⟨sl⟩) sl.val :=
  bytes_writes ⟨sl⟩ sl.val (CodecMeaning.putBytes_writes sl ⟨sl⟩ rfl)

/-- The last step of every case: the emitter's writer writes the frame's
octets, which encode it. -/
theorem assemble (f : http3.Frame) (bytes : Slice U8) (F : Http3Spec.Frame)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (Wk Wl : Wire.Bytes) (pp : http3.PutPayload) (Wp : Wire.Bytes)
    (he : http3.Frame.emitter f bytes = ok (.Ok ⟨s, pp, false, false, false⟩))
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
  refine ⟨_, he, fun out hroom => ?_⟩
  obtain ⟨n, put', out', h1, hn, hl, ht⟩ := frame_whole s pp (Wk ++ Wl) Wp hh hp out
    (by simp; omega)
  refine ⟨n, put', out', h1, by rw [hn]; simp, hl, ?_⟩
  rw [ht]
  refine ⟨octs Wk, octs Wl, octs Wp, hvk, hpe, by simpa using hvl, by simp⟩

theorem size_check (H : http3.FrameHeader) (z : Usize) (h : H.length.value.val = z.val) :
    (H.length.value != UScalar.cast .U64 z) = false := by
  rw [u64_bne, cast64, h]; simp

/-- `Frame::emitter` on a frame whose payload is spanned octets. -/
theorem emit_spanned (H : http3.FrameHeader) (pl : http3.Payload) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8) (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter H = ok (.Ok s))
    (hpl : pl = .Data sp ∨ pl = .Headers sp ∨ pl = .Unknown sp)
    (hfits : http3.Payload.fits pl H.kind.value = ok true)
    (hspan : sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length)
    (hlen : H.length.value.val = sp.end.val - sp.start.val) :
    ∃ sl : Slice U8, sl.val = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val) ∧
      http3.Frame.emitter ⟨H, pl⟩ bytes = ok (.Ok ⟨s, .Bytes ⟨sl⟩, false, false, false⟩) := by
  obtain ⟨z, hz, hzv⟩ := span_len sp
  obtain ⟨sl, hsl, hslv⟩ := span_some sp bytes hspan
  have hb := size_check H z (by rw [hlen, hzv])
  refine ⟨sl, hslv, ?_⟩
  rcases hpl with rfl | rfl | rfl <;>
  simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte,
    http3.Payload.size, hz, lift, hb, Bool.false_eq_true, hsl, core.option.Option.ok_or,
    fictionet_codec.emit.PutBytes.new, fictionet_codec.parse.Seq.new]

/-- `Frame::emitter` on a frame whose payload is one integer. -/
theorem emit_one (H : http3.FrameHeader) (pl : http3.Payload) (v : quic.varint.VarInt)
    (bytes : Slice U8) (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter H = ok (.Ok s))
    (hpl : pl = .CancelPush v ∨ pl = .Goaway v ∨ pl = .MaxPushId v)
    (hfits : http3.Payload.fits pl H.kind.value = ok true)
    (p : quic.varint.PutInteger) (hp : quic.varint.VarInt.emitter v = ok (.Ok p))
    (hlen : H.length.value.val = v.width.val) :
    http3.Frame.emitter ⟨H, pl⟩ bytes = ok (.Ok ⟨s, .Id p, false, false, false⟩) := by
  have hw : (UScalar.cast UScalarTy.Usize v.width).val = v.width.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have : v.width.val < 256 := by scalar_tac
    have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
    omega
  have hb := size_check H (UScalar.cast UScalarTy.Usize v.width) (by rw [hlen, hw])
  rcases hpl with rfl | rfl | rfl <;>
  simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte,
    http3.Payload.size, quic.varint.VarInt.size, lift, hb, Bool.false_eq_true, hp,
    fictionet_codec.parse.Seq.new]

theorem width_usize (v : quic.varint.VarInt) :
    (UScalar.cast UScalarTy.Usize v.width).val = v.width.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have : v.width.val < 256 := by scalar_tac
  have : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])
  omega

/-- `Frame::emitter` on a SETTINGS frame. -/
theorem emit_settings (H : http3.FrameHeader) (st : http3.Settings) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter H = ok (.Ok s))
    (hfits : http3.Payload.fits (.Settings st) H.kind.value = ok true)
    (sl : Slice U8) (hsl : http3.Settings.emitter st bytes = ok (.Ok ⟨sl⟩))
    (hlen : H.length.value.val = st.entries.span.end.val - st.entries.span.start.val) :
    http3.Frame.emitter ⟨H, .Settings st⟩ bytes = ok (.Ok ⟨s, .Bytes ⟨sl⟩, false, false, false⟩) := by
  obtain ⟨z, hz, hzv⟩ := span_len st.entries.span
  have hb := size_check H z (by rw [hlen, hzv])
  simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte,
    http3.Payload.size, http3.Settings.size, hz, lift, hb, Bool.false_eq_true, hsl,
    fictionet_codec.parse.Seq.new]

/-- `Frame::emitter` on a `PUSH_PROMISE`. -/
theorem emit_push (H : http3.FrameHeader) (pp : http3.PushPromise) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter H = ok (.Ok s))
    (hfits : http3.Payload.fits (.PushPromise pp) H.kind.value = ok true)
    (p : quic.varint.PutInteger) (hp : quic.varint.VarInt.emitter pp.push_id = ok (.Ok p))
    (hspan : pp.field_section.start.val ≤ pp.field_section.end.val ∧
      pp.field_section.end.val ≤ bytes.val.length)
    (hlen : H.length.value.val =
      pp.push_id.width.val + (pp.field_section.end.val - pp.field_section.start.val))
    (hmax : H.length.value.val ≤ Usize.max) :
    ∃ sl : Slice U8, sl.val = (bytes.val.drop pp.field_section.start.val).take
        (pp.field_section.end.val - pp.field_section.start.val) ∧
      http3.Frame.emitter ⟨H, .PushPromise pp⟩ bytes =
        ok (.Ok ⟨s, .PushPromise ⟨p, ⟨sl⟩, false, false, false⟩, false, false, false⟩) := by
  obtain ⟨z, hz, hzv⟩ := span_len pp.field_section
  obtain ⟨sl, hsl, hslv⟩ := span_some pp.field_section bytes hspan
  have hsum : (core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize pp.push_id.width) z).val =
      pp.push_id.width.val + (pp.field_section.end.val - pp.field_section.start.val) := by
    rw [Library.usize_sat_add_val, width_usize, hzv]
    exact Nat.min_eq_right (by omega)
  have hb := size_check H _ (by rw [hlen, hsum])
  refine ⟨sl, hslv, ?_⟩
  simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte,
    http3.Payload.size, http3.PushPromise.size, quic.varint.VarInt.size, hz, lift, hb,
    Bool.false_eq_true, http3.PushPromise.emitter, http3.id_then_bytes, hp, hsl,
    core.option.Option.ok_or, fictionet_codec.emit.PutBytes.new, fictionet_codec.parse.Seq.new]

end Http3Rfc.FrameEmit
