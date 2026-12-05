import Http3Proofs.Lemmas.FrameEmit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # The frame writer against RFC 9114 (sections 7.1, 7.2, 7.2.4, 7.2.8)

`frame_emit_rfc`: take a frame `F` that the spec lets a sender send
(`SendableFrame`), held as an `http3.Frame` whose spans in `bytes` hold
`F`'s octets and whose header length is its payload's length.
`Frame::emitter` gives a writer for it. Given room, the writer writes
octets that encode `F` (`EncodesFrame`): the Type, the Length, and a
payload of exactly the fields of section 7.2 (`PayloadEncoding`,
`SettingsEncoding`).

The statement names the limits of the code beyond the spec: a SETTINGS
payload of at most 2048 octets and 128 parameters, the most the SETTINGS
reader keeps, which the writer reads its octets back with, and
`SETTINGS_ENABLE_CONNECT_PROTOCOL` at most 1, which RFC 9220 section 3
requires. The spec reads RFC 9218's `PRIORITY_UPDATE` types (0xf0700 and
0xf0701) as unknown frames, and this crate writes them by RFC 9218, so the
theorem claims nothing of them. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.StreamEmit Http3Rfc.FrameEmit

namespace Http3Rfc

/-- Octets as the specs read them. -/
local notation "OCTS" l => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) l

/-- The octets of `input` at a span. -/
local notation "SEG" input "," sp => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b))
  (List.take (UScalar.val (fictionet_codec.parse.Span.end sp) - UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) input))

namespace FrameEmit

/-- `assemble`, with the sizes in the header's terms. -/
theorem finish (f : http3.Frame) (bytes : Slice U8) (F : Http3Spec.Frame)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (Wk Wl : Wire.Bytes) (pp : http3.PutPayload) (Wp : Wire.Bytes)
    (he : http3.Frame.emitter f bytes = ok (.Ok ⟨s, pp, false, false, false⟩))
    (hh : CodecMeaning.Writes HI s (Wk ++ Wl)) (hp : CodecMeaning.Writes PI pp Wp)
    (hvk : Http3Spec.VarintEncoding F.type (octs Wk))
    (hvl : Http3Spec.VarintEncoding f.header.length.value.val (octs Wl))
    (hpe : Http3Spec.PayloadEncoding F (octs Wp))
    (hlk : Wk.length = f.header.kind.width.val) (hll : Wl.length = f.header.length.width.val)
    (hlp : Wp.length = f.header.length.value.val) :
    ∃ put, http3.Frame.emitter f bytes = ok (.Ok put) ∧
      ∀ out : Slice U8,
        f.header.kind.width.val + f.header.length.width.val + f.header.length.value.val ≤
          out.val.length →
        ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
            (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
          (out' : Slice U8), FI.emit put out = ok ((n, true), put', out') ∧
          n.val = f.header.kind.width.val + f.header.length.width.val + f.header.length.value.val ∧
          out'.val.length = out.val.length ∧
          Http3Spec.EncodesFrame F (octs (out'.val.take n.val)) := by
  rw [← hlp] at hvl
  obtain ⟨put, h1, h2⟩ := assemble f bytes F s Wk Wl pp Wp he hh hp hvk hvl hpe
  refine ⟨put, h1, fun out hroom => ?_⟩
  obtain ⟨n, put', out', a, b, c, d⟩ := h2 out (by omega)
  exact ⟨n, put', out', a, by omega, c, d⟩

/-- A variable-length integer of a width QUIC permits takes one to eight
octets. -/
theorem width_one_eight (v : quic.varint.VarInt)
    (hv : ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) :
    1 ≤ v.width.val ∧ v.width.val ≤ 8 := by
  obtain ⟨k, hw, -⟩ := hv
  rw [hw]
  fin_cases k <;> simp

theorem seg_len (input : List U8) (sp : fictionet_codec.parse.Span)
    (h : sp.end.val ≤ input.length) :
    (SEG input, sp).length = sp.end.val - sp.start.val := by
  simp only [List.length_map, List.length_take, List.length_drop]
  omega

theorem nodup_of (ps : List Http3Spec.Setting) (h : Http3Spec.hasDup (ps.map (·.id)) = false) :
    (ps.map Http3Spec.Setting.id).Nodup := by
  by_contra hn
  have := (SettingsSpec.hasDup_iff _).mpr hn
  rw [show (ps.map Http3Spec.Setting.id) = ps.map (·.id) from rfl, h] at this
  cases this

end FrameEmit

/-- RFC 9114 sections 7.1, 7.2, 7.2.4 and 7.2.8. For a frame `F` a sender
may send (`SendableFrame`, of a type other than RFC 9218's), held as `f`:
its header's type is `F`'s, both header integers have widths QUIC
permits, its payload's spans in `bytes` hold `F`'s octets (for SETTINGS,
octets that encode `F`'s parameters, within the reader's limits and RFC
9220's), and its header length is the payload's length. Then
`Frame::emitter f bytes` gives a writer, and the writer, given room for
the frame, writes the whole frame in one call, and the octets it writes
encode `F` (`EncodesFrame`). -/
theorem frame_emit_rfc (f : http3.Frame) (bytes : Slice U8) (F : Http3Spec.Frame)
    (hsend : Http3Spec.SendableFrame F)
    (htype : f.header.kind.value.val = F.type)
    (hpri : F.type ≠ 984832 ∧ F.type ≠ 984833)
    (hk : ∃ k : Fin 4, f.header.kind.width.val = 2 ^ k.val ∧
      f.header.kind.value.val < 2 ^ (8 * 2 ^ k.val - 2))
    (hl : ∃ k : Fin 4, f.header.length.width.val = 2 ^ k.val ∧
      f.header.length.value.val < 2 ^ (8 * 2 ^ k.val - 2))
    (hmax : f.header.length.value.val ≤ Usize.max)
    (hmeans : match f.payload, F with
      | .Data sp, .data d => sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length ∧
          d = (SEG bytes.val, sp) ∧ f.header.length.value.val = d.length
      | .Headers sp, .headers d => sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length ∧
          d = (SEG bytes.val, sp) ∧ f.header.length.value.val = d.length
      | .CancelPush v, .cancelPush n => n = v.value.val ∧
          (∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) ∧
          f.header.length.value.val = v.width.val
      | .Settings st, .settings ps => st.entries.span.start.val ≤ st.entries.span.end.val ∧
          st.entries.span.end.val ≤ bytes.val.length ∧
          Http3Spec.SettingsEncoding ps (SEG bytes.val, st.entries.span) ∧
          ps.length = st.entries.count.val ∧
          f.header.length.value.val = (SEG bytes.val, st.entries.span).length ∧
          f.header.length.value.val ≤ 2048 ∧ ps.length ≤ 128 ∧
          (∀ x ∈ ps, ¬ (x.id = 8 ∧ 1 < x.value))
      | .PushPromise pp, .pushPromise n d => n = pp.push_id.value.val ∧
          (∃ k : Fin 4, pp.push_id.width.val = 2 ^ k.val ∧
            pp.push_id.value.val < 2 ^ (8 * 2 ^ k.val - 2)) ∧
          pp.field_section.start.val ≤ pp.field_section.end.val ∧
          pp.field_section.end.val ≤ bytes.val.length ∧
          d = (SEG bytes.val, pp.field_section) ∧
          f.header.length.value.val = pp.push_id.width.val + d.length
      | .Goaway v, .goaway n => n = v.value.val ∧
          (∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) ∧
          f.header.length.value.val = v.width.val
      | .MaxPushId v, .maxPushId n => n = v.value.val ∧
          (∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2)) ∧
          f.header.length.value.val = v.width.val
      | .Unknown sp, .unknown _ d => sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length ∧
          d = (SEG bytes.val, sp) ∧ f.header.length.value.val = d.length
      | _, _ => False) :
    ∃ put, http3.Frame.emitter f bytes = ok (.Ok put) ∧
      ∀ out : Slice U8,
        f.header.kind.width.val + f.header.length.width.val + f.header.length.value.val ≤
          out.val.length →
        ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
            (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
          (out' : Slice U8),
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
              quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit)
            http3.PutPayload.Insts.Fictionet_codecEmitEmit).emit put out =
            ok ((n, true), put', out') ∧
          n.val = f.header.kind.width.val + f.header.length.width.val + f.header.length.value.val ∧
          out'.val.length = out.val.length ∧
          Http3Spec.EncodesFrame F (OCTS (out'.val.take n.val)) := by
  rcases f with ⟨H, pl⟩
  cases pl <;> cases F <;> simp only at hmeans
  -- DATA
  · rename_i sp d
    obtain ⟨h1, h2, hd, hL⟩ := hmeans
    have hkv : H.kind.value = 0#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; rfl) (by
        rw [htype]; intro ho
        simp [Frame.OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
          Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
          Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits (.Data sp) H.kind.value = ok true := by
      simp [http3.Payload.fits, hkv]
    obtain ⟨sl, hslv, he⟩ := emit_spanned H _ sp bytes s hes (Or.inl rfl) hfits ⟨h1, h2⟩
      (by rw [hL, hd, FrameEmit.seg_len _ _ h2])
    refine FrameEmit.finish ⟨H, .Data sp⟩ bytes (.data d) s Wk Wl _ sl.val he hh (bytes_put sl)
      (by rw [← htype]; exact hvk) hvl ?_ hlk hll ?_
    · show octs sl.val = d
      rw [hslv, hd]
    · rw [hslv, hL, hd]; simp only [List.length_map]
  -- HEADERS
  · rename_i sp d
    obtain ⟨h1, h2, hd, hL⟩ := hmeans
    have hkv : H.kind.value = 1#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; rfl) (by
        rw [htype]; intro ho
        simp [Frame.OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
          Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
          Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits (.Headers sp) H.kind.value = ok true := by
      simp [http3.Payload.fits, hkv]
    obtain ⟨sl, hslv, he⟩ := emit_spanned H _ sp bytes s hes (Or.inr (Or.inl rfl)) hfits ⟨h1, h2⟩
      (by rw [hL, hd, FrameEmit.seg_len _ _ h2])
    refine FrameEmit.finish ⟨H, .Headers sp⟩ bytes (.headers d) s Wk Wl _ sl.val he hh
      (bytes_put sl) (by rw [← htype]; exact hvk) hvl ?_ hlk hll ?_
    · show octs sl.val = d
      rw [hslv, hd]
    · rw [hslv, hL, hd]; simp only [List.length_map]
  -- CANCEL_PUSH
  · rename_i v n
    obtain ⟨hn, hv, hL⟩ := hmeans
    have hkv : H.kind.value = 3#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    have hw := FrameEmit.width_one_eight v hv
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; rfl) (fun _ => by rw [hL]; exact hw) hk hl
    have hfits : http3.Payload.fits (.CancelPush v) H.kind.value = ok true := by
      simp [http3.Payload.fits, hkv]
    obtain ⟨p, W, hp, hpw, hpl, hpv⟩ := int_writes v hv
    have he := emit_one H _ v bytes s hes (Or.inl rfl) hfits p hp hL
    refine FrameEmit.finish ⟨H, .CancelPush v⟩ bytes (.cancelPush n) s Wk Wl _ W he hh
      (id_writes p W hpw) (by rw [← htype]; exact hvk) hvl ?_ hlk hll (by rw [hpl, hL])
    show Http3Spec.VarintEncoding n (octs W)
    rw [hn]; exact hpv
  -- SETTINGS
  · rename_i st ps
    obtain ⟨h1, h2, henc, hcount, hL, h2048, h128, h8⟩ := hmeans
    obtain ⟨-, hdup, hres⟩ := hsend
    have hkv : H.kind.value = 4#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; rfl) (by
        rw [htype]; intro ho
        simp [Frame.OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
          Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
          Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits (.Settings st) H.kind.value = ok true := by
      simp [http3.Payload.fits, hkv]
    rw [FrameEmit.seg_len _ _ h2] at hL
    obtain ⟨sl, hslv, hse⟩ := SettingsEmit.settings_emitter_ok st bytes ⟨h1, h2⟩ ps henc
      (fun x hx => ⟨hres x hx, h8 x hx⟩) (FrameEmit.nodup_of ps hdup) hcount h128 (by omega)
    have he := emit_settings H st bytes s hes hfits sl hse hL
    refine FrameEmit.finish ⟨H, .Settings st⟩ bytes (.settings ps) s Wk Wl _ sl.val he hh
      (bytes_put sl) (by rw [← htype]; exact hvk) hvl ?_ hlk hll ?_
    · show Http3Spec.SettingsEncoding ps (octs sl.val)
      rw [hslv]; exact henc
    · rw [hslv, hL]; simp only [List.length_take, List.length_drop]; omega
  -- PUSH_PROMISE
  · rename_i pp n d
    obtain ⟨hn, hv, h1, h2, hd, hL⟩ := hmeans
    have hkv : H.kind.value = 5#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; rfl) (by
        rw [htype]; intro ho
        simp [Frame.OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
          Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
          Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits (.PushPromise pp) H.kind.value = ok true := by
      simp [http3.Payload.fits, hkv]
    obtain ⟨p, W, hp, hpw, hpl, hpv⟩ := int_writes pp.push_id hv
    rw [hd, FrameEmit.seg_len _ _ h2] at hL
    obtain ⟨sl, hslv, he⟩ := emit_push H pp bytes s hes hfits p hp ⟨h1, h2⟩ hL hmax
    have hw := promise_writes _ (W ++ sl.val)
      (CodecMeaning.seq_writes _ _ hpw (CodecMeaning.putBytes_writes sl ⟨sl⟩ rfl) _ rfl)
    refine FrameEmit.finish ⟨H, .PushPromise pp⟩ bytes (.pushPromise n d) s Wk Wl _ _ he hh hw
      (by rw [← htype]; exact hvk) hvl ?_ hlk hll ?_
    · refine ⟨octs W, by rw [hn]; exact hpv, ?_⟩
      rw [octs_append, hslv, hd]
    · rw [List.length_append, hpl, hslv, hL]; simp only [List.length_take, List.length_drop]; omega
  -- GOAWAY
  · rename_i v n
    obtain ⟨hn, hv, hL⟩ := hmeans
    have hkv : H.kind.value = 7#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    have hw := FrameEmit.width_one_eight v hv
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; rfl) (fun _ => by rw [hL]; exact hw) hk hl
    have hfits : http3.Payload.fits (.Goaway v) H.kind.value = ok true := by
      simp [http3.Payload.fits, hkv]
    obtain ⟨p, W, hp, hpw, hpl, hpv⟩ := int_writes v hv
    have he := emit_one H _ v bytes s hes (Or.inr (Or.inl rfl)) hfits p hp hL
    refine FrameEmit.finish ⟨H, .Goaway v⟩ bytes (.goaway n) s Wk Wl _ W he hh
      (id_writes p W hpw) (by rw [← htype]; exact hvk) hvl ?_ hlk hll (by rw [hpl, hL])
    show Http3Spec.VarintEncoding n (octs W)
    rw [hn]; exact hpv
  -- MAX_PUSH_ID
  · rename_i v n
    obtain ⟨hn, hv, hL⟩ := hmeans
    have hkv : H.kind.value = 13#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    have hw := FrameEmit.width_one_eight v hv
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; rfl) (fun _ => by rw [hL]; exact hw) hk hl
    have hfits : http3.Payload.fits (.MaxPushId v) H.kind.value = ok true := by
      simp [http3.Payload.fits, hkv]
    obtain ⟨p, W, hp, hpw, hpl, hpv⟩ := int_writes v hv
    have he := emit_one H _ v bytes s hes (Or.inr (Or.inr rfl)) hfits p hp hL
    refine FrameEmit.finish ⟨H, .MaxPushId v⟩ bytes (.maxPushId n) s Wk Wl _ W he hh
      (id_writes p W hpw) (by rw [← htype]; exact hvk) hvl ?_ hlk hll (by rw [hpl, hL])
    show Http3Spec.VarintEncoding n (octs W)
    rw [hn]; exact hpv
  -- unknown types
  · rename_i sp t d
    obtain ⟨h1, h2, hd, hL⟩ := hmeans
    obtain ⟨-, hnr, hnd⟩ := hsend
    simp only [Http3Spec.Frame.type] at htype hpri
    obtain ⟨hp1, hp2⟩ := hpri
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H
      (by rw [htype]; exact hnr)
      (by
        rw [htype]; intro ho
        exfalso
        rcases ho with h | h | h <;> subst h <;> simp [Http3Spec.isDefinedFrameType,
          Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.goaway,
          Http3Spec.FrameType.maxPushId] at hnd) hk hl
    have hfits : http3.Payload.fits (.Unknown sp) H.kind.value = ok true := by
      simp only [http3.Payload.fits, known_kind_rfc, htype, hnr, hnd, bind_ok]
      simp [hp1, hp2]
    obtain ⟨sl, hslv, he⟩ := emit_spanned H _ sp bytes s hes (Or.inr (Or.inr rfl)) hfits ⟨h1, h2⟩
      (by rw [hL, hd, FrameEmit.seg_len _ _ h2])
    refine FrameEmit.finish ⟨H, .Unknown sp⟩ bytes (.unknown t d) s Wk Wl _ sl.val he hh
      (bytes_put sl) (by rw [← htype]; exact hvk) hvl ?_ hlk hll ?_
    · exact ⟨hnd, hnr, by rw [hslv, hd]⟩
    · rw [hslv, hL, hd]; simp only [List.length_map]

#print axioms Http3Rfc.frame_emit_rfc

end Http3Rfc
