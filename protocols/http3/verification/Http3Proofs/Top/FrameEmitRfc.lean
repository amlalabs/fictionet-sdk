import Http3Proofs.Lemmas.FrameEmit

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # The frame writer against RFC 9114 (sections 7.1, 7.2, 7.2.4, 7.2.8)

`frame_emit_rfc`: take a frame `F` that the spec lets a sender send
(`SendableFrame`), held as an `http3.Frame` whose spans in `bytes` hold
`F`'s octets and whose header length is its payload's length. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.StreamEmit Http3Rfc.FrameEmit Http3Rfc.Kinds

namespace Http3Rfc

/-- Octets as the specs read it. -/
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
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new s pp = ok put)
    (he : http3.Frame.emitter f bytes = ok (.Ok put))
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
  obtain ⟨put', h1, h2⟩ := assemble f bytes F s Wk Wl pp Wp put hput he hh hp hvk hvl hpe
  refine ⟨put', h1, fun out hroom => ?_⟩
  have hstep := h2 out (by omega)
  casesm* ∃ _, _
  casesm* _ ∧ _
  rename_i n put'' out' ha hb hc hd
  exists n, put'', out'
  exact ⟨ha, by omega, hc, hd⟩

/-- A variable-length integer of a width QUIC permits takes one to eight octets. -/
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

/-- Named unpack of the SETTINGS `hmeans` branch of `frame_emit_rfc`. -/
structure SettingsMeans (f : http3.Frame) (st : http3.Settings) (bytes : Slice U8)
    (ps : List Http3Spec.Setting) : Prop where
  start_le : st.entries.span.start.val ≤ st.entries.span.end.val
  end_le : st.entries.span.end.val ≤ bytes.val.length
  enc : Http3Spec.SettingsEncoding ps (SEG bytes.val, st.entries.span)
  count_eq : ps.length = st.entries.count.val
  len_eq : f.header.length.value.val = (SEG bytes.val, st.entries.span).length
  len_le : f.header.length.value.val ≤ 2048
  max_count : ps.length ≤ 128
  connect_ok : ∀ x ∈ ps, ¬ (x.id = 8 ∧ 1 < x.value)

/-- Named unpack of the PUSH_PROMISE `hmeans` branch of `frame_emit_rfc`. -/
structure PushMeans (f : http3.Frame) (pp : http3.PushPromise) (bytes : Slice U8)
    (n : Nat) (d : Http3Spec.Bytes) : Prop where
  id_eq : n = pp.push_id.value.val
  id_valid : ∃ k : Fin 4, pp.push_id.width.val = 2 ^ k.val ∧
    pp.push_id.value.val < 2 ^ (8 * 2 ^ k.val - 2)
  start_le : pp.field_section.start.val ≤ pp.field_section.end.val
  end_le : pp.field_section.end.val ≤ bytes.val.length
  data_eq : d = (SEG bytes.val, pp.field_section)
  len_eq : f.header.length.value.val = pp.push_id.width.val + d.length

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
  cases hpl : f.payload <;> cases F <;> simp only [hpl] at hmeans
  -- DATA
  · rename_i sp d
    obtain ⟨h1, h2, hd, hL⟩ := hmeans
    have hkv : f.header.kind.value = 0#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; rfl) (by
      rw [htype]; intro ho
      simp [OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
        Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
        Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_data, hkv]; simp
    obtain ⟨es⟩ := emit_spanned f sp bytes he.s he.emitted (.data hpl) hfits ⟨h1, h2⟩
      (by rw [hL, hd, FrameEmit.seg_len _ _ h2])
    refine FrameEmit.finish f bytes (.data d) he.s he.Wk he.Wl (.Bytes es.pb) es.sl.val es.put
      es.seq_eq es.emitted he.writes (bytes_put es.sl es.pb es.put_eq)
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len ?_
    · show octs es.sl.val = d
      rw [es.val_eq, hd]
    · rw [es.val_eq, hL, hd]; simp only [List.length_map]
  -- HEADERS
  · rename_i sp d
    obtain ⟨h1, h2, hd, hL⟩ := hmeans
    have hkv : f.header.kind.value = 1#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; rfl) (by
      rw [htype]; intro ho
      simp [OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
        Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
        Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_headers, hkv]; simp
    obtain ⟨es⟩ := emit_spanned f sp bytes he.s he.emitted (.headers hpl) hfits ⟨h1, h2⟩
      (by rw [hL, hd, FrameEmit.seg_len _ _ h2])
    refine FrameEmit.finish f bytes (.headers d) he.s he.Wk he.Wl (.Bytes es.pb) es.sl.val es.put
      es.seq_eq es.emitted he.writes (bytes_put es.sl es.pb es.put_eq)
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len ?_
    · show octs es.sl.val = d
      rw [es.val_eq, hd]
    · rw [es.val_eq, hL, hd]; simp only [List.length_map]
  -- CANCEL_PUSH
  · rename_i v n
    obtain ⟨hn, hv, hL⟩ := hmeans
    have hkv : f.header.kind.value = 3#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    have hw := FrameEmit.width_one_eight v hv
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; rfl) (fun _ => by rw [hL]; exact hw) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_cancelPush, hkv]; simp
    obtain ⟨iv⟩ := int_writes v hv
    obtain ⟨put, hput, -, -⟩ := seq_new_spec he.s (http3.PutPayload.Id iv.p)
    have hem := emit_one_eff f v bytes he.s he.emitted (.cancelPush hpl) hfits
      (by rw [hL, width_usize]) iv.p iv.emitted put hput
    refine FrameEmit.finish f bytes (.cancelPush n) he.s he.Wk he.Wl (.Id iv.p) iv.bytes put
      hput hem he.writes (id_writes iv.p iv.bytes iv.writes)
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len (by rw [iv.len_eq, hL])
    show Http3Spec.VarintEncoding n (octs iv.bytes)
    rw [hn]; exact iv.encodes
  -- SETTINGS
  · rename_i st ps
    have sm : FrameEmit.SettingsMeans f st bytes ps := by
      casesm* _ ∧ _
      exact {
        start_le := by assumption, end_le := by assumption, enc := by assumption
        count_eq := by assumption, len_eq := by assumption, len_le := by assumption
        max_count := by assumption, connect_ok := by assumption
      }
    obtain ⟨-, hdup, hres⟩ := hsend
    have hkv : f.header.kind.value = 4#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; rfl) (by
      rw [htype]; intro ho
      simp [OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
        Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
        Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_settings, hkv]; simp
    have hL := sm.len_eq
    rw [FrameEmit.seg_len _ _ sm.end_le] at hL
    have hlen_le := sm.len_le
    obtain ⟨se⟩ := SettingsEmit.settings_emitter_ok st bytes ⟨sm.start_le, sm.end_le⟩ ps sm.enc
      (fun x hx => ⟨hres x hx, sm.connect_ok x hx⟩) (FrameEmit.nodup_of ps hdup) sm.count_eq
      sm.max_count (by omega)
    obtain ⟨z, hz, hzv⟩ := span_len_spec st.entries.span
    obtain ⟨put, hput, -, -⟩ := seq_new_spec he.s (http3.PutPayload.Bytes se.pb)
    have hem := emit_settings_eff f st bytes he.s he.emitted hpl hfits z hz (by rw [hL, hzv])
      se.pb se.emitted put hput
    refine FrameEmit.finish f bytes (.settings ps) he.s he.Wk he.Wl (.Bytes se.pb) se.sl.val put
      hput hem he.writes (bytes_put se.sl se.pb se.put_eq)
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len ?_
    · show Http3Spec.SettingsEncoding ps (octs se.sl.val)
      rw [se.val_eq]; exact sm.enc
    · rw [se.val_eq, hL]; simp only [List.length_take, List.length_drop]; omega
  -- PUSH_PROMISE
  · rename_i pp n d
    have pm : FrameEmit.PushMeans f pp bytes n d := by
      casesm* _ ∧ _
      exact {
        id_eq := by assumption, id_valid := by assumption, start_le := by assumption
        end_le := by assumption, data_eq := by assumption, len_eq := by assumption
      }
    have hkv : f.header.kind.value = 5#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; rfl) (by
      rw [htype]; intro ho
      simp [OneInt, Http3Spec.Frame.type, Http3Spec.FrameType.data,
        Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
        Http3Spec.FrameType.pushPromise] at ho) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_pushPromise, hkv]; simp
    obtain ⟨iv⟩ := int_writes pp.push_id pm.id_valid
    have hL := pm.len_eq
    rw [pm.data_eq, FrameEmit.seg_len _ _ pm.end_le] at hL
    obtain ⟨ep⟩ := emit_push f pp bytes he.s he.emitted hpl hfits iv.p iv.emitted
      ⟨pm.start_le, pm.end_le⟩ hL hmax
    have hw := promise_writes ep.q (iv.bytes ++ ep.sl.val)
      (CodecMeaning.seq_writes _ _ iv.writes (CodecMeaning.putBytes_writes ep.sl ep.pb ep.put_eq)
        ep.q ep.inner_seq)
    refine FrameEmit.finish f bytes (.pushPromise n d) he.s he.Wk he.Wl (.PushPromise ep.q)
      (iv.bytes ++ ep.sl.val) ep.put ep.outer_seq ep.emitted he.writes hw
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len ?_
    · refine ⟨octs iv.bytes, by rw [pm.id_eq]; exact iv.encodes, ?_⟩
      rw [octs_append, ep.val_eq, pm.data_eq]
    · rw [List.length_append, iv.len_eq, ep.val_eq, hL]
      simp only [List.length_take, List.length_drop]; omega
  -- GOAWAY
  · rename_i v n
    obtain ⟨hn, hv, hL⟩ := hmeans
    have hkv : f.header.kind.value = 7#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    have hw := FrameEmit.width_one_eight v hv
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; rfl) (fun _ => by rw [hL]; exact hw) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_goaway, hkv]; simp
    obtain ⟨iv⟩ := int_writes v hv
    obtain ⟨put, hput, -, -⟩ := seq_new_spec he.s (http3.PutPayload.Id iv.p)
    have hem := emit_one_eff f v bytes he.s he.emitted (.goaway hpl) hfits
      (by rw [hL, width_usize]) iv.p iv.emitted put hput
    refine FrameEmit.finish f bytes (.goaway n) he.s he.Wk he.Wl (.Id iv.p) iv.bytes put
      hput hem he.writes (id_writes iv.p iv.bytes iv.writes)
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len (by rw [iv.len_eq, hL])
    show Http3Spec.VarintEncoding n (octs iv.bytes)
    rw [hn]; exact iv.encodes
  -- MAX_PUSH_ID
  · rename_i v n
    obtain ⟨hn, hv, hL⟩ := hmeans
    have hkv : f.header.kind.value = 13#u64 := UScalar.eq_of_val_eq (by rw [htype]; rfl)
    have hw := FrameEmit.width_one_eight v hv
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; rfl) (fun _ => by rw [hL]; exact hw) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_maxPushId, hkv]; simp
    obtain ⟨iv⟩ := int_writes v hv
    obtain ⟨put, hput, -, -⟩ := seq_new_spec he.s (http3.PutPayload.Id iv.p)
    have hem := emit_one_eff f v bytes he.s he.emitted (.maxPushId hpl) hfits
      (by rw [hL, width_usize]) iv.p iv.emitted put hput
    refine FrameEmit.finish f bytes (.maxPushId n) he.s he.Wk he.Wl (.Id iv.p) iv.bytes put
      hput hem he.writes (id_writes iv.p iv.bytes iv.writes)
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len (by rw [iv.len_eq, hL])
    show Http3Spec.VarintEncoding n (octs iv.bytes)
    rw [hn]; exact iv.encodes
  -- unknown types
  · rename_i sp t d
    obtain ⟨h1, h2, hd, hL⟩ := hmeans
    obtain ⟨-, hnr, hnd⟩ := hsend
    simp only [Http3Spec.Frame.type] at htype hpri
    obtain ⟨hp1, hp2⟩ := hpri
    obtain ⟨he⟩ := header_emit f.header (by rw [htype]; exact hnr) (by
      rw [htype]; intro ho
      exfalso
      rcases ho with h | h | h <;> subst h <;> simp [Http3Spec.isDefinedFrameType,
        Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.goaway,
        Http3Spec.FrameType.maxPushId] at hnd) hk hl
    have hfits : http3.Payload.fits f.payload f.header.kind.value = ok true := by
      rw [hpl, Frame.payload_fits_unknown, htype, hnr, hnd]
      simp [hp1, hp2]
    obtain ⟨es⟩ := emit_spanned f sp bytes he.s he.emitted (.unknown hpl) hfits ⟨h1, h2⟩
      (by rw [hL, hd, FrameEmit.seg_len _ _ h2])
    refine FrameEmit.finish f bytes (.unknown t d) he.s he.Wk he.Wl (.Bytes es.pb) es.sl.val es.put
      es.seq_eq es.emitted he.writes (bytes_put es.sl es.pb es.put_eq)
      (by rw [← htype]; exact he.kind_enc) he.len_enc ?_ he.kind_len he.len_len ?_
    · exact ⟨hnd, hnr, by rw [es.val_eq, hd]⟩
    · rw [es.val_eq, hL, hd]; simp only [List.length_map]

#print axioms Http3Rfc.frame_emit_rfc

end Http3Rfc
