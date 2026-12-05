import Http3Proofs.Top.FrameEmitRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Everything the frame writer writes is a frame a sender may send

`frame_emit_sound`, RFC 9114 sections 7.1, 7.2, 7.2.4, 7.2.4.1, 7.2.8 and
10.8: whenever `Frame::emitter` gives a writer, the octets that writer
writes encode a frame (`EncodesFrame`) the spec lets a sender send
(`SendableFrame`): no reserved HTTP/2 frame type, no SETTINGS frame with a
reserved HTTP/2 setting or a repeated identifier, and a Length that is
exactly the payload's. The frame's type is the header's.

The theorem holds for every frame the writer takes, `PRIORITY_UPDATE`
(RFC 9218, types 0xf0700 and 0xf0701) included: RFC 9114 reads a frame of
those types as an extension frame (section 9), an `unknown` frame whose
payload is its octets, and the writer's octets encode one.

The one hypothesis is Rust's: a slice holds at most `isize::MAX` octets
(the Aeneas model of a slice allows up to `usize::MAX`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.StreamEmit Http3Rfc.FrameEmit Http3Rfc.Settings

namespace Http3Rfc.FrameEmitSound

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  rw [bind_tc_eq] at h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A Rust slice holds at most `isize::MAX` octets, so eight more still fit
in a `usize`. -/
theorem isize_room (n : Nat) (h : (n : Int) ≤ Isize.max) : n + 8 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;>
    simp [Usize.max, Usize.numBits, Isize.max, Isize.numBits, *] at h ⊢ <;> omega

theorem span_inv (sp : fictionet_codec.parse.Span) (bytes sl : Slice U8)
    (h : fictionet_codec.parse.Span.of sp bytes = ok (some sl)) :
    sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length ∧
      sl.val = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val) := by
  obtain ⟨o, ho, hos, hov⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
  rw [h, ok.injEq] at ho
  subst ho
  have hsl := hov sl rfl
  simp only [Wire.Span.of, Wire.Span.len] at hsl
  exact ⟨(hos.mp rfl).1, (hos.mp rfl).2, hsl⟩

theorem int_inv (v : quic.varint.VarInt) (p : quic.varint.PutInteger)
    (h : quic.varint.VarInt.emitter v = ok (.Ok p)) :
    ∃ k : Fin 4, v.width.val = 2 ^ k.val ∧ v.value.val < 2 ^ (8 * 2 ^ k.val - 2) := by
  by_contra hn
  rw [PutInt.emitter_err v hn] at h
  simp at h

/-- The integer the emitter took, and what its writer writes. -/
theorem int_sound (v : quic.varint.VarInt) (p : quic.varint.PutInteger)
    (h : quic.varint.VarInt.emitter v = ok (.Ok p)) :
    ∃ W, CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p W ∧
      W.length = v.width.val ∧ Http3Spec.VarintEncoding v.value.val (octs W) := by
  obtain ⟨p', W, hp', hw, hl, hv⟩ := int_writes v (int_inv v p h)
  rw [h, ok.injEq, core.result.Result.Ok.injEq] at hp'
  subst hp'
  exact ⟨W, hw, hl, hv⟩

/-- A frame header the emitter takes: a type that is not a reserved HTTP/2
type, a length HTTP/3 permits for the type, both integers in widths QUIC
permits. -/
theorem header_inv (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (h : http3.FrameHeader.emitter H = ok (.Ok s)) :
    Http3Spec.isReservedH2FrameType H.kind.value.val = false ∧
    (Frame.OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8) ∧
    (∃ k : Fin 4, H.kind.width.val = 2 ^ k.val ∧ H.kind.value.val < 2 ^ (8 * 2 ^ k.val - 2)) ∧
    (∃ k : Fin 4, H.length.width.val = 2 ^ k.val ∧
      H.length.value.val < 2 ^ (8 * 2 ^ k.val - 2)) := by
  have h1 := Frame.header_first H.kind
  have h2 := Frame.header_second H.kind H.length
  simp only [Frame.FPI] at h1 h2
  simp only [http3.FrameHeader.emitter, http3.pair_emitter,
    http3.FrameHeader.Insts.Fictionet_proto_http3Http3Pair.parts, bind_ok, uncurry_apply_pair,
    h1, h2] at h
  by_cases hr : Http3Spec.isReservedH2FrameType H.kind.value.val = true
  · simp [hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [Bool.not_eq_true] at hr
  by_cases hn : Frame.OneInt H.kind.value.val ∧ ¬ (1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)
  · simp [hr, hn, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h
  simp only [hr, hn, Bool.false_eq_true, ↓reduceIte, Library.result_branch_ok, bind_ok] at h
  obtain ⟨r1, h1, h1'⟩ := bind_ok_inv h
  rcases r1 with p1 | e1
  · simp only [Library.result_branch_ok, bind_ok] at h1'
    obtain ⟨r2, h2, h2'⟩ := bind_ok_inv h1'
    rcases r2 with p2 | e2
    · exact ⟨hr, fun ho => by by_contra hc; exact hn ⟨ho, hc⟩, int_inv _ _ h1, int_inv _ _ h2⟩
    · simp [h2, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h1'
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h1'

/-- The writer of a `PRIORITY_UPDATE` payload. -/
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
  obtain ⟨n, done, e', out', h1, h2, h3, h4, h5⟩ := hs.step out
  refine ⟨n, done, .PriorityUpdate e', out', ?_, h2, h3, h4, ⟨e', rfl, h5⟩⟩
  simp only [PI, http3.PutPayload.Insts.Fictionet_codecEmitEmit.emit]
  rw [show fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit _ _ s out = _ from h1]
  simp only [bind_ok, uncurry_apply_pair]

/-- An integer and then the octets of a span: what `id_then_bytes` takes,
and what its writer writes. -/
theorem id_then_bytes_sound (v : quic.varint.VarInt) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8)
    (q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes)
    (h : http3.id_then_bytes v sp bytes = ok (.Ok q)) :
    ∃ W sl, CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
        quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
        fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) q (W ++ sl) ∧
      W.length = v.width.val ∧ v.width.val ≤ 8 ∧ Http3Spec.VarintEncoding v.value.val (octs W) ∧
      sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ bytes.val.length ∧
      sl = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val) := by
  unfold http3.id_then_bytes at h
  obtain ⟨r1, h1, h1'⟩ := bind_ok_inv h
  rcases r1 with p | e
  · simp only [Library.result_branch_ok, bind_ok] at h1'
    obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
    rcases o with _ | sl
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h1'
    · simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
        fictionet_codec.emit.PutBytes.new, fictionet_codec.parse.Seq.new, ok.injEq,
        core.result.Result.Ok.injEq] at h1'
      subst h1'
      obtain ⟨W, hw, hl, hv⟩ := int_sound v p h1
      obtain ⟨a, b, c⟩ := span_inv sp bytes sl ho
      exact ⟨W, sl.val, CodecMeaning.seq_writes _ _ hw (CodecMeaning.putBytes_writes sl ⟨sl⟩ rfl) _
        rfl, hl, (FrameEmit.width_one_eight v (int_inv v p h1)).2, hv, a, b, c⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h1'

/-! ## The SETTINGS writer -/

/-- One octet too many for the SETTINGS reader: refused. -/
theorem adv_limit (s : http3.ReadSettings) (c : U8) (hd : s.done = false) (ho : s.out = none)
    (hu : 2048 ≤ s.used.val) :
    ∃ e, setByte s c = ok { s with done := true, out := some (.Err e) } := by
  refine ⟨.Limit, ?_⟩
  have hc := Usize.checked_add_bv_spec s.used 1#usize
  rcases hcv : Usize.checked_add s.used 1#usize with _ | u
  · simp [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
      full_open s hd ho, http3.ReadSettings.advance_byte, lift, hcv]
  · rw [hcv] at hc
    have hgt : 2048 < u.val := by have := hc.2.1; simp at this; omega
    have hgt' : u > 2048#usize := by scalar_tac
    simp [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
      full_open s hd ho, http3.ReadSettings.advance_byte, lift, hcv, max_bytes, hgt, hgt']

/-- The SETTINGS reader over any octets: still reading, with the
parameters read so far, or refused. -/
theorem set_run_all (l : List U8) : ∀ (s : http3.ReadSettings) (ps : List Http3Spec.Setting)
    (e r : List U8), SetAt s ps e r → ∃ s', l.foldlM setByte s = ok s' ∧
      ((∃ ps' e' r', SetAt s' ps' e' r' ∧ e' ++ r' = e ++ r ++ l) ∨
        (s'.done = true ∧ ∃ err, s'.out = some (.Err err))) := by
  induction l with
  | nil => intro s ps e r hs; exact ⟨s, rfl, Or.inl ⟨ps, e, r, hs, by simp⟩⟩
  | cons c l ih =>
    intro s ps e r hs
    by_cases hroom : e.length + r.length < 2048
    · obtain ⟨s1, h1, hn⟩ := set_step s ps e r hs hroom c
      rw [foldlM_step _ s s1 c l h1]
      rcases hn with hA | ⟨st, hB⟩ | ⟨hd1, herr, -⟩
      · obtain ⟨s', h', hc⟩ := ih s1 ps e (r ++ [c]) hA
        refine ⟨s', h', ?_⟩
        rcases hc with ⟨ps', e', r', hs', heq⟩ | hd
        · exact Or.inl ⟨ps', e', r', hs', by simp [heq]⟩
        · exact Or.inr hd
      · obtain ⟨s', h', hc⟩ := ih s1 (ps ++ [st]) (e ++ r ++ [c]) [] hB
        refine ⟨s', h', ?_⟩
        rcases hc with ⟨ps', e', r', hs', heq⟩ | hd
        · exact Or.inl ⟨ps', e', r', hs', by simp [heq]⟩
        · exact Or.inr hd
      · exact ⟨s1, foldlM_stays _ s1 (byte_done s1 hd1) l, Or.inr ⟨hd1, herr⟩⟩
    · obtain ⟨err, h1⟩ := adv_limit s c hs.done hs.out (by rw [hs.used]; omega)
      rw [foldlM_step _ s _ c l h1]
      exact ⟨_, foldlM_stays _ _ (byte_done _ rfl) l, Or.inr ⟨rfl, err, rfl⟩⟩

/-- Whenever `Settings::emitter` gives a writer, it writes the octets at
the value's span, and they encode parameters none of which is a reserved
HTTP/2 setting or a repeat (sections 7.2.4, 7.2.4.1). -/
theorem settings_emitter_sound (st : http3.Settings) (bytes : Slice U8)
    (pb : fictionet_codec.emit.PutBytes) (h : http3.Settings.emitter st bytes = ok (.Ok pb)) :
    ∃ sl : Slice U8, pb = ⟨sl⟩ ∧ st.entries.span.start.val ≤ st.entries.span.end.val ∧
      st.entries.span.end.val ≤ bytes.val.length ∧
      sl.val = (bytes.val.drop st.entries.span.start.val).take
        (st.entries.span.end.val - st.entries.span.start.val) ∧
      ∃ ps : List Http3Spec.Setting, Http3Spec.SettingsEncoding ps (octs sl.val) ∧
        (∀ x ∈ ps, Http3Spec.isReservedH2Setting x.id = false) ∧
        (ps.map Http3Spec.Setting.id).Nodup := by
  obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc st.entries.span bytes)
  rcases o with _ | sl
  · simp [http3.Settings.emitter, ho, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h
  obtain ⟨hs1, hs2, hsl⟩ := span_inv st.entries.span bytes sl ho
  obtain ⟨s0, hs0, hat0⟩ := Settings.parser_at
  obtain ⟨s', hrun, hc⟩ := set_run_all sl.val s0 [] [] [] hat0
  have hloop : http3.Settings.emitter_loop sl s0 0#usize = ok s' := by
    rw [SettingsEmit.loop_eq sl _ s0 0#usize rfl]
    simpa using hrun
  simp only [http3.Settings.emitter, ho, core.option.Option.ok_or, Library.result_branch_ok,
    bind_ok, hs0, hloop] at h
  rcases hc with ⟨ps, e, r, hs', heq⟩ | ⟨hd, err, herr⟩
  · simp only [List.nil_append, List.append_nil] at heq
    by_cases hr : r = []
    · subst hr
      simp only [List.append_nil] at heq
      obtain ⟨hend, -⟩ := set_end_whole s' ps e hs'
      simp only [hend, Library.result_branch_ok, bind_ok, uncurry_apply_pair,
        http3.ReadSettings.Insts.Fictionet_codecMachineSourceResultFedSettingsError.next,
        Library.option_take, core.option.Option.ok_or, fictionet_codec.parse.Fed.found] at h
      split at h
      · simp at h
      · simp only [fictionet_codec.emit.PutBytes.new, bind_ok, ok.injEq,
          core.result.Result.Ok.injEq] at h
        refine ⟨sl, h.symm, hs1, hs2, hsl, ps, ?_, fun x hx => (hs'.valid x hx).1, hs'.nodup⟩
        rw [← heq]
        exact hs'.enc
    · obtain ⟨hend, -⟩ := set_end_cut s' ps e r hs' hr
      simp [hend, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at h
  · have hend : http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s' =
        ok (.Ok (), s') := by
      simp [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end, hd]
    simp [hend, http3.ReadSettings.Insts.Fictionet_codecMachineSourceResultFedSettingsError.next,
      Library.option_take, herr, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at h

/-! ## The frame writer -/

/-- What every frame the emitter takes has: a header it takes, a payload
that fits the type, and a length that is the payload's size. -/
theorem prelude (H : http3.FrameHeader) (pl : http3.Payload) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (he : http3.Frame.emitter ⟨H, pl⟩ bytes = ok (.Ok put)) :
    ∃ s, http3.FrameHeader.emitter H = ok (.Ok s) ∧
      http3.Payload.fits pl H.kind.value = ok true ∧
      ∃ z, http3.Payload.size pl = ok z ∧ H.length.value.val = z.val := by
  unfold http3.Frame.emitter at he
  obtain ⟨r, hr, he1⟩ := bind_ok_inv he
  rcases r with s | e
  · refine ⟨s, hr, ?_⟩
    simp only [Library.result_branch_ok, bind_ok] at he1
    obtain ⟨b, hb, he2⟩ := bind_ok_inv he1
    cases b
    · simp at he2
    · refine ⟨hb, ?_⟩
      simp only [↓reduceIte] at he2
      obtain ⟨z, hz, he3⟩ := bind_ok_inv he2
      refine ⟨z, hz, ?_⟩
      simp only [lift, bind_ok] at he3
      split at he3
      · simp at he3
      · rename_i hne
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        rw [hne, cast64]
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from] at he1

/-- The last step of every case: given the writes of the header and the
payload, the frame `F` they encode. -/
theorem finish_sound (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (pp : http3.PutPayload) (F : Http3Spec.Frame) (Wk Wl Wp : Wire.Bytes)
    (hh : CodecMeaning.Writes HI s (Wk ++ Wl)) (hp : CodecMeaning.Writes PI pp Wp)
    (hvk : Http3Spec.VarintEncoding F.type (octs Wk))
    (hvl : Http3Spec.VarintEncoding Wp.length (octs Wl))
    (hpe : Http3Spec.PayloadEncoding F (octs Wp))
    (hlk : Wk.length = H.kind.width.val) (hll : Wl.length = H.length.width.val)
    (hlp : Wp.length = H.length.value.val) :
    (∃ bs, Http3Spec.EncodesFrame F bs) ∧
    ∀ out : Slice U8,
      H.kind.width.val + H.length.width.val + H.length.value.val ≤ out.val.length →
      ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
          (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
        (out' : Slice U8), FI.emit ⟨s, pp, false, false, false⟩ out = ok ((n, true), put', out') ∧
        n.val = H.kind.width.val + H.length.width.val + H.length.value.val ∧
        out'.val.length = out.val.length ∧
        Http3Spec.EncodesFrame F (octs (out'.val.take n.val)) := by
  refine ⟨⟨_, octs Wk, octs Wl, octs Wp, hvk, hpe, by simpa using hvl, rfl⟩, fun out hroom => ?_⟩
  obtain ⟨n, put', out', h1, hn, hl, ht⟩ := frame_whole s pp (Wk ++ Wl) Wp hh hp out
    (by simp; omega)
  refine ⟨n, put', out', h1, by rw [hn]; simp; omega, hl, ?_⟩
  rw [ht]
  exact ⟨octs Wk, octs Wl, octs Wp, hvk, hpe, by simpa using hvl, by simp⟩

/-- The header's writes. -/
theorem header_sound (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (h : http3.FrameHeader.emitter H = ok (.Ok s)) :
    Http3Spec.isReservedH2FrameType H.kind.value.val = false ∧
    ∃ Wk Wl, CodecMeaning.Writes HI s (Wk ++ Wl) ∧
      Wk.length = H.kind.width.val ∧ Wl.length = H.length.width.val ∧
      Http3Spec.VarintEncoding H.kind.value.val (octs Wk) ∧
      Http3Spec.VarintEncoding H.length.value.val (octs Wl) := by
  obtain ⟨hnr, hlen, hk, hl⟩ := header_inv H s h
  obtain ⟨s', Wk, Wl, hes, hh, hlk, hll, hvk, hvl⟩ := header_emit H hnr hlen hk hl
  rw [h, ok.injEq, core.result.Result.Ok.injEq] at hes
  subst hes
  exact ⟨hnr, Wk, Wl, hh, hlk, hll, hvk, hvl⟩

/-- The two `PRIORITY_UPDATE` payloads: an element ID and then the octets of
a span, which RFC 9114 reads as the payload of an `unknown` frame. -/
theorem priority_case (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (pl : http3.Payload) (p : http3.PriorityUpdate)
    (hpl : pl = .PriorityUpdateRequest p ∨ pl = .PriorityUpdatePush p) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hb : (bytes.val.length : Int) ≤ Isize.max)
    (he : http3.Frame.emitter ⟨H, pl⟩ bytes = ok (.Ok put))
    (hk : H.kind.value.val = 984832 ∨ H.kind.value.val = 984833)
    (hs : http3.FrameHeader.emitter H = ok (.Ok s))
    (hfits : http3.Payload.fits pl H.kind.value = ok true)
    (z : Usize) (hz : http3.Payload.size pl = ok z) (hzv : H.length.value.val = z.val)
    (Wk Wl : Wire.Bytes) (hh : CodecMeaning.Writes HI s (Wk ++ Wl))
    (hlk : Wk.length = H.kind.width.val) (hll : Wl.length = H.length.width.val)
    (hvk : Http3Spec.VarintEncoding H.kind.value.val (octs Wk))
    (hvl : Http3Spec.VarintEncoding H.length.value.val (octs Wl)) :
    ∃ F : Http3Spec.Frame, Http3Spec.SendableFrame F ∧ F.type = H.kind.value.val ∧
      ∀ out : Slice U8,
        H.kind.width.val + H.length.width.val + H.length.value.val ≤ out.val.length →
        ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
            (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
          (out' : Slice U8), FI.emit put out = ok ((n, true), put', out') ∧
          n.val = H.kind.width.val + H.length.width.val + H.length.value.val ∧
          out'.val.length = out.val.length ∧
          Http3Spec.EncodesFrame F (octs (out'.val.take n.val)) := by
  have hbne := size_check H z hzv
  have hu : Http3Spec.isDefinedFrameType H.kind.value.val = false ∧
      Http3Spec.isReservedH2FrameType H.kind.value.val = false := by
    rcases hk with h | h <;> rw [h] <;> decide
  have hlen : ∀ (W sl : List U8), W.length = p.element.width.val → p.element.width.val ≤ 8 →
      p.value.start.val ≤ p.value.end.val → p.value.end.val ≤ bytes.val.length →
      sl = (bytes.val.drop p.value.start.val).take (p.value.end.val - p.value.start.val) →
      (W ++ sl).length = H.length.value.val := by
    intro W sl hl hw8 hs1 hs2 hsl
    obtain ⟨z', hz', hzv'⟩ := span_len p.value
    have hzs : http3.PriorityUpdate.size p = ok z := by
      rcases hpl with rfl | rfl <;> simpa [http3.Payload.size] using hz
    simp only [http3.PriorityUpdate.size, quic.varint.VarInt.size, lift, hz', bind_ok,
      ok.injEq] at hzs
    have hroom := isize_room bytes.val.length hb
    rw [hzv, ← hzs, Library.usize_sat_add_val, width_usize, hzv', List.length_append, hl, hsl,
      List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega : p.value.end.val - p.value.start.val ≤
        bytes.val.length - p.value.start.val),
      Nat.min_eq_right (by omega : p.element.width.val + (p.value.end.val - p.value.start.val) ≤
        Usize.max)]
  unfold http3.Frame.emitter at he
  simp only [hs, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte, hz, lift, hbne,
    Bool.false_eq_true] at he
  rcases hpl with rfl | rfl <;>
  ( simp only at he
    obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc p.value bytes)
    rcases o with _ | sl1
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at he
    simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok] at he
    split at he
    · simp at he
    obtain ⟨iter, -, he⟩ := bind_ok_inv he
    obtain ⟨valid, -, he⟩ := bind_ok_inv he
    split at he
    · obtain ⟨r2, h2, h2'⟩ := bind_ok_inv he
      rcases r2 with q | e
      · simp only [Library.result_branch_ok, bind_ok, fictionet_codec.parse.Seq.new, ok.injEq,
          core.result.Result.Ok.injEq] at h2'
        subst h2'
        simp only [http3.PriorityUpdate.emitter] at h2
        obtain ⟨W, sl, hw, hl, hw8, hv, hs1, hs2, hsl⟩ :=
          id_then_bytes_sound p.element p.value bytes q h2
        have hlp := hlen W sl hl hw8 hs1 hs2 hsl
        obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.unknown H.kind.value.val (octs (W ++ sl))) Wk
          Wl (W ++ sl) hh (priority_writes q _ hw) hvk (by rw [hlp]; exact hvl)
          ⟨hu.1, hu.2, rfl⟩ hlk hll hlp
        exact ⟨_, ⟨hsend, hu.2, hu.1⟩, rfl, hrun⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from] at h2'
    · simp at he )

/-- RFC 9114 sections 7.1, 7.2, 7.2.4, 7.2.4.1, 7.2.8 and 10.8. Whenever
`Frame::emitter f bytes` gives a writer (`bytes` within Rust's limit on a
slice), there is a frame `F` of the header's type that the spec lets a
sender send (`SendableFrame`), and the writer, given room for the frame,
writes the whole frame in one call, and the octets it writes encode `F`
(`EncodesFrame`). -/
theorem frame_emit_sound (f : http3.Frame) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hb : (bytes.val.length : Int) ≤ Isize.max)
    (he : http3.Frame.emitter f bytes = ok (.Ok put)) :
    ∃ F : Http3Spec.Frame, Http3Spec.SendableFrame F ∧ F.type = f.header.kind.value.val ∧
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
          Http3Spec.EncodesFrame F (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b))
            (out'.val.take n.val)) := by
  rcases f with ⟨H, pl⟩
  have he0 := he
  obtain ⟨s, hs, hfits, z, hz, hzv⟩ := prelude H pl bytes put he
  obtain ⟨hnr, Wk, Wl, hh, hlk, hll, hvk, hvl⟩ := header_sound H s hs
  have hbne := size_check H z hzv
  unfold http3.Frame.emitter at he
  simp only [hs, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte, hz, lift, hbne,
    Bool.false_eq_true] at he
  cases pl with
  | Data sp =>
    have hk : H.kind.value.val = 0 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
    rcases o with _ | sl
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at he
    simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
      fictionet_codec.emit.PutBytes.new, fictionet_codec.parse.Seq.new, ok.injEq,
      core.result.Result.Ok.injEq] at he
    subst he
    obtain ⟨h1, h2, hsl⟩ := span_inv sp bytes sl ho
    obtain ⟨z', hz', hzv'⟩ := span_len sp
    simp only [http3.Payload.size, hz', ok.injEq] at hz
    subst hz
    have hlp : sl.val.length = H.length.value.val := by
      rw [hzv, hzv', hsl]; simp; omega
    obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.data (octs sl.val)) Wk Wl sl.val hh (bytes_put sl)
      (by rw [show (Http3Spec.Frame.data (octs sl.val)).type = H.kind.value.val from hk.symm]; exact hvk)
      (by rw [hlp]; exact hvl) rfl hlk hll hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | Headers sp =>
    have hk : H.kind.value.val = 1 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
    rcases o with _ | sl
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at he
    simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
      fictionet_codec.emit.PutBytes.new, fictionet_codec.parse.Seq.new, ok.injEq,
      core.result.Result.Ok.injEq] at he
    subst he
    obtain ⟨h1, h2, hsl⟩ := span_inv sp bytes sl ho
    obtain ⟨z', hz', hzv'⟩ := span_len sp
    simp only [http3.Payload.size, hz', ok.injEq] at hz
    subst hz
    have hlp : sl.val.length = H.length.value.val := by
      rw [hzv, hzv', hsl]; simp; omega
    obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.headers (octs sl.val)) Wk Wl sl.val hh
      (bytes_put sl)
      (by rw [show (Http3Spec.Frame.headers (octs sl.val)).type = H.kind.value.val from hk.symm]
          exact hvk)
      (by rw [hlp]; exact hvl) rfl hlk hll hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | CancelPush v =>
    have hk : H.kind.value.val = 3 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
    rcases r1 with p | e
    · simp only [Library.result_branch_ok, bind_ok, fictionet_codec.parse.Seq.new, ok.injEq,
        core.result.Result.Ok.injEq] at h1'
      subst h1'
      obtain ⟨W, hw, hl, hv⟩ := int_sound v p h1
      simp only [http3.Payload.size, quic.varint.VarInt.size, lift, ok.injEq] at hz
      have hlp : W.length = H.length.value.val := by rw [hzv, ← hz, width_usize, hl]
      obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.cancelPush v.value.val) Wk Wl W hh
        (id_writes p W hw)
        (by rw [show (Http3Spec.Frame.cancelPush v.value.val).type = H.kind.value.val
              from hk.symm]; exact hvk)
        (by rw [hlp]; exact hvl) hv hlk hll hlp
      exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h1'
  | Settings st =>
    have hk : H.kind.value.val = 4 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
    rcases r1 with pb | e
    · simp only [Library.result_branch_ok, bind_ok, fictionet_codec.parse.Seq.new, ok.injEq,
        core.result.Result.Ok.injEq] at h1'
      subst h1'
      obtain ⟨sl, rfl, hs1, hs2, hsl, ps, henc, hres, hnd⟩ := settings_emitter_sound st bytes pb h1
      obtain ⟨z', hz', hzv'⟩ := span_len st.entries.span
      simp only [http3.Payload.size, http3.Settings.size, hz', ok.injEq] at hz
      subst hz
      have hlp : sl.val.length = H.length.value.val := by
        rw [hzv, hzv', hsl]; simp; omega
      obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.settings ps) Wk Wl sl.val hh (bytes_put sl)
        (by rw [show (Http3Spec.Frame.settings ps).type = H.kind.value.val from hk.symm]
            exact hvk)
        (by rw [hlp]; exact hvl) henc hlk hll hlp
      have hdup : Http3Spec.hasDup (ps.map (·.id)) = false := by
        have := (not_congr (SettingsSpec.hasDup_iff (ps.map (·.id)))).mpr (by simpa using hnd)
        simpa using this
      exact ⟨_, ⟨hsend, hdup, hres⟩, hk.symm, hrun⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at h1'
  | PushPromise pp =>
    have hk : H.kind.value.val = 5 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
    rcases r1 with q | e
    · simp only [Library.result_branch_ok, bind_ok, fictionet_codec.parse.Seq.new, ok.injEq,
        core.result.Result.Ok.injEq] at h1'
      subst h1'
      obtain ⟨W, sl, hw, hl, hw8, hv, hs1, hs2, hsl⟩ :=
        id_then_bytes_sound pp.push_id pp.field_section bytes q h1
      obtain ⟨z', hz', hzv'⟩ := span_len pp.field_section
      simp only [http3.Payload.size, http3.PushPromise.size, quic.varint.VarInt.size, lift,
        hz', bind_ok, ok.injEq] at hz
      have hroom := isize_room bytes.val.length hb
      have hlp : (W ++ sl).length = H.length.value.val := by
        rw [hzv, ← hz, Library.usize_sat_add_val, width_usize, hzv', List.length_append, hl, hsl,
          List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega : pp.field_section.end.val - pp.field_section.start.val ≤
            bytes.val.length - pp.field_section.start.val),
          Nat.min_eq_right (by omega : pp.push_id.width.val +
            (pp.field_section.end.val - pp.field_section.start.val) ≤ Usize.max)]
      obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.pushPromise pp.push_id.value.val (octs sl)) Wk Wl
        (W ++ sl) hh (promise_writes q _ hw)
        (by rw [show (Http3Spec.Frame.pushPromise pp.push_id.value.val (octs sl)).type =
              H.kind.value.val from hk.symm]; exact hvk)
        (by rw [hlp]; exact hvl) ⟨octs W, hv, octs_append W sl⟩ hlk hll hlp
      exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from] at h1'
  | Goaway v =>
    have hk : H.kind.value.val = 7 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
    rcases r1 with p | e
    · simp only [Library.result_branch_ok, bind_ok, fictionet_codec.parse.Seq.new, ok.injEq,
        core.result.Result.Ok.injEq] at h1'
      subst h1'
      obtain ⟨W, hw, hl, hv⟩ := int_sound v p h1
      simp only [http3.Payload.size, quic.varint.VarInt.size, lift, ok.injEq] at hz
      have hlp : W.length = H.length.value.val := by rw [hzv, ← hz, width_usize, hl]
      obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.goaway v.value.val) Wk Wl W hh
        (id_writes p W hw)
        (by rw [show (Http3Spec.Frame.goaway v.value.val).type = H.kind.value.val
              from hk.symm]; exact hvk)
        (by rw [hlp]; exact hvl) hv hlk hll hlp
      exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h1'
  | MaxPushId v =>
    have hk : H.kind.value.val = 13 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
    rcases r1 with p | e
    · simp only [Library.result_branch_ok, bind_ok, fictionet_codec.parse.Seq.new, ok.injEq,
        core.result.Result.Ok.injEq] at h1'
      subst h1'
      obtain ⟨W, hw, hl, hv⟩ := int_sound v p h1
      simp only [http3.Payload.size, quic.varint.VarInt.size, lift, ok.injEq] at hz
      have hlp : W.length = H.length.value.val := by rw [hzv, ← hz, width_usize, hl]
      obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.maxPushId v.value.val) Wk Wl W hh
        (id_writes p W hw)
        (by rw [show (Http3Spec.Frame.maxPushId v.value.val).type = H.kind.value.val
              from hk.symm]; exact hvk)
        (by rw [hlp]; exact hvl) hv hlk hll hlp
      exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at h1'
  | PriorityUpdateRequest p =>
    have hk : H.kind.value.val = 984832 := by
      simp only [http3.Payload.fits] at hfits
      split at hfits
      · rename_i h; rw [h]; rfl
      · simp at hfits
    exact priority_case H s _ p (Or.inl rfl) bytes put hb he0 (Or.inl hk) hs hfits z hz hzv Wk Wl hh
      hlk hll hvk hvl
  | PriorityUpdatePush p =>
    have hk : H.kind.value.val = 984833 := by
      simp [http3.Payload.fits] at hfits; rw [hfits]; rfl
    exact priority_case H s _ p (Or.inr rfl) bytes put hb he0 (Or.inr hk) hs hfits z hz hzv Wk Wl hh
      hlk hll hvk hvl
  | Unknown sp =>
    have hu : Http3Spec.isDefinedFrameType H.kind.value.val = false ∧
        Http3Spec.isReservedH2FrameType H.kind.value.val = false := by
      simp only [http3.Payload.fits, known_kind_rfc, bind_ok, ok.injEq] at hfits
      simp only [decide_eq_true_eq, Bool.not_eq_true, Bool.or_eq_false_iff] at hfits
      exact ⟨hfits.1.1.1, hfits.1.1.2⟩
    obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
    rcases o with _ | sl
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        http3.Error.Insts.CoreConvertFromFlaw, http3.Error.Insts.CoreConvertFromFlaw.from] at he
    simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok,
      fictionet_codec.emit.PutBytes.new, fictionet_codec.parse.Seq.new, ok.injEq,
      core.result.Result.Ok.injEq] at he
    subst he
    obtain ⟨h1, h2, hsl⟩ := span_inv sp bytes sl ho
    obtain ⟨z', hz', hzv'⟩ := span_len sp
    simp only [http3.Payload.size, hz', ok.injEq] at hz
    subst hz
    have hlp : sl.val.length = H.length.value.val := by
      rw [hzv, hzv', hsl]; simp; omega
    obtain ⟨hsend, hrun⟩ := finish_sound H s _ (.unknown H.kind.value.val (octs sl.val)) Wk Wl
      sl.val hh (bytes_put sl) hvk (by rw [hlp]; exact hvl) ⟨hu.1, hu.2, rfl⟩ hlk hll hlp
    exact ⟨_, ⟨hsend, hu.2, hu.1⟩, rfl, hrun⟩

end Http3Rfc.FrameEmitSound
