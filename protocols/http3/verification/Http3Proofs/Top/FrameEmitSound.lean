import Http3Proofs.Top.FrameEmitRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Everything the frame writer writes is a frame a sender may send

`frame_emit_sound`, RFC 9114 sections 7.1, 7.2, 7.2.4, 7.2.4.1, 7.2.8 and
10.8: whenever `Frame::emitter` gives a writer, the octets that writer
writes encode a frame (`EncodesFrame`) the spec lets a sender send
(`SendableFrame`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.StreamEmit Http3Rfc.FrameEmit Http3Rfc.Settings

namespace Http3Rfc.FrameEmitSound

/-- A Rust slice holds at most `isize::MAX` octets, so eight more still fit in a `usize`. -/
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
structure IntSoundResult (v : quic.varint.VarInt) (p : quic.varint.PutInteger) where
  bytes : Wire.Bytes
  writes : CodecMeaning.Writes quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit p bytes
  len_eq : bytes.length = v.width.val
  encodes : Http3Spec.VarintEncoding v.value.val (octs bytes)

theorem int_sound (v : quic.varint.VarInt) (p : quic.varint.PutInteger)
    (h : quic.varint.VarInt.emitter v = ok (.Ok p)) :
    Nonempty (IntSoundResult v p) := by
  obtain ⟨iw⟩ := int_writes v (int_inv v p h)
  have heq := iw.emitted
  rw [h, ok.injEq, core.result.Result.Ok.injEq] at heq
  exact ⟨{
    bytes := iw.bytes
    writes := by rw [heq]; exact iw.writes
    len_eq := iw.len_eq
    encodes := iw.encodes
  }⟩

/-- Soundness data for `id_then_bytes`. -/
structure IdThenBytesSound (v : quic.varint.VarInt) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8)
    (q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes) where
  W : Wire.Bytes
  sl : Wire.Bytes
  writes : CodecMeaning.Writes (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
      quic.varint.PutInteger.Insts.Fictionet_codecEmitEmit
      fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit) q (W ++ sl)
  len_eq : W.length = v.width.val
  width_le : v.width.val ≤ 8
  encodes : Http3Spec.VarintEncoding v.value.val (octs W)
  start_le : sp.start.val ≤ sp.end.val
  end_le : sp.end.val ≤ bytes.val.length
  sl_eq : sl = (bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)

theorem id_then_bytes_sound (v : quic.varint.VarInt) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8)
    (q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes)
    (h : http3.id_then_bytes v sp bytes = ok (.Ok q)) :
    Nonempty (IdThenBytesSound v sp bytes q) := by
  obtain ⟨inv⟩ := id_then_bytes_inv v sp bytes q h
  obtain ⟨isnd⟩ := int_sound v inv.p inv.int_ok
  obtain ⟨a, b, c⟩ := span_inv sp bytes inv.sl inv.span_eq
  exact ⟨{
    W := isnd.bytes
    sl := inv.sl.val
    writes := CodecMeaning.seq_writes _ _ isnd.writes
      (CodecMeaning.putBytes_writes inv.sl inv.pb inv.put_eq) q inv.seq_eq
    len_eq := isnd.len_eq
    width_le := (FrameEmit.width_one_eight v (int_inv v inv.p inv.int_ok)).2
    encodes := isnd.encodes
    start_le := a
    end_le := b
    sl_eq := c
  }⟩

/-- Open state after feeding octets into the SETTINGS reader. -/
structure SetRunOpen (s' : http3.ReadSettings) (total : List U8) where
  ps : List Http3Spec.Setting
  e : List U8
  r : List U8
  at_ : SetAt s' ps e r
  eq_total : e ++ r = total

/-- The SETTINGS reader over any octets: still reading, with the parameters read so far, or refused. -/
theorem set_run_all (l : List U8) : ∀ (s : http3.ReadSettings) (ps : List Http3Spec.Setting)
    (e r : List U8), SetAt s ps e r → ∃ s', l.foldlM setByte s = ok s' ∧
      (Nonempty (SetRunOpen s' (e ++ r ++ l)) ∨
        (s'.done = true ∧ ∃ err, s'.out = some (.Err err))) := by
  induction l with
  | nil =>
    intro s ps e r hs
    exact ⟨s, rfl, Or.inl ⟨{ ps := ps, e := e, r := r, at_ := hs, eq_total := by simp }⟩⟩
  | cons c l ih =>
    intro s ps e r hs
    by_cases hroom : e.length + r.length < 2048
    · obtain ⟨s1, h1, hn⟩ := set_step s ps e r hs hroom c
      rw [foldlM_step _ s s1 c l h1]
      cases hn with
      | cont hA =>
        obtain ⟨s', h', hc⟩ := ih s1 ps e (r ++ [c]) hA
        refine ⟨s', h', ?_⟩
        rcases hc with hro | hd
        · cases hro with
          | intro ro =>
            exact Or.inl ⟨{
              ps := ro.ps, e := ro.e, r := ro.r, at_ := ro.at_,
              eq_total := by simp [ro.eq_total] }⟩
        · exact Or.inr hd
      | entry st hB =>
        obtain ⟨s', h', hc⟩ := ih s1 (ps ++ [st]) (e ++ r ++ [c]) [] hB
        refine ⟨s', h', ?_⟩
        rcases hc with hro | hd
        · cases hro with
          | intro ro =>
            exact Or.inl ⟨{
              ps := ro.ps, e := ro.e, r := ro.r, at_ := ro.at_,
              eq_total := by simp [ro.eq_total] }⟩
        · exact Or.inr hd
      | err hd1 herr _ =>
        exact ⟨s1, foldlM_stays _ s1 (byte_done s1 hd1) l, Or.inr ⟨hd1, herr⟩⟩
    · obtain ⟨err, h1⟩ := adv_limit s c hs.done hs.out (by rw [hs.used]; omega)
      rw [foldlM_step _ s _ c l h1]
      exact ⟨_, foldlM_stays _ _ (byte_done _ rfl) l, Or.inr ⟨rfl, err, rfl⟩⟩

/-- Soundness data for `Settings::emitter`. -/
structure SettingsEmitSound (st : http3.Settings) (bytes : Slice U8)
    (pb : fictionet_codec.emit.PutBytes) where
  sl : Slice U8
  put_eq : fictionet_codec.emit.PutBytes.new sl = ok pb
  start_le : st.entries.span.start.val ≤ st.entries.span.end.val
  end_le : st.entries.span.end.val ≤ bytes.val.length
  val_eq : sl.val = (bytes.val.drop st.entries.span.start.val).take
      (st.entries.span.end.val - st.entries.span.start.val)
  ps : List Http3Spec.Setting
  enc : Http3Spec.SettingsEncoding ps (octs sl.val)
  valid : ∀ x ∈ ps, Http3Spec.isReservedH2Setting x.id = false
  nodup : (ps.map Http3Spec.Setting.id).Nodup

theorem settings_emitter_sound (st : http3.Settings) (bytes : Slice U8)
    (pb : fictionet_codec.emit.PutBytes) (h : http3.Settings.emitter st bytes = ok (.Ok pb)) :
    Nonempty (SettingsEmitSound st bytes pb) := by
  obtain ⟨inv⟩ := SettingsEmit.settings_emitter_inv_eff st bytes pb h
  obtain ⟨hs1, hs2, hsl⟩ := span_inv st.entries.span bytes inv.sl inv.span_eq
  obtain ⟨s0, hs0, hat0⟩ := Settings.parser_at
  have hs0_eq : inv.s0 = s0 := by
    have := inv.parser_eq; rw [hs0, ok.injEq] at this; exact this.symm
  obtain ⟨s', hrun, hc⟩ := set_run_all inv.sl.val s0 [] [] [] hat0
  have hs'_eq : inv.s' = s' := by
    have := inv.ran; rw [hs0_eq, hrun, ok.injEq] at this; exact this.symm
  rcases hc with hro | ⟨hd, err, herr⟩
  · cases hro with
    | intro ro =>
    have heq := ro.eq_total
    simp only [List.nil_append, List.append_nil] at heq
    by_cases hr : ro.r = []
    · rw [hr, List.append_nil] at heq
      have henc := ro.at_.enc
      rw [heq] at henc
      exact ⟨{
        sl := inv.sl, put_eq := inv.put_eq, start_le := hs1, end_le := hs2,
        val_eq := hsl, ps := ro.ps, enc := henc,
        valid := fun x hx => (ro.at_.valid x hx).1, nodup := ro.at_.nodup
      }⟩
    · obtain ⟨hend, -⟩ := set_end_cut s' ro.ps ro.e ro.r ro.at_ hr
      have := inv.ended
      rw [hs'_eq, hend] at this
      simp at this
  · have hend := set_end_done_eff s' hd
    have h2 := inv.ended
    rw [hs'_eq, hend, ok.injEq, Prod.mk.injEq] at h2
    have h2s : inv.s2 = s' := h2.2.symm
    have hout := inv.out_eq
    rw [h2s, herr] at hout
    simp at hout

/-- Soundness data for `FrameHeader::emitter`. -/
structure HeaderSoundResult (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) where
  not_reserved : Http3Spec.isReservedH2FrameType H.kind.value.val = false
  Wk : Wire.Bytes
  Wl : Wire.Bytes
  writes : CodecMeaning.Writes HI s (Wk ++ Wl)
  kind_len : Wk.length = H.kind.width.val
  len_len : Wl.length = H.length.width.val
  kind_enc : Http3Spec.VarintEncoding H.kind.value.val (octs Wk)
  len_enc : Http3Spec.VarintEncoding H.length.value.val (octs Wl)

theorem header_sound (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (h : http3.FrameHeader.emitter H = ok (.Ok s)) :
    Nonempty (HeaderSoundResult H s) := by
  obtain ⟨inv⟩ := Frame.frameHeader_emitter_inv_eff H s h
  obtain ⟨ik⟩ := int_sound H.kind inv.pk inv.kind_ok
  obtain ⟨il⟩ := int_sound H.length inv.pl inv.len_ok
  exact ⟨{
    not_reserved := inv.not_reserved
    Wk := ik.bytes
    Wl := il.bytes
    writes := CodecMeaning.seq_writes _ _ ik.writes il.writes s inv.seq_eq
    kind_len := ik.len_eq
    len_len := il.len_eq
    kind_enc := ik.encodes
    len_enc := il.encodes
  }⟩

/-- The last step of every case: given the writes of the header and the payload, the frame `F` they encode. -/
theorem finish_sound (H : http3.FrameHeader)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (pp : http3.PutPayload) (F : Http3Spec.Frame) (Wk Wl Wp : Wire.Bytes)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new s pp = ok put)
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
        (out' : Slice U8), FI.emit put out = ok ((n, true), put', out') ∧
        n.val = H.kind.width.val + H.length.width.val + H.length.value.val ∧
        out'.val.length = out.val.length ∧
        Http3Spec.EncodesFrame F (octs (out'.val.take n.val)) := by
  refine ⟨?_, fun out hroom => ?_⟩
  · exists octs (Wk ++ Wl ++ Wp), octs Wk, octs Wl, octs Wp
    refine ⟨hvk, hpe, by simpa using hvl, by simp⟩
  · obtain ⟨w⟩ := frame_whole s pp (Wk ++ Wl) Wp hh hp put hput out (by simp; omega)
    exists w.n, w.e', w.out'
    refine ⟨w.emitted, by rw [w.len_eq]; simp; omega, w.out_len, ?_⟩
    rw [w.take_eq]
    exists octs Wk, octs Wl, octs Wp
    refine ⟨hvk, hpe, by simpa using hvl, by simp⟩

/-- The two `PRIORITY_UPDATE` payloads: an element ID and then the octets of
a span, which RFC 9114 reads as the payload of an `unknown` frame. -/
theorem priority_case (f : http3.Frame) (p : http3.PriorityUpdate)
    (hpl : f.payload = .PriorityUpdateRequest p ∨ f.payload = .PriorityUpdatePush p)
    (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hb : (bytes.val.length : Int) ≤ Isize.max)
    (he : http3.Frame.emitter f bytes = ok (.Ok put))
    (pre : EmitterPrelude f bytes put)
    (hsnd : HeaderSoundResult f.header pre.s)
    (hk : f.header.kind.value.val = 984832 ∨ f.header.kind.value.val = 984833) :
    ∃ F : Http3Spec.Frame, Http3Spec.SendableFrame F ∧ F.type = f.header.kind.value.val ∧
      ∀ out : Slice U8,
        f.header.kind.width.val + f.header.length.width.val + f.header.length.value.val ≤ out.val.length →
        ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
            (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
          (out' : Slice U8), FI.emit put out = ok ((n, true), put', out') ∧
          n.val = f.header.kind.width.val + f.header.length.width.val + f.header.length.value.val ∧
          out'.val.length = out.val.length ∧
          Http3Spec.EncodesFrame F (octs (out'.val.take n.val)) := by
  have hu : Http3Spec.isDefinedFrameType f.header.kind.value.val = false ∧
      Http3Spec.isReservedH2FrameType f.header.kind.value.val = false := by
    rcases hk with h | h <;> rw [h] <;> decide
  obtain ⟨q, hq, hseq⟩ := frame_emitter_inv_priority f p bytes put pre hpl he
  obtain ⟨idb⟩ := id_then_bytes_sound p.element p.value bytes q hq
  obtain ⟨z', hz', hzv'⟩ := span_len_spec p.value
  have hzs : pre.z = core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize p.element.width) z' := by
    have hz := pre.size_eq
    rcases hpl with hpl | hpl
    · rw [hpl, Frame.priorityUpdateRequest_size_eq p z' hz', ok.injEq] at hz; exact hz.symm
    · rw [hpl, Frame.priorityUpdatePush_size_eq p z' hz', ok.injEq] at hz; exact hz.symm
  have hroom := isize_room bytes.val.length hb
  have hlp : (idb.W ++ idb.sl).length = f.header.length.value.val := by
    rw [pre.len_eq, hzs, Library.usize_sat_add_val, width_usize, hzv', List.length_append,
      idb.len_eq, idb.sl_eq, List.length_take, List.length_drop]
    have h1 := idb.start_le; have h2 := idb.end_le; have h3 := idb.width_le
    rw [Nat.min_eq_left (by omega : p.value.end.val - p.value.start.val ≤
        bytes.val.length - p.value.start.val),
      Nat.min_eq_right (by omega : p.element.width.val + (p.value.end.val - p.value.start.val) ≤
        Usize.max)]
  obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.PriorityUpdate q)
    (.unknown f.header.kind.value.val (octs (idb.W ++ idb.sl))) hsnd.Wk hsnd.Wl (idb.W ++ idb.sl)
    put hseq hsnd.writes (priority_writes q _ idb.writes) hsnd.kind_enc (by rw [hlp]; exact hsnd.len_enc)
    ⟨hu.1, hu.2, rfl⟩ hsnd.kind_len hsnd.len_len hlp
  exact ⟨_, ⟨hsend, hu.2, hu.1⟩, rfl, hrun⟩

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
  obtain ⟨pre⟩ := frame_emitter_prelude f bytes put he
  obtain ⟨hsnd⟩ := header_sound f.header pre.s pre.header_ok
  cases hpl : f.payload with
  | Data sp =>
    have hk : f.header.kind.value.val = 0 := by
      have hf := pre.fits_ok; rw [hpl, Frame.payload_fits_data, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    obtain ⟨es⟩ := frame_emitter_inv_spanned f sp bytes put pre (.data hpl) he
    obtain ⟨h1, h2, hsl⟩ := span_inv sp bytes es.sl es.span_eq
    obtain ⟨z', hz', hzv'⟩ := span_len_spec sp
    have hzeq : pre.z = z' := by
      have hz := pre.size_eq; rw [hpl, Frame.payload_size_data, hz', ok.injEq] at hz; exact hz.symm
    have hlp : es.sl.val.length = f.header.length.value.val := by
      rw [pre.len_eq, hzeq, hzv', hsl]; simp; omega
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.Bytes es.pb) (.data (octs es.sl.val))
      hsnd.Wk hsnd.Wl es.sl.val put es.seq_eq hsnd.writes (bytes_put es.sl es.pb es.put_eq)
      (by rw [show (Http3Spec.Frame.data (octs es.sl.val)).type = f.header.kind.value.val from hk.symm]; exact hsnd.kind_enc)
      (by rw [hlp]; exact hsnd.len_enc) rfl hsnd.kind_len hsnd.len_len hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | Headers sp =>
    have hk : f.header.kind.value.val = 1 := by
      have hf := pre.fits_ok; rw [hpl, Frame.payload_fits_headers, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    obtain ⟨es⟩ := frame_emitter_inv_spanned f sp bytes put pre (.headers hpl) he
    obtain ⟨h1, h2, hsl⟩ := span_inv sp bytes es.sl es.span_eq
    obtain ⟨z', hz', hzv'⟩ := span_len_spec sp
    have hzeq : pre.z = z' := by
      have hz := pre.size_eq; rw [hpl, Frame.payload_size_headers, hz', ok.injEq] at hz; exact hz.symm
    have hlp : es.sl.val.length = f.header.length.value.val := by
      rw [pre.len_eq, hzeq, hzv', hsl]; simp; omega
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.Bytes es.pb) (.headers (octs es.sl.val))
      hsnd.Wk hsnd.Wl es.sl.val put es.seq_eq hsnd.writes (bytes_put es.sl es.pb es.put_eq)
      (by rw [show (Http3Spec.Frame.headers (octs es.sl.val)).type = f.header.kind.value.val from hk.symm]; exact hsnd.kind_enc)
      (by rw [hlp]; exact hsnd.len_enc) rfl hsnd.kind_len hsnd.len_len hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | CancelPush v =>
    have hk : f.header.kind.value.val = 3 := by
      have hf := pre.fits_ok; rw [hpl, Frame.payload_fits_cancelPush, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    obtain ⟨p, hp, hseq⟩ := frame_emitter_inv_one f v bytes put pre (.cancelPush hpl) he
    obtain ⟨isnd⟩ := int_sound v p hp
    have hzeq : pre.z = UScalar.cast UScalarTy.Usize v.width := by
      have hz := pre.size_eq
      rw [hpl, Frame.payload_size_cancelPush, varint_size_spec, ok.injEq] at hz; exact hz.symm
    have hlp : isnd.bytes.length = f.header.length.value.val := by
      rw [pre.len_eq, hzeq, width_usize, isnd.len_eq]
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.Id p) (.cancelPush v.value.val)
      hsnd.Wk hsnd.Wl isnd.bytes put hseq hsnd.writes (id_writes p isnd.bytes isnd.writes)
      (by rw [show (Http3Spec.Frame.cancelPush v.value.val).type = f.header.kind.value.val from hk.symm]; exact hsnd.kind_enc)
      (by rw [hlp]; exact hsnd.len_enc) isnd.encodes hsnd.kind_len hsnd.len_len hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | Settings st =>
    have hk : f.header.kind.value.val = 4 := by
      have hf := pre.fits_ok; rw [hpl, Frame.payload_fits_settings, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    obtain ⟨pb, hse, hseq⟩ := frame_emitter_inv_settings f st bytes put pre hpl he
    obtain ⟨ss⟩ := settings_emitter_sound st bytes pb hse
    obtain ⟨z', hz', hzv'⟩ := span_len_spec st.entries.span
    have hzeq : pre.z = z' := by
      have hz := pre.size_eq; rw [hpl, Frame.payload_size_settings, hz', ok.injEq] at hz; exact hz.symm
    have hlp : ss.sl.val.length = f.header.length.value.val := by
      have h1 := ss.start_le; have h2 := ss.end_le
      rw [pre.len_eq, hzeq, hzv', ss.val_eq]; simp; omega
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.Bytes pb) (.settings ss.ps)
      hsnd.Wk hsnd.Wl ss.sl.val put hseq hsnd.writes (bytes_put ss.sl pb ss.put_eq)
      (by rw [show (Http3Spec.Frame.settings ss.ps).type = f.header.kind.value.val from hk.symm]; exact hsnd.kind_enc)
      (by rw [hlp]; exact hsnd.len_enc) ss.enc hsnd.kind_len hsnd.len_len hlp
    have hdup : Http3Spec.hasDup (ss.ps.map (·.id)) = false := by
      have := (not_congr (SettingsSpec.hasDup_iff (ss.ps.map (·.id)))).mpr (by simpa using ss.nodup)
      simpa using this
    exact ⟨_, ⟨hsend, hdup, ss.valid⟩, hk.symm, hrun⟩
  | PushPromise pp =>
    have hk : f.header.kind.value.val = 5 := by
      have hf := pre.fits_ok; rw [hpl, Frame.payload_fits_pushPromise, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    obtain ⟨q, hq, hseq⟩ := frame_emitter_inv_push f pp bytes put pre hpl he
    obtain ⟨idb⟩ := id_then_bytes_sound pp.push_id pp.field_section bytes q hq
    obtain ⟨z', hz', hzv'⟩ := span_len_spec pp.field_section
    have hzeq : pre.z = core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize pp.push_id.width) z' := by
      have hz := pre.size_eq
      rw [hpl, Frame.pushPromise_size_eq pp z' hz', ok.injEq] at hz; exact hz.symm
    have hroom := isize_room bytes.val.length hb
    have hlp : (idb.W ++ idb.sl).length = f.header.length.value.val := by
      have h1 := idb.start_le; have h2 := idb.end_le; have h3 := idb.width_le
      rw [pre.len_eq, hzeq, Library.usize_sat_add_val, width_usize, hzv', List.length_append,
        idb.len_eq, idb.sl_eq, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega : pp.field_section.end.val - pp.field_section.start.val ≤
          bytes.val.length - pp.field_section.start.val),
        Nat.min_eq_right (by omega : pp.push_id.width.val +
          (pp.field_section.end.val - pp.field_section.start.val) ≤ Usize.max)]
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.PushPromise q)
      (.pushPromise pp.push_id.value.val (octs idb.sl)) hsnd.Wk hsnd.Wl (idb.W ++ idb.sl)
      put hseq hsnd.writes (promise_writes q _ idb.writes)
      (by rw [show (Http3Spec.Frame.pushPromise pp.push_id.value.val (octs idb.sl)).type =
            f.header.kind.value.val from hk.symm]; exact hsnd.kind_enc)
      (by rw [hlp]; exact hsnd.len_enc) ⟨octs idb.W, idb.encodes, octs_append idb.W idb.sl⟩
      hsnd.kind_len hsnd.len_len hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | Goaway v =>
    have hk : f.header.kind.value.val = 7 := by
      have hf := pre.fits_ok; rw [hpl, Frame.payload_fits_goaway, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    obtain ⟨p, hp, hseq⟩ := frame_emitter_inv_one f v bytes put pre (.goaway hpl) he
    obtain ⟨isnd⟩ := int_sound v p hp
    have hzeq : pre.z = UScalar.cast UScalarTy.Usize v.width := by
      have hz := pre.size_eq
      rw [hpl, Frame.payload_size_goaway, varint_size_spec, ok.injEq] at hz; exact hz.symm
    have hlp : isnd.bytes.length = f.header.length.value.val := by
      rw [pre.len_eq, hzeq, width_usize, isnd.len_eq]
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.Id p) (.goaway v.value.val)
      hsnd.Wk hsnd.Wl isnd.bytes put hseq hsnd.writes (id_writes p isnd.bytes isnd.writes)
      (by rw [show (Http3Spec.Frame.goaway v.value.val).type = f.header.kind.value.val from hk.symm]; exact hsnd.kind_enc)
      (by rw [hlp]; exact hsnd.len_enc) isnd.encodes hsnd.kind_len hsnd.len_len hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | MaxPushId v =>
    have hk : f.header.kind.value.val = 13 := by
      have hf := pre.fits_ok; rw [hpl, Frame.payload_fits_maxPushId, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    obtain ⟨p, hp, hseq⟩ := frame_emitter_inv_one f v bytes put pre (.maxPushId hpl) he
    obtain ⟨isnd⟩ := int_sound v p hp
    have hzeq : pre.z = UScalar.cast UScalarTy.Usize v.width := by
      have hz := pre.size_eq
      rw [hpl, Frame.payload_size_maxPushId, varint_size_spec, ok.injEq] at hz; exact hz.symm
    have hlp : isnd.bytes.length = f.header.length.value.val := by
      rw [pre.len_eq, hzeq, width_usize, isnd.len_eq]
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.Id p) (.maxPushId v.value.val)
      hsnd.Wk hsnd.Wl isnd.bytes put hseq hsnd.writes (id_writes p isnd.bytes isnd.writes)
      (by rw [show (Http3Spec.Frame.maxPushId v.value.val).type = f.header.kind.value.val from hk.symm]; exact hsnd.kind_enc)
      (by rw [hlp]; exact hsnd.len_enc) isnd.encodes hsnd.kind_len hsnd.len_len hlp
    exact ⟨_, ⟨hsend, trivial⟩, hk.symm, hrun⟩
  | PriorityUpdateRequest p =>
    have hk : f.header.kind.value.val = 984832 := by
      have hf := pre.fits_ok
      rw [hpl, Frame.payload_fits_priorityUpdateRequest] at hf
      split at hf
      · rename_i h; rw [h]; rfl
      · simp at hf
    exact priority_case f p (Or.inl hpl) bytes put hb he pre hsnd (Or.inl hk)
  | PriorityUpdatePush p =>
    have hk : f.header.kind.value.val = 984833 := by
      have hf := pre.fits_ok
      rw [hpl, Frame.payload_fits_priorityUpdatePush, ok.injEq, decide_eq_true_eq] at hf
      rw [hf]; rfl
    exact priority_case f p (Or.inr hpl) bytes put hb he pre hsnd (Or.inr hk)
  | Unknown sp =>
    have hu : Http3Spec.isDefinedFrameType f.header.kind.value.val = false ∧
        Http3Spec.isReservedH2FrameType f.header.kind.value.val = false := by
      have hf := pre.fits_ok
      rw [hpl, Frame.payload_fits_unknown, ok.injEq] at hf
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hf
      exact ⟨hf.1.1.1, hf.1.1.2⟩
    obtain ⟨es⟩ := frame_emitter_inv_spanned f sp bytes put pre (.unknown hpl) he
    obtain ⟨h1, h2, hsl⟩ := span_inv sp bytes es.sl es.span_eq
    obtain ⟨z', hz', hzv'⟩ := span_len_spec sp
    have hzeq : pre.z = z' := by
      have hz := pre.size_eq; rw [hpl, Frame.payload_size_unknown, hz', ok.injEq] at hz; exact hz.symm
    have hlp : es.sl.val.length = f.header.length.value.val := by
      rw [pre.len_eq, hzeq, hzv', hsl]; simp; omega
    obtain ⟨hsend, hrun⟩ := finish_sound f.header pre.s (.Bytes es.pb)
      (.unknown f.header.kind.value.val (octs es.sl.val)) hsnd.Wk hsnd.Wl es.sl.val
      put es.seq_eq hsnd.writes (bytes_put es.sl es.pb es.put_eq) hsnd.kind_enc
      (by rw [hlp]; exact hsnd.len_enc) ⟨hu.1, hu.2, rfl⟩ hsnd.kind_len hsnd.len_len hlp
    exact ⟨_, ⟨hsend, hu.2, hu.1⟩, rfl, hrun⟩

end Http3Rfc.FrameEmitSound
