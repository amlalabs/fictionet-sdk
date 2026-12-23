import Http3Proofs.Lemmas.FrameSpec

set_option autoImplicit false

/-! # Reading a frame payload, octet by octet (RFC 9114 sections 7.1, 7.2)

`Body s H hdr pl`: the frame header `H` took the octets `hdr`, and the
reader has read `pl` of its payload, not all of it. `body_step`: one more
octet keeps it reading, or it refuses the frame, which the spec refuses
whatever the rest of the payload is (`Refused`), or, on the last octet of
the payload, it gives the frame the spec reads (`Accepted`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings Http3Rfc.Kinds

namespace Http3Rfc.Frame

/-- Where the payload reader is. -/
inductive Phase (s : http3.ReadFrame) (t : Nat) (hdr pl : List U8) : Prop where
  /-- Reading the payload's leading integer. -/
  | id (hat : s.at = .Id) (ht : IdType t) (hint : IntOn s.integer pl)
      (hstart : s.start.val = hdr.length)
  /-- Reading SETTINGS parameters. -/
  | settings (hat : s.at = .Settings) (ht : t = 4) (ps : List Http3Spec.Setting) (e r : List U8)
      (hpl : pl = e ++ r) (hset : SetAt s.settings ps e r)
  /-- Spanning the octets of a payload that has no leading integer. -/
  | bytes (hat : s.at = .Bytes) (ht : ¬ IdType t) (h4 : t ≠ 4) (hstart : s.start.val = hdr.length)
  /-- Spanning the octets after the leading integer, which took `a`. -/
  | after (hat : s.at = .Bytes) (ht : t = 5 ∨ t = 984832 ∨ t = 984833) (a rest : List U8)
      (hpl : pl = a ++ rest) (hdec : Wire.Varint.decode (octs a) = some (s.id.value.val, []))
      (hstart : s.start.val = hdr.length + a.length)

/-- Reading the payload of the frame whose header `H` took `hdr`. -/
structure Body (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8) : Prop where
  header : s.header = H
  used : s.used.val = hdr.length + pl.length
  body : s.body.val = hdr.length
  left : s.left.val + pl.length = H.length.value.val
  short : pl.length < H.length.value.val
  out : s.out = none
  notres : Http3Spec.isReservedH2FrameType H.kind.value.val = false
  lenok : OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8
  setlim : H.kind.value.val = 4 → H.length.value.val ≤ 2048
  phase : Phase s H.kind.value.val hdr pl

/-- A completed payload step after the last octet `c`. -/
structure BodyFinished (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8) (c : U8) where
  last_eq : pl.length + 1 = H.length.value.val
  at_done : s.at = .Done
  frame : http3.Frame
  out_eq : s.out = some (.Ok (.Last frame))
  used_eq : s.used.val = hdr.length + H.length.value.val
  spans_within : H.kind.value.val ≠ 984832 → H.kind.value.val ≠ 984833 →
    SpansWithin frame (hdr.length + H.length.value.val)
  accepted : Accepted (hdr ++ (pl ++ [c])) H.kind.value.val (octs (pl ++ [c])) frame
  pri_ok : PriOk (hdr ++ (pl ++ [c])) H.kind.value.val (octs (pl ++ [c])) frame

/-- After one more octet `c` of the payload. -/
inductive BodyNext (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8) (c : U8) : Prop where
  | cont (hlt : pl.length + 1 < H.length.value.val) (body : Body s H hdr (pl ++ [c]))
  | err (at_done : s.at = .Done) (out_err : ∃ e, s.out = some (.Err e))
      (refused : ∀ more : List U8, (pl ++ [c] ++ more).length = H.length.value.val →
        Refused H.kind.value.val (octs (pl ++ [c] ++ more)))
  | done (fin : BodyFinished s H hdr pl c)

theorem phase_at (s : http3.ReadFrame) (t : Nat) (hdr pl : List U8) (h : Phase s t hdr pl) :
    s.at ≠ .Header ∧ s.at ≠ .Done := by
  cases h <;> simp_all

theorem u64_pred (x : U64) (h : 0 < x.val) :
    ∃ y : U64, U64.checked_sub x 1#u64 = some y ∧ y.val = x.val - 1 := by
  have hc := U64.checked_sub_bv_spec x 1#u64
  split at hc
  · rename_i y hy; exact ⟨y, hy, by rw [hc.2.1]; rfl⟩
  · have : (1#u64).val = 1 := rfl; omega

theorem seg_payload (hdr P : List U8) (sp : fictionet_codec.parse.Span) (h1 : sp.start.val = hdr.length)
    (h2 : sp.end.val = hdr.length + P.length) : seg (hdr ++ P) sp = octs P := by
  unfold seg
  rw [h1, h2, List.drop_left, show hdr.length + P.length - hdr.length = P.length by omega,
    List.take_length]

open Http3Spec in
theorem check_data (P : Http3Spec.Bytes) : checkPayload ⟨0, P⟩ = { frame := some (.data P) } := by
  simp [checkPayload, isReservedH2FrameType, FrameType.data]

open Http3Spec in
theorem check_headers (P : Http3Spec.Bytes) : checkPayload ⟨1, P⟩ = { frame := some (.headers P) } := by
  simp [checkPayload, isReservedH2FrameType, FrameType.data, FrameType.headers]

open Http3Spec in
theorem check_unknown (t : Nat) (P : Http3Spec.Bytes) (hu : Unknown t) :
    checkPayload ⟨t, P⟩ = { frame := some (.unknown t P) } := by
  obtain ⟨h9, h13, -, -⟩ := hu
  have hr : isReservedH2FrameType t = false := by
    simp [isReservedH2FrameType]; omega
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  have h3 : t ≠ 3 := by omega
  have h4 : t ≠ 4 := by omega
  have h5 : t ≠ 5 := by omega
  have h7 : t ≠ 7 := by omega
  simp [checkPayload, hr, FrameType.data, FrameType.headers, FrameType.cancelPush,
    FrameType.settings, FrameType.pushPromise, FrameType.goaway, FrameType.maxPushId,
    h0, h1, h3, h4, h5, h7, h13]

/-- The meaning of a payload of one integer `n`. -/
def oneIntF (t n : Nat) : Http3Spec.Frame :=
  if t = 3 then .cancelPush n else if t = 7 then .goaway n else .maxPushId n

open Http3Spec in
theorem check_one (t : Nat) (P : Http3Spec.Bytes) (ht : OneInt t) (n : Nat)
    (h : exactlyOneVarint P = some n) : checkPayload ⟨t, P⟩ = { frame := some (oneIntF t n) } := by
  rcases ht with rfl | rfl | rfl <;> simp [checkPayload, isReservedH2FrameType, FrameType.data,
    FrameType.headers, FrameType.cancelPush, FrameType.settings, FrameType.pushPromise,
    FrameType.goaway, FrameType.maxPushId, h, oneIntF]

open Http3Spec in
theorem check_push (P fs : Http3Spec.Bytes) (n : Nat) (h : decodeVarint P = some (n, fs)) :
    checkPayload ⟨5, P⟩ = { frame := some (.pushPromise n fs) } := by
  simp [checkPayload, isReservedH2FrameType, FrameType.data, FrameType.headers,
    FrameType.cancelPush, FrameType.settings, FrameType.pushPromise, h]

open Http3Spec in
theorem check_settings (P : Http3Spec.Bytes) (ps : List Setting) (h : settingsParams P = (ps, true))
    (hr : ∀ st ∈ ps, isReservedH2Setting st.id = false) (hd : (ps.map Setting.id).Nodup) :
    checkPayload ⟨4, P⟩ = { frame := some (.settings ps) } := by
  have hany : ps.any (fun s => isReservedH2Setting s.id) = false := by
    simp only [List.any_eq_false]; intro st hst; simp [hr st hst]
  have hdup : hasDup (ps.map (·.id)) = false := by
    have := (not_congr (SettingsSpec.hasDup_iff (ps.map (·.id)))).mpr (by simpa using hd)
    simpa using this
  simp [checkPayload, isReservedH2FrameType, FrameType.data, FrameType.headers,
    FrameType.cancelPush, FrameType.settings, h, hany, hdup]

theorem bytes_class (t : Nat) (ht : ¬ IdType t) (h4 : t ≠ 4)
    (hr : Http3Spec.isReservedH2FrameType t = false) : t = 0 ∨ t = 1 ∨ Unknown t := by
  simp only [IdType, not_or] at ht
  simp only [Http3Spec.isReservedH2FrameType, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hr
  unfold Unknown
  omega

theorem body_short (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8)
    (hb : Body s H hdr pl) : 0 < s.left.val := by
  have := hb.left; have := hb.short; omega

/-- One octet of a payload that is only spanned: DATA, HEADERS, or a type
this document does not define. -/
theorem step_bytes (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8)
    (hb : Body s H hdr pl) (hat : s.at = .Bytes) (ht : ¬ IdType H.kind.value.val)
    (h4 : H.kind.value.val ≠ 4) (hstart : s.start.val = hdr.length)
    (hroom : s.used.val < Usize.max) (c : U8) :
    ∃ s', frByte s c = ok s' ∧ BodyNext s' H hdr pl c := by
  have hshort := hb.short
  have hleft := hb.left
  have hused := hb.used
  obtain ⟨u, hu, huv⟩ := usize_succ s.used hroom
  obtain ⟨l, hl, hlv⟩ := u64_pred s.left (body_short s H hdr pl hb)
  have hnp : (H.kind.value.val ≠ 984832 ∧ H.kind.value.val ≠ 984833) := by
    simp only [IdType, not_or] at ht; omega
  have hS : ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val ≠ 984832 ∧
      ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val ≠ 984833 := by
    simp only [hb.header]; exact hnp
  have hp := pb_bytes { s with used := u, left := l } c (by simp [hat]) hS
  have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp
  have hcls := bytes_class _ ht h4 hb.notres
  by_cases hlast : pl.length + 1 = H.length.value.val
  · have hl0 : l.val = 0 := by have := hb.left; omega
    rw [finish_byte_last _ (by simp [hl0])] at hbyte
    have hcls' : ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val = 0 ∨
        ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val = 1 ∨
        Unknown ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val := by
      simp only [hb.header]; exact hcls
    rw [finish_spanned _ hcls'] at hbyte
    simp only [bind_ok, uncurry_apply_pair] at hbyte
    rw [settle_some] at hbyte
    refine ⟨_, hbyte, .done {
      last_eq := hlast
      at_done := rfl
      frame := _
      out_eq := rfl
      used_eq := by simp [huv, hb.used]; omega
      spans_within := fun _ _ => by
        simp only [SpansWithin, hb.header, spanned]
        split_ifs <;> simp [huv, hb.used] <;> omega
      accepted := fun _ _ => ?_
      pri_ok := priOk_of_ne _ _ _ _ hnp.1 hnp.2
    }⟩
    have hseg : seg (hdr ++ (pl ++ [c]))
        { fictionet_codec.parse.Span.EMPTY with start := s.start, «end» := u } =
        octs (pl ++ [c]) :=
      seg_payload _ _ _ hstart (by simp [huv, hb.used]; omega)
    rcases hcls with h0 | h1 | hu'
    · rw [h0]
      exact ⟨{
        must_nil := by rw [check_data]
        may_nil := by rw [check_data]
        kind_eq := by simp [hb.header, h0]
        len_eq := by simp [hb.header, ← hlast]
        spec_frame := .data (octs (pl ++ [c]))
        frame_eq := by rw [check_data]
        means := by simp only [Means, hb.header, spanned, h0, ↓reduceIte]; exact hseg.symm
      }⟩
    · rw [h1]
      exact ⟨{
        must_nil := by rw [check_headers]
        may_nil := by rw [check_headers]
        kind_eq := by simp [hb.header, h1]
        len_eq := by simp [hb.header, ← hlast]
        spec_frame := .headers (octs (pl ++ [c]))
        frame_eq := by rw [check_headers]
        means := by simp only [Means, hb.header, spanned, h1, ↓reduceIte]; exact hseg.symm
      }⟩
    · have hchk := check_unknown H.kind.value.val (octs (pl ++ [c])) hu'
      have h0 : H.kind.value.val ≠ 0 := by have := hu'.1; omega
      have h1 : H.kind.value.val ≠ 1 := by have := hu'.1; omega
      exact ⟨{
        must_nil := by rw [hchk]
        may_nil := by rw [hchk]
        kind_eq := by simp [hb.header]
        len_eq := by simp [hb.header, ← hlast]
        spec_frame := .unknown H.kind.value.val (octs (pl ++ [c]))
        frame_eq := by rw [hchk]
        means := by simp only [Means, hb.header, spanned, h0, h1, ↓reduceIte]; exact hseg.symm
      }⟩
  · have hl0 : l.val ≠ 0 := by have := hb.left; have := hb.short; omega
    rw [finish_byte_more _ (by simp [hl0])] at hbyte
    simp only [bind_ok, uncurry_apply_pair] at hbyte
    rw [settle_none] at hbyte
    refine ⟨_, hbyte, .cont (by omega) {
      header := hb.header
      used := by simp [huv, hb.used]; omega
      body := hb.body
      left := by simp [hlv]; have := hb.left; omega
      short := by simp; omega
      out := hb.out
      notres := hb.notres
      lenok := hb.lenok
      setlim := hb.setlim
      phase := .bytes hat ht h4 hstart
    }⟩

/-- Refusal claims nothing of `PRIORITY_UPDATE` (RFC 9218). -/
theorem refused_priority (t : Nat) (P : Http3Spec.Bytes) (h : t = 984832 ∨ t = 984833) :
    Refused t P := by
  intro h1 h2; rcases h with h | h <;> contradiction

theorem accepted_priority (input : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame)
    (h : t = 984832 ∨ t = 984833) : Accepted input t P f := by
  intro h1 h2; rcases h with h | h <;> contradiction

/-- One octet after a `PUSH_PROMISE`'s push ID, or a `PRIORITY_UPDATE`'s
element ID. -/
theorem step_after (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8)
    (hb : Body s H hdr pl) (hat : s.at = .Bytes)
    (ht : H.kind.value.val = 5 ∨ H.kind.value.val = 984832 ∨ H.kind.value.val = 984833)
    (a rest : List U8) (hpl : pl = a ++ rest)
    (hdec : Wire.Varint.decode (octs a) = some (s.id.value.val, []))
    (hstart : s.start.val = hdr.length + a.length)
    (hroom : s.used.val < Usize.max) (c : U8) :
    ∃ s', frByte s c = ok s' ∧ BodyNext s' H hdr pl c := by
  have hshort := hb.short
  have hleft := hb.left
  have hused := hb.used
  obtain ⟨u, hu, huv⟩ := usize_succ s.used hroom
  obtain ⟨l, hl, hlv⟩ := u64_pred s.left (body_short s H hdr pl hb)
  rcases ht with h5 | hpri
  · have hS : ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val ≠ 984832 ∧
        ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val ≠ 984833 := by
      simp only [hb.header, h5]; decide
    have hp := pb_bytes { s with used := u, left := l } c (by simp [hat]) hS
    have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp
    by_cases hlast : pl.length + 1 = H.length.value.val
    · have hl0 : l.val = 0 := by omega
      rw [finish_byte_last _ (by simp [hl0])] at hbyte
      obtain ⟨pf⟩ := finish_push { s with used := u, left := l } (by simp [hb.header, h5])
      rw [pf.fin_eq] at hbyte
      simp only [bind_ok, uncurry_apply_pair] at hbyte
      rw [settle_some] at hbyte
      refine ⟨_, hbyte, .done {
        last_eq := hlast
        at_done := rfl
        frame := pf.frame
        out_eq := rfl
        used_eq := by simp [huv]; omega
        spans_within := fun _ _ => by
          simp only [SpansWithin, pf.payload_eq, pf.end_eq]
          simp [huv]; omega
        accepted := fun _ _ => ?_
        pri_ok := priOk_of_ne _ _ _ _ (by rw [h5]; decide) (by rw [h5]; decide)
      }⟩
      have hd2 := Wire.Varint.decode_append hdec (octs (rest ++ [c]))
      rw [List.nil_append, ← octs_append, ← List.append_assoc, ← hpl] at hd2
      rw [h5]
      have hchk := check_push _ _ _ hd2
      exact ⟨{
        must_nil := by rw [hchk]
        may_nil := by rw [hchk]
        kind_eq := by rw [pf.header_eq]; simp [hb.header, h5]
        len_eq := by rw [pf.header_eq]; simp [hb.header, ← hlast]
        spec_frame := .pushPromise s.id.value.val (octs (rest ++ [c]))
        frame_eq := by rw [hchk]
        means := by
          simp only [Means, pf.payload_eq, pf.id_eq]
          refine ⟨trivial, ?_⟩
          have := seg_payload (hdr ++ a) (rest ++ [c]) pf.pp.field_section
            (by rw [pf.start_eq]; simp [hstart])
            (by rw [pf.end_eq]; simp [huv, hpl] at *; omega)
          rw [show hdr ++ (pl ++ [c]) = hdr ++ a ++ (rest ++ [c]) by simp [hpl]]
          exact this.symm
      }⟩
    · have hl0 : l.val ≠ 0 := by omega
      rw [finish_byte_more _ (by simp [hl0])] at hbyte
      simp only [bind_ok, uncurry_apply_pair] at hbyte
      rw [settle_none] at hbyte
      refine ⟨_, hbyte, .cont (by omega) {
        header := hb.header
        used := by simp [huv]; omega
        body := hb.body
        left := by simp [hlv]; omega
        short := by simp; omega
        out := hb.out
        notres := hb.notres
        lenok := hb.lenok
        setlim := hb.setlim
        phase := .after (by simp [hat]) (Or.inl h5) a (rest ++ [c]) (by simp [hpl]) hdec hstart
      }⟩
  · obtain ⟨r, hp⟩ := pb_bytes_priority { s with used := u, left := l } c (by simp [hat])
    have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp
    have hpri' : ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val = 984832 ∨
        ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val = 984833 := by
      simp only [hb.header]; exact hpri
    cases r with
    | Err e =>
      simp only at hbyte
      rw [settle_err] at hbyte
      exact ⟨_, hbyte, .err rfl ⟨e, rfl⟩ (fun _ _ => refused_priority _ _ hpri)⟩
    | Ok uu =>
      cases uu
      simp only at hbyte
      by_cases hlast : pl.length + 1 = H.length.value.val
      · have hl0 : l.val = 0 := by omega
        rw [finish_byte_last _ (by simp [hl0])] at hbyte
        obtain ⟨r2, S2, hf, hS2⟩ := finish_priority _ hpri'
        rw [hf] at hbyte
        cases r2 with
        | Ok f =>
          simp only [bind_ok, uncurry_apply_pair] at hbyte
          rw [settle_some] at hbyte
          refine ⟨_, hbyte, .done {
            last_eq := hlast
            at_done := rfl
            frame := f
            out_eq := rfl
            used_eq := by simp only [hS2, huv]; omega
            spans_within := fun h1 h2 => by rcases hpri with h | h <;> contradiction
            accepted := accepted_priority _ _ _ _ hpri
            pri_ok := fun _ => ?_
          }⟩
          obtain ⟨po⟩ := finish_priority_out _ hpri' f S2 hf
          have hfh := po.header_eq
          simp only [hb.header] at hfh
          have hd2 := Wire.Varint.decode_append hdec (octs (rest ++ [c]))
          rw [List.nil_append, ← octs_append, ← List.append_assoc, ← hpl] at hd2
          have hsg := seg_payload (hdr ++ a) (rest ++ [c]) po.update.value
            (by rw [po.start_eq]; simp [hstart])
            (by rw [po.end_eq]; simp [huv, hpl] at *; omega)
          rw [show hdr ++ a ++ (rest ++ [c]) = hdr ++ (pl ++ [c]) by simp [hpl]] at hsg
          exact ⟨{
            kind_eq := by rw [hfh]
            len_eq := by rw [hfh]; simp [← hlast]
            update := po.update
            payload_eq := po.payload_eq
            end_le := by rw [po.end_eq]; simp [huv, hb.used]
            decode_eq := by rw [po.element_eq, hsg]; exact hd2
          }⟩
        | Err e =>
          simp only [bind_ok, uncurry_apply_pair] at hbyte
          rw [settle_err] at hbyte
          exact ⟨_, hbyte, .err rfl ⟨e, rfl⟩ (fun _ _ => refused_priority _ _ hpri)⟩
      · have hl0 : l.val ≠ 0 := by omega
        rw [finish_byte_more _ (by simp [hl0])] at hbyte
        simp only [bind_ok, uncurry_apply_pair] at hbyte
        rw [settle_none] at hbyte
        refine ⟨_, hbyte, .cont (by omega) {
          header := hb.header
          used := by simp [huv]; omega
          body := hb.body
          left := by simp [hlv]; omega
          short := by simp; omega
          out := hb.out
          notres := hb.notres
          lenok := hb.lenok
          setlim := hb.setlim
          phase := .after (by simp [hat]) (Or.inr hpri) a (rest ++ [c]) (by simp [hpl]) hdec hstart
        }⟩

/-- A payload that ends inside its leading integer. -/
theorem refused_cut_id (t : Nat) (ht : IdType t) (P : List U8)
    (hP : Wire.Varint.decode (octs P) = none) : Refused t (octs P) := by
  rcases ht with h | h | h | h | h | h
  · subst h; exact refused_one 3 _ (Or.inl rfl) (exactly_none_of_short P hP)
  · subst h; exact refused_push _ hP
  · subst h; exact refused_one 7 _ (by simp [OneInt]) (exactly_none_of_short P hP)
  · subst h; exact refused_one 13 _ (by simp [OneInt]) (exactly_none_of_short P hP)
  · exact refused_priority _ _ (Or.inl h)
  · exact refused_priority _ _ (Or.inr h)

theorem oneInt_cases (t : Nat) (h : IdType t) :
    OneInt t ∨ t = 5 ∨ t = 984832 ∨ t = 984833 := by
  rcases h with h | h | h | h | h | h <;> simp [OneInt, h]

theorem exactly_of_dec (P : List U8) (n : Nat) (h : Wire.Varint.decode (octs P) = some (n, [])) :
    Http3Spec.exactlyOneVarint (octs P) = some n := by
  unfold Http3Spec.exactlyOneVarint; simp only [Http3Spec.decodeVarint, h]

/-- One octet of a payload's leading integer. -/
theorem step_id (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8)
    (hb : Body s H hdr pl) (hat : s.at = .Id) (ht : IdType H.kind.value.val)
    (hint : IntOn s.integer pl) (hstart : s.start.val = hdr.length)
    (hroom : s.used.val < Usize.max) (c : U8) :
    ∃ s', frByte s c = ok s' ∧ BodyNext s' H hdr pl c := by
  have hshort := hb.short
  have hleft := hb.left
  have hused := hb.used
  obtain ⟨u, hu, huv⟩ := usize_succ s.used hroom
  obtain ⟨l, hl, hlv⟩ := u64_pred s.left (body_short s H hdr pl hb)
  obtain ⟨i, hi, hn⟩ := int_step s.integer pl hint c
  have hSi : quic.varint.Integer.Insts.Fictionet_codecParseBytewise.byte
      ({ s with used := u, left := l } : http3.ReadFrame).integer c = ok i := hi
  have hSat : ({ s with used := u, left := l } : http3.ReadFrame).at = .Id := by simp [hat]
  rcases hn with ⟨hon, hout⟩ | ⟨idn⟩
  · have hp := pb_id_more _ c hSat i hSi hout
    by_cases hlast : pl.length + 1 = H.length.value.val
    · have hl0 : l.val = 0 := by omega
      have hp' : http3.ReadFrame.payload_byte { s with used := u, left := l } c =
          ok (.Err .Length, { s with used := u, left := l, integer := i }) := by
        rw [hp]; simp [hl0]
      have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp'
      simp only at hbyte
      rw [settle_err] at hbyte
      refine ⟨_, hbyte, .err rfl ⟨_, rfl⟩ (fun more hm => ?_)⟩
      have hm0 : more = [] := by
        apply List.eq_nil_of_length_eq_zero; simp at hm; omega
      subst hm0
      rw [List.append_nil]
      exact refused_cut_id _ ht _ (intOn_short hon).1
    · have hl0 : l.val ≠ 0 := by omega
      have hp' : http3.ReadFrame.payload_byte { s with used := u, left := l } c =
          ok (.Ok (), { s with used := u, left := l, integer := i }) := by
        rw [hp]; simp [hl0]
      have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp'
      rw [finish_byte_more _ (by simp [hl0])] at hbyte
      simp only [bind_ok, uncurry_apply_pair] at hbyte
      rw [settle_none] at hbyte
      refine ⟨_, hbyte, .cont (by omega) {
        header := hb.header
        used := by simp [huv]; omega
        body := hb.body
        left := by simp [hlv]; omega
        short := by simp; omega
        out := hb.out
        notres := hb.notres
        lenok := hb.lenok
        setlim := hb.setlim
        phase := .id (by simp [hat]) ht hon hstart
      }⟩
  · obtain ⟨idn⟩ := idn
    let v := idn.varint
    have hout := idn.out_eq
    have hdec := idn.dec_eq
    rcases oneInt_cases _ ht with hone | h5 | hpri
    · have hone' : OneInt ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val := by
        simp only [hb.header]; exact hone
      have hp := pb_id_one _ c hSat i hSi v hout hone'
      by_cases hlast : pl.length + 1 = H.length.value.val
      · have hl0 : l.val = 0 := by omega
        have hp' : http3.ReadFrame.payload_byte { s with used := u, left := l } c =
            ok (.Ok (), { s with used := u, left := l, integer := { i with out := none }, id := v, «at» := .Bytes, start := u }) := by
          rw [hp]; simp [hl0]
        have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp'
        rw [finish_byte_last _ (by simp [hl0])] at hbyte
        rw [finish_one _ (by simp [hb.header]; exact hone)] at hbyte
        simp only [bind_ok, uncurry_apply_pair] at hbyte
        rw [settle_some] at hbyte
        refine ⟨_, hbyte, .done {
          last_eq := hlast
          at_done := rfl
          frame := _
          out_eq := rfl
          used_eq := by simp [huv]; omega
          spans_within := fun _ _ => by simp only [SpansWithin, oneInt, hb.header]; split_ifs <;> trivial
          accepted := fun _ _ => ?_
          pri_ok := priOk_of_ne _ _ _ _ (by rcases hone with h | h | h <;> omega)
            (by rcases hone with h | h | h <;> omega)
        }⟩
        have hchk := check_one _ _ hone _ (exactly_of_dec _ _ hdec)
        exact ⟨{
          must_nil := by rw [hchk]
          may_nil := by rw [hchk]
          kind_eq := by simp [hb.header]
          len_eq := by simp [hb.header, ← hlast]
          spec_frame := oneIntF H.kind.value.val v.value.val
          frame_eq := by rw [hchk]
          means := by
            simp only [Means, hb.header, oneInt, oneIntF]
            rcases hone with h | h | h <;> simp [h]
        }⟩
      · have hl0 : l.val ≠ 0 := by omega
        have hp' : http3.ReadFrame.payload_byte { s with used := u, left := l } c =
            ok (.Err .Length, { s with used := u, left := l, integer := { i with out := none }, id := v, start := u }) := by
          rw [hp]; simp [hl0]
        have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp'
        simp only at hbyte
        rw [settle_err] at hbyte
        refine ⟨_, hbyte, .err rfl ⟨_, rfl⟩ (fun more hm => ?_)⟩
        have hm0 : more ≠ [] := by
          intro e; subst e; simp at hm; omega
        exact refused_one _ _ hone (exactly_none_of_more _ _ _ hdec hm0)
    · have h5' : ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val = 5 := by
        simp only [hb.header]; exact h5
      have hp := pb_id_push _ c hSat i hSi v hout h5'
      have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp
      by_cases hlast : pl.length + 1 = H.length.value.val
      · have hl0 : l.val = 0 := by omega
        rw [finish_byte_last _ (by simp [hl0])] at hbyte
        obtain ⟨pf⟩ := finish_push
          { s with used := u, left := l, integer := { i with out := none }, id := v, «at» := .Bytes, start := u }
          (by simp [hb.header]; exact h5)
        rw [pf.fin_eq] at hbyte
        simp only [bind_ok, uncurry_apply_pair] at hbyte
        rw [settle_some] at hbyte
        refine ⟨_, hbyte, .done {
          last_eq := hlast
          at_done := rfl
          frame := pf.frame
          out_eq := rfl
          used_eq := by simp [huv]; omega
          spans_within := fun _ _ => by simp only [SpansWithin, pf.payload_eq, pf.end_eq]; simp [huv]; omega
          accepted := fun _ _ => ?_
          pri_ok := priOk_of_ne _ _ _ _ (by rw [h5]; decide) (by rw [h5]; decide)
        }⟩
        have hd2 : Http3Spec.decodeVarint (octs (pl ++ [c])) = some (v.value.val, []) := hdec
        rw [h5]
        have hchk := check_push _ _ _ hd2
        exact ⟨{
          must_nil := by rw [hchk]
          may_nil := by rw [hchk]
          kind_eq := by rw [pf.header_eq]; simp [hb.header, h5]
          len_eq := by rw [pf.header_eq]; simp [hb.header, ← hlast]
          spec_frame := .pushPromise v.value.val []
          frame_eq := by rw [hchk]
          means := by
            simp only [Means, pf.payload_eq, pf.id_eq]
            refine ⟨trivial, ?_⟩
            simp [seg, pf.start_eq, pf.end_eq]
        }⟩
      · have hl0 : l.val ≠ 0 := by omega
        rw [finish_byte_more _ (by simp [hl0])] at hbyte
        simp only [bind_ok, uncurry_apply_pair] at hbyte
        rw [settle_none] at hbyte
        refine ⟨_, hbyte, .cont (by omega) {
          header := hb.header
          used := by simp [huv]; omega
          body := hb.body
          left := by simp [hlv]; omega
          short := by simp; omega
          out := hb.out
          notres := hb.notres
          lenok := hb.lenok
          setlim := hb.setlim
          phase := .after rfl (Or.inl h5) (pl ++ [c]) [] (by simp) hdec (by simp [huv]; omega)
        }⟩
    · have hpri' : ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val = 984832 ∨
          ({ s with used := u, left := l } : http3.ReadFrame).header.kind.value.val = 984833 := by
        simp only [hb.header]; exact hpri
      obtain ⟨r, S', hp, hS'⟩ := pb_id_priority _ c hSat i hSi v hout hpri'
      have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ hp
      cases r with
      | Err e =>
        simp only at hbyte
        rw [settle_err] at hbyte
        exact ⟨_, hbyte, .err rfl ⟨e, rfl⟩ (fun _ _ => refused_priority _ _ hpri)⟩
      | Ok uu =>
        cases uu
        have hS'eq := hS' rfl
        subst hS'eq
        simp only at hbyte
        by_cases hlast : pl.length + 1 = H.length.value.val
        · have hl0 : l.val = 0 := by omega
          rw [finish_byte_last _ (by simp [hl0])] at hbyte
          have hpri'' : ({ { s with used := u, left := l } with integer := { i with out := none }, id := v, «at» := .Bytes, start := u } : http3.ReadFrame).header.kind.value.val = 984832 ∨
              ({ { s with used := u, left := l } with integer := { i with out := none }, id := v, «at» := .Bytes, start := u } : http3.ReadFrame).header.kind.value.val = 984833 := by
            simp only [hb.header]; exact hpri
          obtain ⟨r2, S2, hf, hS2⟩ := finish_priority _ hpri''
          rw [hf] at hbyte
          cases r2 with
          | Ok f =>
            simp only [bind_ok, uncurry_apply_pair] at hbyte
            rw [settle_some] at hbyte
            refine ⟨_, hbyte, .done {
              last_eq := hlast
              at_done := rfl
              frame := f
              out_eq := rfl
              used_eq := by simp only [hS2, huv]; omega
              spans_within := fun h1 h2 => by rcases hpri with h | h <;> contradiction
              accepted := accepted_priority _ _ _ _ hpri
              pri_ok := fun _ => ?_
            }⟩
            obtain ⟨po⟩ := finish_priority_out _ hpri'' f S2 hf
            have hfh := po.header_eq
            simp only [hb.header] at hfh
            have hd2 : Http3Spec.decodeVarint (octs (pl ++ [c])) = some (v.value.val, []) := hdec
            exact ⟨{
              kind_eq := by rw [hfh]
              len_eq := by rw [hfh]; simp [← hlast]
              update := po.update
              payload_eq := po.payload_eq
              end_le := by rw [po.end_eq]; simp [huv, hb.used]
              decode_eq := by rw [po.element_eq]; simpa [seg, po.start_eq, po.end_eq] using hd2
            }⟩
          | Err e =>
            simp only [bind_ok, uncurry_apply_pair] at hbyte
            rw [settle_err] at hbyte
            exact ⟨_, hbyte, .err rfl ⟨e, rfl⟩ (fun _ _ => refused_priority _ _ hpri)⟩
        · have hl0 : l.val ≠ 0 := by omega
          rw [finish_byte_more _ (by simp [hl0])] at hbyte
          simp only [bind_ok, uncurry_apply_pair] at hbyte
          rw [settle_none] at hbyte
          refine ⟨_, hbyte, .cont (by omega) {
            header := hb.header
            used := by simp [huv]; omega
            body := hb.body
            left := by simp [hlv]; omega
            short := by simp; omega
            out := hb.out
            notres := hb.notres
            lenok := hb.lenok
            setlim := hb.setlim
            phase := .after rfl (Or.inr hpri) (pl ++ [c]) [] (by simp) hdec (by simp [huv]; omega)
          }⟩

/-- One octet of a SETTINGS payload. -/
theorem step_settings (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8)
    (hb : Body s H hdr pl) (hat : s.at = .Settings) (ht : H.kind.value.val = 4)
    (ps : List Http3Spec.Setting) (e r : List U8) (hpl : pl = e ++ r) (hset : SetAt s.settings ps e r)
    (hroom : s.used.val < Usize.max) (c : U8) :
    ∃ s', frByte s c = ok s' ∧ BodyNext s' H hdr pl c := by
  have hshort := hb.short
  have hleft := hb.left
  have hused := hb.used
  have hlim := hb.setlim ht
  obtain ⟨u, hu, huv⟩ := usize_succ s.used hroom
  obtain ⟨l, hl, hlv⟩ := u64_pred s.left (body_short s H hdr pl hb)
  have hroom' : e.length + r.length < 2048 := by
    have : pl.length = e.length + r.length := by simp [hpl]
    omega
  obtain ⟨rs, hrs, hn⟩ := set_step s.settings ps e r hset hroom' c
  have hSat : ({ s with used := u, left := l } : http3.ReadFrame).at = .Settings := by simp [hat]
  have hpb := pb_settings { s with used := u, left := l } c hSat rs hrs
  have hk4 : ({ s with used := u, left := l, settings := rs } : http3.ReadFrame).header.kind.value.val = 4 := by
    simp [hb.header, ht]
  cases hn with
  | cont hA =>
    have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ (hpb.1 hA.out)
    by_cases hlast : pl.length + 1 = H.length.value.val
    · have hl0 : l.val = 0 := by omega
      rw [finish_byte_last _ (by simp [hl0])] at hbyte
      rw [finish_settings_cut _ hk4 ps e (r ++ [c]) hA (by simp)] at hbyte
      simp only [bind_ok, uncurry_apply_pair] at hbyte
      rw [settle_err] at hbyte
      refine ⟨_, hbyte, .err rfl ⟨_, rfl⟩ (fun more hm => ?_)⟩
      have hm0 : more = [] := by
        apply List.eq_nil_of_length_eq_zero; simp at hm; omega
      subst hm0
      rw [List.append_nil, ht]
      apply refused_settings
      left
      rw [hpl, List.append_assoc]
      exact (set_end_cut rs ps e (r ++ [c]) hA (by simp)).2
    · have hl0 : l.val ≠ 0 := by omega
      rw [finish_byte_more _ (by simp [hl0])] at hbyte
      simp only [bind_ok, uncurry_apply_pair] at hbyte
      rw [settle_none] at hbyte
      refine ⟨_, hbyte, .cont (by omega) {
        header := hb.header
        used := by simp [huv]; omega
        body := hb.body
        left := by simp [hlv]; omega
        short := by simp; omega
        out := hb.out
        notres := hb.notres
        lenok := hb.lenok
        setlim := hb.setlim
        phase := .settings (by simp [hat]) ht ps e (r ++ [c]) (by simp [hpl]) hA
      }⟩
  | entry st hB =>
    have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ (hpb.1 hB.out)
    by_cases hlast : pl.length + 1 = H.length.value.val
    · have hl0 : l.val = 0 := by omega
      rw [finish_byte_last _ (by simp [hl0])] at hbyte
      have hrsu : rs.used.val = (e ++ r ++ [c]).length := by rw [hB.used]; simp
      have hov : ({ s with used := u, left := l, settings := rs } : http3.ReadFrame).body.val +
          ({ s with used := u, left := l, settings := rs } : http3.ReadFrame).settings.used.val ≤ Usize.max := by
        simp only [hb.body, hrsu]
        simp [hpl] at hused ⊢
        omega
      obtain ⟨sf⟩ := finish_settings_whole _ hk4 _ _ hB hov
      rw [sf.fin_eq] at hbyte
      simp only [bind_ok, uncurry_apply_pair] at hbyte
      rw [settle_some] at hbyte
      have hplc : pl ++ [c] = e ++ r ++ [c] := by simp [hpl]
      refine ⟨_, hbyte, .done {
        last_eq := hlast
        at_done := rfl
        frame := _
        out_eq := rfl
        used_eq := by simp [sf.used_eq, huv]; omega
        spans_within := fun _ _ => by
          simp only [SpansWithin]
          rw [sf.end_eq]; simp only [hrsu, hb.body]
          simp [hpl] at hlast ⊢; omega
        accepted := fun _ _ => ?_
        pri_ok := priOk_of_ne _ _ _ _ (by rw [ht]; decide) (by rw [ht]; decide)
      }⟩
      obtain ⟨hend, hparams⟩ := set_end_whole rs (ps ++ [st]) (e ++ r ++ [c]) hB
      rw [hplc, ht]
      have hchk := check_settings _ _ hparams (fun st h => (hB.valid st h).1) hB.nodup
      exact ⟨{
        must_nil := by rw [hchk]
        may_nil := by rw [hchk]
        kind_eq := by simp [hb.header, ht]
        len_eq := by simp [hb.header, ← hlast, hpl]; omega
        spec_frame := .settings (ps ++ [st])
        frame_eq := by rw [hchk]
        means := by
          simp only [Means]
          refine ⟨?_, by rw [hB.count]⟩
          rw [← hplc]
          apply seg_payload
          · simp [sf.start_eq, hb.body]
          · rw [sf.end_eq, hrsu, hb.body, hplc]; simp; omega
      }⟩
    · have hl0 : l.val ≠ 0 := by omega
      rw [finish_byte_more _ (by simp [hl0])] at hbyte
      simp only [bind_ok, uncurry_apply_pair] at hbyte
      rw [settle_none] at hbyte
      refine ⟨_, hbyte, .cont (by omega) {
        header := hb.header
        used := by simp [huv]; omega
        body := hb.body
        left := by simp [hlv]; omega
        short := by simp; omega
        out := hb.out
        notres := hb.notres
        lenok := hb.lenok
        setlim := hb.setlim
        phase := .settings (by simp [hat]) ht (ps ++ [st]) (e ++ r ++ [c]) [] (by simp [hpl]) hB
      }⟩
  | err hd herr hbad =>
    obtain ⟨err, hout⟩ := herr
    have hbyte := byte_body s c u hu l hl (by simp [hat]) (by simp [hat]) hb.out _ _ (hpb.2 err hout)
    simp only at hbyte
    rw [settle_err] at hbyte
    refine ⟨_, hbyte, .err rfl ⟨_, rfl⟩ (fun more _ => ?_)⟩
    rw [ht]
    apply refused_settings
    have := hbad more
    rw [show pl ++ [c] ++ more = e ++ r ++ [c] ++ more by simp [hpl]]
    exact this

/-- One octet of a payload. -/
theorem body_step (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl : List U8)
    (hb : Body s H hdr pl) (hroom : s.used.val < Usize.max) (c : U8) :
    ∃ s', frByte s c = ok s' ∧ BodyNext s' H hdr pl c := by
  cases hb.phase with
  | id hat ht hint hstart => exact step_id s H hdr pl hb hat ht hint hstart hroom c
  | settings hat ht ps e r hpl hset => exact step_settings s H hdr pl hb hat ht ps e r hpl hset hroom c
  | bytes hat ht h4 hstart => exact step_bytes s H hdr pl hb hat ht h4 hstart hroom c
  | after hat ht a rest hpl hdec hstart => exact step_after s H hdr pl hb hat ht a rest hpl hdec hstart hroom c

#print axioms Http3Rfc.Frame.body_step

end Http3Rfc.Frame
