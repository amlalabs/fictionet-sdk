import SshProofs.Lemmas.Readers

/-! # Effect lemmas for transport message body parsers

`Disconnect.parse`, `Disconnect.fits`, `Ignore.parse`, `Ignore.fits`,
`Debug.parse`, `Debug.fits`, `Service.parse`, and `algorithms`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshMessages

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders

theorem spb_length (l : List U8) (sp : fictionet_codec.parse.Span) (h1 : sp.start.val ≤ sp.end.val)
    (h2 : sp.end.val ≤ l.length) : (spb l sp).length = sp.end.val - sp.start.val := by
  simp [spb, List.slice]
  omega

theorem append_split {p q A B : Bytes} (h : p ++ A = q ++ B) (hl : p.length = q.length) :
    p = q ∧ A = B := List.append_inj h hl

/-- Peels a uint32 off two descriptions of the same bytes. -/
theorem peel_u32 {x y : UInt32} {A B : Bytes} (h : encU32 x ++ A = encU32 y ++ B) : A = B :=
  (append_split h (by simp [encU32_length])).2

/-- Peels a string off two descriptions of the same bytes. -/
theorem peel_str {x y : Bytes} {A B : Bytes} (hx : x.length < 2 ^ 32) (hy : y.length < 2 ^ 32)
    (h : encStr x ++ A = encStr y ++ B) : x = y ∧ A = B :=
  encStr_prefix x y A B hx hy h

/-! ## SSH_MSG_DISCONNECT (RFC 4253 section 11.1) -/

theorem disconnect_fits_spec (d : ssh.Disconnect) :
    ssh.Disconnect.fits d ⦃ r =>
      r = if 13 + (d.description.end.val - d.description.start.val) +
          (d.language.end.val - d.language.start.val) ≤ 32768
        then .Ok () else .Err .Length ⦄ := by
  unfold ssh.Disconnect.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq d.description
  obtain ⟨l2, hl2, hl2v⟩ := span_len_eq d.language
  simp only [hl1, hl2, bind_ok, ssh.DISCONNECT_FIXED]
  have hmax := usize_max_ge
  step*
  simp only [lift, bind_ok]
  rw [fits_eq, WP.spec_ok]
  simp only [core.num.Usize.saturating_add_val_eq]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

/-- Named postcondition of a successful `ssh.Disconnect.parse`. -/
structure DisconnectReadOk (source : Slice U8) (a : Usize) (d : ssh.Disconnect) (n : Usize)
    (c : U32) : Prop where
  in_bounds : n.val ≤ source.length
  code_eq : ssh.DisconnectReason.code d.reason = ok c
  desc_utf8 : validUtf8 (spb source.val d.description) = true
  lang_ok : validLangTag (spb source.val d.language) = true
  total_le : 13 + (spb source.val d.description).length + (spb source.val d.language).length ≤ 32768
  drop_eq : (octs source.val).drop a.val = encU32 (UInt32.ofNat c.val) ++
    encStr (spb source.val d.description) ++ encStr (spb source.val d.language) ++
    (octs source.val).drop n.val

/-- Wire fields of a candidate `SSH_MSG_DISCONNECT` body. -/
structure DisconnectWireData where
  code : UInt32
  desc : Bytes
  lang : Bytes
  rest : Bytes

/-- Named wire representation of a valid `SSH_MSG_DISCONNECT` body. -/
structure DisconnectWire (source : Slice U8) (a : Usize) (w : DisconnectWireData) : Prop where
  drop_eq : (octs source.val).drop a.val = encU32 w.code ++ encStr w.desc ++ encStr w.lang ++ w.rest
  desc_utf8 : validUtf8 w.desc = true
  lang_ok : validLangTag w.lang = true
  total_le : 13 + w.desc.length + w.lang.length ≤ 32768

def DisconnectRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.Disconnect × Usize) ssh.Error → Prop
  | .Ok (d, n) => ∃ c : U32, DisconnectReadOk source a d n c
  | .Err _ => ¬ ∃ w : DisconnectWireData, DisconnectWire source a w

theorem disconnect_parse_spec (source : Slice U8) (a : Usize) :
    ssh.Disconnect.parse source a ⦃ r => DisconnectRead source a r ⦄ := by
  unfold ssh.Disconnect.parse
  have hl : source.val.length = source.length := rfl
  apply WP.spec_bind (uint32_spec source a)
  intro r h
  rcases r with ⟨code, at1⟩ | e <;> simp only [U32Read] at h
  · obtain ⟨h1, h1l, hd1⟩ := h
    trysimp
    step*
    apply WP.spec_bind (field_spec source at1 .Utf8)
    intro r2 h2
    rcases r2 with ⟨desc, at2⟩ | e2 <;> simp only [FieldRead] at h2
    · have hs2 := h2.start_eq
      have he2 := h2.end_eq
      have h2l := h2.in_bounds
      have hge2 := h2.ge_start
      have hlen2 : (spb source.val desc).length ≤ 32768 := h2.len_le
      have hc2 := h2.rule_ok
      have hd2 := h2.drop_eq
      trysimp
      step*
      apply WP.spec_bind (field_spec source at2 .Language)
      intro r3 h3
      rcases r3 with ⟨lang, at3⟩ | e3 <;> simp only [FieldRead] at h3
      · have hs3 := h3.start_eq
        have he3 := h3.end_eq
        have h3l := h3.in_bounds
        have hge3 := h3.ge_start
        have hlen3 : (spb source.val lang).length ≤ 32768 := h3.len_le
        have hc3 := h3.rule_ok
        have hd3 := h3.drop_eq
        trysimp
        step*
        obtain ⟨dr, hdr, hcode⟩ := reason_of_code code
        rw [hdr]
        simp only [bind_ok]
        have hdl := spb_length source.val desc (by scalar_tac) (by rw [he2]; exact h2l)
        have hll := spb_length source.val lang (by scalar_tac) (by rw [he3]; exact h3l)
        apply WP.spec_bind (disconnect_fits_spec _)
        intro rf hrf
        rw [hrf, ← hdl, ← hll]
        have hchain : (octs source.val).drop a.val = encU32 (UInt32.ofNat code.val) ++
            encStr (spb source.val desc) ++ encStr (spb source.val lang) ++
            (octs source.val).drop at3.val := by
          rw [hd1, hd2, hd3]; simp only [List.append_assoc]
        by_cases hfit : 13 + (spb source.val desc).length + (spb source.val lang).length ≤ 32768
        · rw [ite_pos' hfit]
          simp only [bind_ok, WP.spec_ok, DisconnectRead]
          exact ⟨code, {
            in_bounds := h3l
            code_eq := hcode
            desc_utf8 := hc2
            lang_ok := hc3
            total_le := hfit
            drop_eq := hchain
          }⟩
        · rw [ite_neg' hfit]
          simp only [bind_ok, WP.spec_ok, DisconnectRead]
          rintro ⟨w, dw⟩
          have hx' := dw.drop_eq
          have hsum := dw.total_le
          rw [hchain] at hx'
          simp only [List.append_assoc] at hx'
          have e1 := peel_u32 hx'
          obtain ⟨hd_eq, e2⟩ := peel_str (by omega) (by omega) e1
          obtain ⟨hl_eq, -⟩ := peel_str (by omega) (by omega) e2
          rw [hd_eq, hl_eq] at hfit
          exact hfit hsum
      · trysimp
        simp only [WP.spec_ok, DisconnectRead]
        rintro ⟨w, dw⟩
        have hx' := dw.drop_eq
        have hsum := dw.total_le
        rw [hd1, hd2] at hx'
        simp only [List.append_assoc] at hx'
        have e1 := peel_u32 hx'
        obtain ⟨-, e2⟩ := peel_str (by omega) (by omega) e1
        refine h3 ⟨w.lang, w.rest, ?_⟩
        exact ⟨e2, by simp only [climit]; omega, dw.lang_ok⟩
    · trysimp
      simp only [WP.spec_ok, DisconnectRead]
      rintro ⟨w, dw⟩
      have hx' := dw.drop_eq
      have hsum := dw.total_le
      rw [hd1] at hx'
      simp only [List.append_assoc] at hx'
      have e1 := peel_u32 hx'
      refine h2 ⟨w.desc, encStr w.lang ++ w.rest, ?_⟩
      exact ⟨e1, by simp only [climit]; omega, dw.desc_utf8⟩
  · obtain ⟨rfl, h4⟩ := h
    trysimp
    simp only [WP.spec_ok, DisconnectRead]
    rintro ⟨w, dw⟩
    have := congrArg List.length dw.drop_eq
    simp only [List.length_drop, octs_length, List.length_append, encU32_length,
      encStr_length] at this
    omega

/-! ## SSH_MSG_IGNORE (RFC 4253 section 11.2) -/

theorem ignore_fits_spec (d : ssh.Ignore) :
    ssh.Ignore.fits d ⦃ r =>
      r = if 5 + (d.data.end.val - d.data.start.val) ≤ 32768
        then .Ok () else .Err .Length ⦄ := by
  unfold ssh.Ignore.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq d.data
  simp only [hl1, bind_ok, ssh.MAX_DATA, SshReaders.max_payload_eq]
  step*

def IgnoreRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.Ignore × Usize) ssh.Error → Prop
  | .Ok (d, n) => n.val ≤ source.length ∧ 5 + (spb source.val d.data).length ≤ 32768 ∧
      (octs source.val).drop a.val = encStr (spb source.val d.data) ++ (octs source.val).drop n.val
  | .Err _ => ¬ ∃ (x rest : Bytes), (octs source.val).drop a.val = encStr x ++ rest ∧
      5 + x.length ≤ 32768

theorem ignore_parse_spec (source : Slice U8) (a : Usize) :
    ssh.Ignore.parse source a ⦃ r => IgnoreRead source a r ⦄ := by
  unfold ssh.Ignore.parse
  have hl : source.val.length = source.length := rfl
  apply WP.spec_bind (field_spec source a .Binary)
  intro r h
  rcases r with ⟨data, at1⟩ | e <;> simp only [FieldRead] at h
  · have hs := h.start_eq
    have he := h.end_eq
    have h1l := h.in_bounds
    have hge := h.ge_start
    have hlen : (spb source.val data).length ≤ 32768 := h.len_le
    have hd := h.drop_eq
    trysimp
    step*
    have hdl := spb_length source.val data (by scalar_tac) (by rw [he]; exact h1l)
    apply WP.spec_bind (ignore_fits_spec _)
    intro rf hrf
    rw [hrf, ← hdl]
    by_cases hfit : 5 + (spb source.val data).length ≤ 32768
    · rw [ite_pos' hfit]
      simp only [bind_ok, WP.spec_ok, IgnoreRead]
      exact ⟨h1l, hfit, hd⟩
    · rw [ite_neg' hfit]
      simp only [bind_ok, WP.spec_ok, IgnoreRead]
      rintro ⟨x, rest, hx, hsum⟩
      rw [hd] at hx
      obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) hx
      exact hfit hsum
  · trysimp
    simp only [WP.spec_ok, IgnoreRead]
    rintro ⟨x, rest, hx, hsum⟩
    refine h ⟨x, rest, ?_⟩
    exact ⟨hx, by simp only [climit]; omega, rfl⟩

/-! ## SSH_MSG_DEBUG (RFC 4253 section 11.3) -/

theorem debug_fits_spec (d : ssh.Debug) :
    ssh.Debug.fits d ⦃ r =>
      r = if 10 + (d.message.end.val - d.message.start.val) +
          (d.language.end.val - d.language.start.val) ≤ 32768
        then .Ok () else .Err .Length ⦄ := by
  unfold ssh.Debug.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq d.message
  obtain ⟨l2, hl2, hl2v⟩ := span_len_eq d.language
  simp only [hl1, hl2, bind_ok, ssh.DEBUG_FIXED]
  have hmax := usize_max_ge
  step*
  simp only [lift, bind_ok]
  rw [fits_eq, WP.spec_ok]
  simp only [core.num.Usize.saturating_add_val_eq]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

/-- Named postcondition of a successful `ssh.Debug.parse`. -/
structure DebugReadOk (source : Slice U8) (a : Usize) (d : ssh.Debug) (n : Usize) : Prop where
  in_bounds : n.val ≤ source.length
  msg_utf8 : validUtf8 (spb source.val d.message) = true
  lang_ok : validLangTag (spb source.val d.language) = true
  total_le : 10 + (spb source.val d.message).length + (spb source.val d.language).length ≤ 32768
  drop_eq : (octs source.val).drop a.val = oct d.always_display.value ::
    (encStr (spb source.val d.message) ++ encStr (spb source.val d.language) ++
      (octs source.val).drop n.val)

/-- Wire fields of a candidate `SSH_MSG_DEBUG` body. -/
structure DebugWireData where
  flag : UInt8
  msg : Bytes
  lang : Bytes
  rest : Bytes

/-- Named wire representation of a valid `SSH_MSG_DEBUG` body. -/
structure DebugWire (source : Slice U8) (a : Usize) (w : DebugWireData) : Prop where
  drop_eq : (octs source.val).drop a.val = w.flag :: (encStr w.msg ++ encStr w.lang ++ w.rest)
  msg_utf8 : validUtf8 w.msg = true
  lang_ok : validLangTag w.lang = true
  total_le : 10 + w.msg.length + w.lang.length ≤ 32768

def DebugRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.Debug × Usize) ssh.Error → Prop
  | .Ok (d, n) => DebugReadOk source a d n
  | .Err _ => ¬ ∃ w : DebugWireData, DebugWire source a w

theorem debug_parse_spec (source : Slice U8) (a : Usize) :
    ssh.Debug.parse source a ⦃ r => DebugRead source a r ⦄ := by
  unfold ssh.Debug.parse
  have hl : source.val.length = source.length := rfl
  apply WP.spec_bind (boolean_parse_spec source a)
  intro r h
  rcases r with ⟨ad, at1⟩ | e <;> simp only [BoolRead] at h
  · obtain ⟨h1, h1l, hd1⟩ := h
    trysimp
    step*
    apply WP.spec_bind (field_spec source at1 .Utf8)
    intro r2 h2
    rcases r2 with ⟨msg, at2⟩ | e2 <;> simp only [FieldRead] at h2
    · have hs2 := h2.start_eq
      have he2 := h2.end_eq
      have h2l := h2.in_bounds
      have hge2 := h2.ge_start
      have hlen2 : (spb source.val msg).length ≤ 32768 := h2.len_le
      have hc2 := h2.rule_ok
      have hd2 := h2.drop_eq
      trysimp
      step*
      apply WP.spec_bind (field_spec source at2 .Language)
      intro r3 h3
      rcases r3 with ⟨lang, at3⟩ | e3 <;> simp only [FieldRead] at h3
      · have hs3 := h3.start_eq
        have he3 := h3.end_eq
        have h3l := h3.in_bounds
        have hge3 := h3.ge_start
        have hlen3 : (spb source.val lang).length ≤ 32768 := h3.len_le
        have hc3 := h3.rule_ok
        have hd3 := h3.drop_eq
        trysimp
        step*
        have hdl := spb_length source.val msg (by scalar_tac) (by rw [he2]; exact h2l)
        have hll := spb_length source.val lang (by scalar_tac) (by rw [he3]; exact h3l)
        apply WP.spec_bind (debug_fits_spec _)
        intro rf hrf
        rw [hrf, ← hdl, ← hll]
        have hchain : (octs source.val).drop a.val = oct ad.value ::
            (encStr (spb source.val msg) ++ encStr (spb source.val lang) ++
              (octs source.val).drop at3.val) := by
          rw [hd1, hd2, hd3]; simp only [List.append_assoc]
        by_cases hfit : 10 + (spb source.val msg).length + (spb source.val lang).length ≤ 32768
        · rw [ite_pos' hfit]
          simp only [bind_ok, WP.spec_ok, DebugRead]
          exact {
            in_bounds := h3l
            msg_utf8 := hc2
            lang_ok := hc3
            total_le := hfit
            drop_eq := hchain
          }
        · rw [ite_neg' hfit]
          simp only [bind_ok, WP.spec_ok, DebugRead]
          rintro ⟨w, dw⟩
          have hx' := dw.drop_eq
          have hsum := dw.total_le
          rw [hchain] at hx'
          simp only [List.cons.injEq, List.append_assoc] at hx'
          obtain ⟨hm_eq, e2⟩ := peel_str (by omega) (by omega) hx'.2
          obtain ⟨hl_eq, -⟩ := peel_str (by omega) (by omega) e2
          rw [hm_eq, hl_eq] at hfit
          exact hfit hsum
      · trysimp
        simp only [WP.spec_ok, DebugRead]
        rintro ⟨w, dw⟩
        have hx' := dw.drop_eq
        have hsum := dw.total_le
        rw [hd1, hd2] at hx'
        simp only [List.cons.injEq, List.append_assoc] at hx'
        obtain ⟨-, e2⟩ := peel_str (by omega) (by omega) hx'.2
        refine h3 ⟨w.lang, w.rest, ?_⟩
        exact ⟨e2, by simp only [climit]; omega, dw.lang_ok⟩
    · trysimp
      simp only [WP.spec_ok, DebugRead]
      rintro ⟨w, dw⟩
      have hx' := dw.drop_eq
      have hsum := dw.total_le
      rw [hd1] at hx'
      simp only [List.cons.injEq, List.append_assoc] at hx'
      refine h2 ⟨w.msg, encStr w.lang ++ w.rest, ?_⟩
      exact ⟨hx'.2, by simp only [climit]; omega, dw.msg_utf8⟩
  · obtain ⟨rfl, h4⟩ := h
    trysimp
    simp only [WP.spec_ok, DebugRead]
    rintro ⟨w, dw⟩
    have := congrArg List.length dw.drop_eq
    simp only [List.length_drop, octs_length, List.length_cons] at this
    omega

/-! ## SSH_MSG_SERVICE_REQUEST and SSH_MSG_SERVICE_ACCEPT (RFC 4253 section 10) -/

theorem validAlgName_length (x : Bytes) (h : validAlgName x = true) : x.length ≤ 64 := by
  unfold validAlgName at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.1
  exact h1.1.2

def ServiceRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.Service × Usize) ssh.Error → Prop
  | .Ok (s, n) => n.val ≤ source.length ∧ validAlgName (spb source.val s.name) = true ∧
      (octs source.val).drop a.val = encStr (spb source.val s.name) ++ (octs source.val).drop n.val
  | .Err _ => ¬ ∃ (x rest : Bytes), (octs source.val).drop a.val = encStr x ++ rest ∧
      validAlgName x = true

theorem service_parse_spec (source : Slice U8) (a : Usize) :
    ssh.Service.parse source a ⦃ r => ServiceRead source a r ⦄ := by
  unfold ssh.Service.parse
  apply WP.spec_bind (field_spec source a .Name)
  intro r h
  rcases r with ⟨nm, at1⟩ | e <;> simp only [FieldRead] at h
  · tryok
    simp only [WP.spec_ok, ServiceRead]
    exact ⟨h.in_bounds, h.rule_ok, h.drop_eq⟩
  · tryerr
    simp only [ServiceRead]
    rintro ⟨x, rest, hx, hv⟩
    refine h ⟨x, rest, ?_⟩
    exact ⟨hx, by simp only [climit]; exact validAlgName_length x hv, hv⟩

/-! ## Non-empty algorithm lists (`ssh.algorithms`) -/

/-- Named postcondition of a successful `ssh.algorithms` read. -/
structure AlgReadOk (source : Slice U8) (a : Usize) (sp : fictionet_codec.parse.Span) (n : Usize) : Prop where
  start_eq : sp.start.val = a.val + 4
  end_eq : sp.end = n
  in_bounds : n.val ≤ source.length
  ge_start : a.val + 4 ≤ n.val
  len_le : (spb source.val sp).length ≤ 32768
  rule_ok : contentRule .Names (spb source.val sp) = true
  nonempty : spb source.val sp ≠ []
  drop_eq : (octs source.val).drop a.val = encStr (spb source.val sp) ++ (octs source.val).drop n.val

/-- Named wire representation of a valid non-empty algorithm list. -/
structure AlgWire (source : Slice U8) (a : Usize) (x rest : Bytes) : Prop where
  drop_eq : (octs source.val).drop a.val = encStr x ++ rest
  len_le : x.length ≤ 32768
  nonempty : x ≠ []
  rule_ok : contentRule .Names x = true

def AlgRead (source : Slice U8) (a : Usize) :
    core.result.Result (fictionet_codec.parse.Span × Usize) ssh.Error → Prop
  | .Ok (sp, n) => AlgReadOk source a sp n
  | .Err _ => ¬ ∃ x rest, AlgWire source a x rest

theorem algorithms_spec (source : Slice U8) (a : Usize) :
    ssh.algorithms source a ⦃ r => AlgRead source a r ⦄ := by
  unfold ssh.algorithms
  apply WP.spec_bind (field_spec source a .Names)
  intro r h
  rcases r with ⟨sp, n⟩ | e <;> simp only [FieldRead] at h
  · have hs := h.start_eq
    have he := h.end_eq
    have hnl := h.in_bounds
    have hge := h.ge_start
    have hlen : (spb source.val sp).length ≤ 32768 := h.len_le
    have hc := h.rule_ok
    have hd := h.drop_eq
    trysimp
    step*
    simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
    have hsl := spb_length source.val sp (by rw [hs, he]; exact hge) (by rw [he]; exact hnl)
    by_cases hz : sp.end ≤ sp.start
    · rw [ite_pos' (by simpa using hz)]
      simp only [WP.spec_ok, AlgRead]
      rintro ⟨x, rest, aw⟩
      have hx := aw.drop_eq
      have hxl := aw.len_le
      rw [hd] at hx
      obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) hx
      apply aw.nonempty
      apply List.eq_nil_of_length_eq_zero
      scalar_tac
    · rw [ite_neg' (by simpa using hz)]
      simp only [WP.spec_ok, AlgRead]
      exact {
        start_eq := hs
        end_eq := he
        in_bounds := hnl
        ge_start := hge
        len_le := hlen
        rule_ok := hc
        nonempty := by
          intro e0
          have := congrArg List.length e0
          simp only [List.length_nil] at this
          scalar_tac
        drop_eq := hd
      }
  · trysimp
    simp only [WP.spec_ok, AlgRead]
    rintro ⟨x, rest, aw⟩
    refine h ⟨x, rest, ?_⟩
    exact ⟨aw.drop_eq, by simp only [climit]; exact aw.len_le, aw.rule_ok⟩

end SshMessages
