import SshProofs.Lemmas.Readers

/-! # The transport messages of `protocols/ssh/src/ssh.rs` over the translation

Each body parser (`Disconnect::parse`, `Ignore::parse`, `Debug::parse`,
`Service::parse`, `KexInit::parse`) against the RFC 4251 section 5
encodings of its fields: when it succeeds it consumed exactly the encoding
of the fields it gives, each following its content rule; when it fails no
such encoding of fields that follow the rules is in front of it. -/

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

def DisconnectRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.Disconnect × Usize) ssh.Error → Prop
  | .Ok (d, n) => n.val ≤ source.length ∧
      ∃ c : U32, ssh.DisconnectReason.code d.reason = ok c ∧
        validUtf8 (spb source.val d.description) = true ∧
        validLangTag (spb source.val d.language) = true ∧
        13 + (spb source.val d.description).length + (spb source.val d.language).length ≤ 32768 ∧
        (octs source.val).drop a.val = encU32 (UInt32.ofNat c.val) ++
          encStr (spb source.val d.description) ++ encStr (spb source.val d.language) ++
          (octs source.val).drop n.val
  | .Err _ => ¬ ∃ (c : UInt32) (d l rest : Bytes),
      (octs source.val).drop a.val = encU32 c ++ encStr d ++ encStr l ++ rest ∧
      validUtf8 d = true ∧ validLangTag l = true ∧ 13 + d.length + l.length ≤ 32768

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
    · obtain ⟨hs2, he2, h2l, hge2, hlen2, hc2, hd2⟩ := h2
      simp only [climit] at hlen2
      trysimp
      step*
      apply WP.spec_bind (field_spec source at2 .Language)
      intro r3 h3
      rcases r3 with ⟨lang, at3⟩ | e3 <;> simp only [FieldRead] at h3
      · obtain ⟨hs3, he3, h3l, hge3, hlen3, hc3, hd3⟩ := h3
        trysimp
        step*
        obtain ⟨dr, hdr, hcode⟩ := reason_of_code code
        rw [hdr]
        simp only [bind_ok]
        unfold ssh.Disconnect.fits
        obtain ⟨l1, hl1, hl1v⟩ := span_len_eq desc
        obtain ⟨l2, hl2, hl2v⟩ := span_len_eq lang
        have hdl := spb_length source.val desc (by scalar_tac) (by rw [he2]; exact h2l)
        have hll := spb_length source.val lang (by scalar_tac) (by rw [he3]; exact h3l)
        have hlen2' : (spb source.val desc).length ≤ 32768 := hlen2
        have hlen3' : (spb source.val lang).length ≤ 32768 := hlen3
        simp only [hl1, hl2, bind_ok, ssh.DISCONNECT_FIXED]
        step*
        rename_i x _ hx
        simp only [lift, bind_ok]
        have hs1 := sat_add_eq x l1 (by scalar_tac)
        have hs12 := sat_add_eq (core.num.Usize.saturating_add x l1) l2 (by scalar_tac)
        rw [fits_eq]
        have hchain : (octs source.val).drop a.val = encU32 (UInt32.ofNat code.val) ++
            encStr (spb source.val desc) ++ encStr (spb source.val lang) ++
            (octs source.val).drop at3.val := by
          rw [hd1, hd2, hd3]; simp only [List.append_assoc]
        by_cases hfit : 13 + (spb source.val desc).length + (spb source.val lang).length ≤ 32768
        · rw [ite_pos' (by scalar_tac)]
          simp only [bind_ok, WP.spec_ok, DisconnectRead]
          exact ⟨h3l, code, hcode, hc2, hc3, hfit, hchain⟩
        · rw [ite_neg' (by scalar_tac)]
          simp only [bind_ok, bind_tc_ok, WP.spec_ok, DisconnectRead]
          rintro ⟨c, d, l, rest, hx', hu, ht, hsum⟩
          rw [hchain] at hx'
          simp only [List.append_assoc] at hx'
          have e1 := peel_u32 hx'
          obtain ⟨rfl, e2⟩ := peel_str (by omega) (by omega) e1
          obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) e2
          exact hfit hsum
      · trysimp
        simp only [WP.spec_ok, DisconnectRead]
        rintro ⟨c, d, l, rest, hx', hu, ht, hsum⟩
        rw [hd1, hd2] at hx'
        simp only [List.append_assoc] at hx'
        have e1 := peel_u32 hx'
        obtain ⟨rfl, e2⟩ := peel_str (by omega) (by omega) e1
        exact h3 ⟨l, rest, e2, by simp only [climit]; omega, ht⟩
    · trysimp
      simp only [WP.spec_ok, DisconnectRead]
      rintro ⟨c, d, l, rest, hx', hu, ht, hsum⟩
      rw [hd1] at hx'
      simp only [List.append_assoc] at hx'
      have e1 := peel_u32 hx'
      exact h2 ⟨d, encStr l ++ rest, e1, by simp only [climit]; omega, hu⟩
  · obtain ⟨rfl, h4⟩ := h
    trysimp
    simp only [WP.spec_ok, DisconnectRead]
    rintro ⟨c, d, l, rest, hx', -, -, -⟩
    have := congrArg List.length hx'
    simp only [List.length_drop, octs_length, List.length_append, encU32_length,
      encStr_length] at this
    omega

/-! ## SSH_MSG_IGNORE (RFC 4253 section 11.2) -/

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
  · obtain ⟨hs, he, h1l, hge, hlen, -, hd⟩ := h
    simp only [climit] at hlen
    trysimp
    step*
    unfold ssh.Ignore.fits
    obtain ⟨l1, hl1, hl1v⟩ := span_len_eq data
    have hdl := spb_length source.val data (by scalar_tac) (by rw [he]; exact h1l)
    simp only [hl1, bind_ok, ssh.MAX_DATA, ssh.MAX_PAYLOAD]
    step*
    by_cases hfit : 5 + (spb source.val data).length ≤ 32768
    · rw [ite_pos' (by scalar_tac)]
      simp only [bind_ok, WP.spec_ok, IgnoreRead]
      exact ⟨h1l, hfit, hd⟩
    · rw [ite_neg' (by scalar_tac)]
      simp only [bind_ok, bind_tc_ok, WP.spec_ok, IgnoreRead]
      rintro ⟨x, rest, hx, hsum⟩
      rw [hd] at hx
      obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) hx
      exact hfit hsum
  · trysimp
    simp only [WP.spec_ok, IgnoreRead]
    rintro ⟨x, rest, hx, hsum⟩
    exact h ⟨x, rest, hx, by simp only [climit]; omega, rfl⟩

/-! ## SSH_MSG_DEBUG (RFC 4253 section 11.3) -/

def DebugRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.Debug × Usize) ssh.Error → Prop
  | .Ok (d, n) => n.val ≤ source.length ∧
      validUtf8 (spb source.val d.message) = true ∧ validLangTag (spb source.val d.language) = true ∧
      10 + (spb source.val d.message).length + (spb source.val d.language).length ≤ 32768 ∧
      (octs source.val).drop a.val = oct d.always_display.value ::
        (encStr (spb source.val d.message) ++ encStr (spb source.val d.language) ++
          (octs source.val).drop n.val)
  | .Err _ => ¬ ∃ (b : UInt8) (m l rest : Bytes),
      (octs source.val).drop a.val = b :: (encStr m ++ encStr l ++ rest) ∧
      validUtf8 m = true ∧ validLangTag l = true ∧ 10 + m.length + l.length ≤ 32768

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
    · obtain ⟨hs2, he2, h2l, hge2, hlen2, hc2, hd2⟩ := h2
      simp only [climit] at hlen2
      trysimp
      step*
      apply WP.spec_bind (field_spec source at2 .Language)
      intro r3 h3
      rcases r3 with ⟨lang, at3⟩ | e3 <;> simp only [FieldRead] at h3
      · obtain ⟨hs3, he3, h3l, hge3, hlen3, hc3, hd3⟩ := h3
        simp only [climit] at hlen3
        trysimp
        step*
        unfold ssh.Debug.fits
        obtain ⟨l1, hl1, hl1v⟩ := span_len_eq msg
        obtain ⟨l2, hl2, hl2v⟩ := span_len_eq lang
        have hdl := spb_length source.val msg (by scalar_tac) (by rw [he2]; exact h2l)
        have hll := spb_length source.val lang (by scalar_tac) (by rw [he3]; exact h3l)
        simp only [hl1, hl2, bind_ok, ssh.DEBUG_FIXED]
        step*
        rename_i x _ hx
        simp only [lift, bind_ok]
        have hs1 := sat_add_eq x l1 (by scalar_tac)
        have hs12 := sat_add_eq (core.num.Usize.saturating_add x l1) l2 (by scalar_tac)
        rw [fits_eq]
        have hchain : (octs source.val).drop a.val = oct ad.value ::
            (encStr (spb source.val msg) ++ encStr (spb source.val lang) ++
              (octs source.val).drop at3.val) := by
          rw [hd1, hd2, hd3]; simp only [List.append_assoc]
        by_cases hfit : 10 + (spb source.val msg).length + (spb source.val lang).length ≤ 32768
        · rw [ite_pos' (by scalar_tac)]
          simp only [bind_ok, WP.spec_ok, DebugRead]
          exact ⟨h3l, hc2, hc3, hfit, hchain⟩
        · rw [ite_neg' (by scalar_tac)]
          simp only [bind_ok, bind_tc_ok, WP.spec_ok, DebugRead]
          rintro ⟨b, m, l, rest, hx', hu, ht, hsum⟩
          rw [hchain] at hx'
          simp only [List.cons.injEq, List.append_assoc] at hx'
          obtain ⟨rfl, e2⟩ := peel_str (by omega) (by omega) hx'.2
          obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) e2
          exact hfit hsum
      · trysimp
        simp only [WP.spec_ok, DebugRead]
        rintro ⟨b, m, l, rest, hx', hu, ht, hsum⟩
        rw [hd1, hd2] at hx'
        simp only [List.cons.injEq, List.append_assoc] at hx'
        obtain ⟨rfl, e2⟩ := peel_str (by omega) (by omega) hx'.2
        exact h3 ⟨l, rest, e2, by simp only [climit]; omega, ht⟩
    · trysimp
      simp only [WP.spec_ok, DebugRead]
      rintro ⟨b, m, l, rest, hx', hu, ht, hsum⟩
      rw [hd1] at hx'
      simp only [List.cons.injEq, List.append_assoc] at hx'
      exact h2 ⟨m, encStr l ++ rest, hx'.2, by simp only [climit]; omega, hu⟩
  · obtain ⟨rfl, h4⟩ := h
    trysimp
    simp only [WP.spec_ok, DebugRead]
    rintro ⟨b, m, l, rest, hx', -, -, -⟩
    have := congrArg List.length hx'
    simp only [List.length_drop, octs_length, List.length_cons] at this
    omega

/-! ## SSH_MSG_SERVICE_REQUEST and SSH_MSG_SERVICE_ACCEPT (RFC 4253 section 10) -/

theorem validAlgName_length (x : Bytes) (h : validAlgName x = true) : x.length ≤ 64 := by
  unfold validAlgName at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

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
  · obtain ⟨hs, he, h1l, hge, hlen, hc, hd⟩ := h
    tryok
    simp only [WP.spec_ok, ServiceRead]
    exact ⟨h1l, hc, hd⟩
  · tryerr
    simp only [ServiceRead]
    rintro ⟨x, rest, hx, hv⟩
    exact h ⟨x, rest, hx, by simp only [climit]; exact validAlgName_length x hv, hv⟩

/-! ## SSH_MSG_KEXINIT (RFC 4253 section 7.1) -/

def AlgRead (source : Slice U8) (a : Usize) :
    core.result.Result (fictionet_codec.parse.Span × Usize) ssh.Error → Prop
  | .Ok (sp, n) => sp.start.val = a.val + 4 ∧ sp.end = n ∧ n.val ≤ source.length ∧
      a.val + 4 ≤ n.val ∧ (spb source.val sp).length ≤ 32768 ∧
      contentRule .Names (spb source.val sp) = true ∧ spb source.val sp ≠ [] ∧
      (octs source.val).drop a.val = encStr (spb source.val sp) ++ (octs source.val).drop n.val
  | .Err _ => ¬ ∃ x rest, (octs source.val).drop a.val = encStr x ++ rest ∧ x.length ≤ 32768 ∧
      x ≠ [] ∧ contentRule .Names x = true

theorem algorithms_spec (source : Slice U8) (a : Usize) :
    ssh.algorithms source a ⦃ r => AlgRead source a r ⦄ := by
  unfold ssh.algorithms
  apply WP.spec_bind (field_spec source a .Names)
  intro r h
  rcases r with ⟨sp, n⟩ | e <;> simp only [FieldRead] at h
  · obtain ⟨hs, he, hnl, hge, hlen, hc, hd⟩ := h
    simp only [climit] at hlen
    trysimp
    step*
    simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
    have hsl := spb_length source.val sp (by rw [hs, he]; exact hge) (by rw [he]; exact hnl)
    by_cases hz : sp.end ≤ sp.start
    · rw [ite_pos' (by simpa using hz)]
      simp only [WP.spec_ok, AlgRead]
      rintro ⟨x, rest, hx, hxl, hxne, hxc⟩
      rw [hd] at hx
      obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) hx
      apply hxne
      apply List.eq_nil_of_length_eq_zero
      scalar_tac
    · rw [ite_neg' (by simpa using hz)]
      simp only [WP.spec_ok, AlgRead]
      refine ⟨hs, he, hnl, hge, hlen, hc, ?_, hd⟩
      intro e0
      have := congrArg List.length e0
      simp only [List.length_nil] at this
      scalar_tac
  · trysimp
    simp only [WP.spec_ok, AlgRead]
    rintro ⟨x, rest, hx, hxl, hxne, hxc⟩
    exact h ⟨x, rest, hx, by simp only [climit]; omega, hxc⟩

def KexRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.KexInit × Usize) ssh.Error → Prop
  | .Ok (k, n) => n.val ≤ source.length ∧
      spb source.val k.kex_algorithms ≠ [] ∧ contentRule .Names (spb source.val k.kex_algorithms) = true ∧
      spb source.val k.server_host_key_algorithms ≠ [] ∧ contentRule .Names (spb source.val k.server_host_key_algorithms) = true ∧
      spb source.val k.encryption_client_to_server ≠ [] ∧ contentRule .Names (spb source.val k.encryption_client_to_server) = true ∧
      spb source.val k.encryption_server_to_client ≠ [] ∧ contentRule .Names (spb source.val k.encryption_server_to_client) = true ∧
      spb source.val k.mac_client_to_server ≠ [] ∧ contentRule .Names (spb source.val k.mac_client_to_server) = true ∧
      spb source.val k.mac_server_to_client ≠ [] ∧ contentRule .Names (spb source.val k.mac_server_to_client) = true ∧
      spb source.val k.compression_client_to_server ≠ [] ∧ contentRule .Names (spb source.val k.compression_client_to_server) = true ∧
      spb source.val k.compression_server_to_client ≠ [] ∧ contentRule .Names (spb source.val k.compression_server_to_client) = true ∧
      contentRule .Languages (spb source.val k.languages_client_to_server) = true ∧
      contentRule .Languages (spb source.val k.languages_server_to_client) = true ∧
      62 + (spb source.val k.kex_algorithms).length + (spb source.val k.server_host_key_algorithms).length + (spb source.val k.encryption_client_to_server).length + (spb source.val k.encryption_server_to_client).length + (spb source.val k.mac_client_to_server).length + (spb source.val k.mac_server_to_client).length + (spb source.val k.compression_client_to_server).length + (spb source.val k.compression_server_to_client).length + (spb source.val k.languages_client_to_server).length + (spb source.val k.languages_server_to_client).length ≤ 32768 ∧
      (octs source.val).drop a.val = octs k.cookie.val ++ (encStr (spb source.val k.kex_algorithms) ++ (encStr (spb source.val k.server_host_key_algorithms) ++ (encStr (spb source.val k.encryption_client_to_server) ++ (encStr (spb source.val k.encryption_server_to_client) ++ (encStr (spb source.val k.mac_client_to_server) ++ (encStr (spb source.val k.mac_server_to_client) ++ (encStr (spb source.val k.compression_client_to_server) ++ (encStr (spb source.val k.compression_server_to_client) ++ (encStr (spb source.val k.languages_client_to_server) ++ (encStr (spb source.val k.languages_server_to_client) ++ (oct k.first_kex_packet_follows.value :: (encU32 (UInt32.ofNat k.reserved.val) ++ (octs source.val).drop n.val))))))))))))
  | .Err _ => ¬ ∃ (C x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Bytes) (b : UInt8) (rv : UInt32) (rest : Bytes),
      C.length = 16 ∧ (octs source.val).drop a.val = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (b :: (encU32 rv ++ rest)))))))))))) ∧
      x1 ≠ [] ∧ contentRule .Names x1 = true ∧
      x2 ≠ [] ∧ contentRule .Names x2 = true ∧
      x3 ≠ [] ∧ contentRule .Names x3 = true ∧
      x4 ≠ [] ∧ contentRule .Names x4 = true ∧
      x5 ≠ [] ∧ contentRule .Names x5 = true ∧
      x6 ≠ [] ∧ contentRule .Names x6 = true ∧
      x7 ≠ [] ∧ contentRule .Names x7 = true ∧
      x8 ≠ [] ∧ contentRule .Names x8 = true ∧
      contentRule .Languages x9 = true ∧
      contentRule .Languages x10 = true ∧
      62 + x1.length + x2.length + x3.length + x4.length + x5.length + x6.length + x7.length + x8.length + x9.length + x10.length ≤ 32768

theorem kex_bounds (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Nat) (h : 62 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 ≤ 32768) :
    x1 ≤ 32768 ∧ x2 ≤ 32768 ∧ x3 ≤ 32768 ∧ x4 ≤ 32768 ∧ x5 ≤ 32768 ∧ x6 ≤ 32768 ∧ x7 ≤ 32768 ∧ x8 ≤ 32768 ∧ x9 ≤ 32768 ∧ x10 ≤ 32768 := by omega

theorem kex_peel0 (Q C D0 D1 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) :
    D1 = (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T))))))))))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  exact e0

theorem kex_peel1 (Q C D0 D1 D2 S1 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) :
    S1 = x1 ∧ D2 = (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  exact ⟨q1, e1⟩

theorem kex_peel2 (Q C D0 D1 D2 D3 S1 S2 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ D3 = (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T))))))))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  exact ⟨q1, q2, e2⟩

theorem kex_peel3 (Q C D0 D1 D2 D3 D4 S1 S2 S3 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ D4 = (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  exact ⟨q1, q2, q3, e3⟩

theorem kex_peel4 (Q C D0 D1 D2 D3 D4 D5 S1 S2 S3 S4 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (h4 : D4 = encStr S4 ++ D5) (b4 : S4.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) (c4 : x4.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ S4 = x4 ∧ D5 = (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T))))))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  rw [h4] at e3
  obtain ⟨q4, e4⟩ := peel_str (by omega) (by omega) e3
  exact ⟨q1, q2, q3, q4, e4⟩

theorem kex_peel5 (Q C D0 D1 D2 D3 D4 D5 D6 S1 S2 S3 S4 S5 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (h4 : D4 = encStr S4 ++ D5) (b4 : S4.length ≤ 32768) (h5 : D5 = encStr S5 ++ D6) (b5 : S5.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) (c4 : x4.length ≤ 32768) (c5 : x5.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ S4 = x4 ∧ S5 = x5 ∧ D6 = (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  rw [h4] at e3
  obtain ⟨q4, e4⟩ := peel_str (by omega) (by omega) e3
  rw [h5] at e4
  obtain ⟨q5, e5⟩ := peel_str (by omega) (by omega) e4
  exact ⟨q1, q2, q3, q4, q5, e5⟩

theorem kex_peel6 (Q C D0 D1 D2 D3 D4 D5 D6 D7 S1 S2 S3 S4 S5 S6 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (h4 : D4 = encStr S4 ++ D5) (b4 : S4.length ≤ 32768) (h5 : D5 = encStr S5 ++ D6) (b5 : S5.length ≤ 32768) (h6 : D6 = encStr S6 ++ D7) (b6 : S6.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) (c4 : x4.length ≤ 32768) (c5 : x5.length ≤ 32768) (c6 : x6.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ S4 = x4 ∧ S5 = x5 ∧ S6 = x6 ∧ D7 = (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T))))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  rw [h4] at e3
  obtain ⟨q4, e4⟩ := peel_str (by omega) (by omega) e3
  rw [h5] at e4
  obtain ⟨q5, e5⟩ := peel_str (by omega) (by omega) e4
  rw [h6] at e5
  obtain ⟨q6, e6⟩ := peel_str (by omega) (by omega) e5
  exact ⟨q1, q2, q3, q4, q5, q6, e6⟩

theorem kex_peel7 (Q C D0 D1 D2 D3 D4 D5 D6 D7 D8 S1 S2 S3 S4 S5 S6 S7 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (h4 : D4 = encStr S4 ++ D5) (b4 : S4.length ≤ 32768) (h5 : D5 = encStr S5 ++ D6) (b5 : S5.length ≤ 32768) (h6 : D6 = encStr S6 ++ D7) (b6 : S6.length ≤ 32768) (h7 : D7 = encStr S7 ++ D8) (b7 : S7.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) (c4 : x4.length ≤ 32768) (c5 : x5.length ≤ 32768) (c6 : x6.length ≤ 32768) (c7 : x7.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ S4 = x4 ∧ S5 = x5 ∧ S6 = x6 ∧ S7 = x7 ∧ D8 = (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  rw [h4] at e3
  obtain ⟨q4, e4⟩ := peel_str (by omega) (by omega) e3
  rw [h5] at e4
  obtain ⟨q5, e5⟩ := peel_str (by omega) (by omega) e4
  rw [h6] at e5
  obtain ⟨q6, e6⟩ := peel_str (by omega) (by omega) e5
  rw [h7] at e6
  obtain ⟨q7, e7⟩ := peel_str (by omega) (by omega) e6
  exact ⟨q1, q2, q3, q4, q5, q6, q7, e7⟩

theorem kex_peel8 (Q C D0 D1 D2 D3 D4 D5 D6 D7 D8 D9 S1 S2 S3 S4 S5 S6 S7 S8 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (h4 : D4 = encStr S4 ++ D5) (b4 : S4.length ≤ 32768) (h5 : D5 = encStr S5 ++ D6) (b5 : S5.length ≤ 32768) (h6 : D6 = encStr S6 ++ D7) (b6 : S6.length ≤ 32768) (h7 : D7 = encStr S7 ++ D8) (b7 : S7.length ≤ 32768) (h8 : D8 = encStr S8 ++ D9) (b8 : S8.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) (c4 : x4.length ≤ 32768) (c5 : x5.length ≤ 32768) (c6 : x6.length ≤ 32768) (c7 : x7.length ≤ 32768) (c8 : x8.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ S4 = x4 ∧ S5 = x5 ∧ S6 = x6 ∧ S7 = x7 ∧ S8 = x8 ∧ D9 = (encStr x9 ++ (encStr x10 ++ (T))) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  rw [h4] at e3
  obtain ⟨q4, e4⟩ := peel_str (by omega) (by omega) e3
  rw [h5] at e4
  obtain ⟨q5, e5⟩ := peel_str (by omega) (by omega) e4
  rw [h6] at e5
  obtain ⟨q6, e6⟩ := peel_str (by omega) (by omega) e5
  rw [h7] at e6
  obtain ⟨q7, e7⟩ := peel_str (by omega) (by omega) e6
  rw [h8] at e7
  obtain ⟨q8, e8⟩ := peel_str (by omega) (by omega) e7
  exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, e8⟩

theorem kex_peel9 (Q C D0 D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 S1 S2 S3 S4 S5 S6 S7 S8 S9 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (h4 : D4 = encStr S4 ++ D5) (b4 : S4.length ≤ 32768) (h5 : D5 = encStr S5 ++ D6) (b5 : S5.length ≤ 32768) (h6 : D6 = encStr S6 ++ D7) (b6 : S6.length ≤ 32768) (h7 : D7 = encStr S7 ++ D8) (b7 : S7.length ≤ 32768) (h8 : D8 = encStr S8 ++ D9) (b8 : S8.length ≤ 32768) (h9 : D9 = encStr S9 ++ D10) (b9 : S9.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) (c4 : x4.length ≤ 32768) (c5 : x5.length ≤ 32768) (c6 : x6.length ≤ 32768) (c7 : x7.length ≤ 32768) (c8 : x8.length ≤ 32768) (c9 : x9.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ S4 = x4 ∧ S5 = x5 ∧ S6 = x6 ∧ S7 = x7 ∧ S8 = x8 ∧ S9 = x9 ∧ D10 = (encStr x10 ++ (T)) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  rw [h4] at e3
  obtain ⟨q4, e4⟩ := peel_str (by omega) (by omega) e3
  rw [h5] at e4
  obtain ⟨q5, e5⟩ := peel_str (by omega) (by omega) e4
  rw [h6] at e5
  obtain ⟨q6, e6⟩ := peel_str (by omega) (by omega) e5
  rw [h7] at e6
  obtain ⟨q7, e7⟩ := peel_str (by omega) (by omega) e6
  rw [h8] at e7
  obtain ⟨q8, e8⟩ := peel_str (by omega) (by omega) e7
  rw [h9] at e8
  obtain ⟨q9, e9⟩ := peel_str (by omega) (by omega) e8
  exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, e9⟩

theorem kex_peel10 (Q C D0 D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 D11 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 T : Bytes)
    (hQ : Q.length = 16) (hC : C.length = 16) (h0 : D0 = Q ++ D1) (h1 : D1 = encStr S1 ++ D2) (b1 : S1.length ≤ 32768) (h2 : D2 = encStr S2 ++ D3) (b2 : S2.length ≤ 32768) (h3 : D3 = encStr S3 ++ D4) (b3 : S3.length ≤ 32768) (h4 : D4 = encStr S4 ++ D5) (b4 : S4.length ≤ 32768) (h5 : D5 = encStr S5 ++ D6) (b5 : S5.length ≤ 32768) (h6 : D6 = encStr S6 ++ D7) (b6 : S6.length ≤ 32768) (h7 : D7 = encStr S7 ++ D8) (b7 : S7.length ≤ 32768) (h8 : D8 = encStr S8 ++ D9) (b8 : S8.length ≤ 32768) (h9 : D9 = encStr S9 ++ D10) (b9 : S9.length ≤ 32768) (h10 : D10 = encStr S10 ++ D11) (b10 : S10.length ≤ 32768) (hx : D0 = C ++ (encStr x1 ++ (encStr x2 ++ (encStr x3 ++ (encStr x4 ++ (encStr x5 ++ (encStr x6 ++ (encStr x7 ++ (encStr x8 ++ (encStr x9 ++ (encStr x10 ++ (T)))))))))))) (c1 : x1.length ≤ 32768) (c2 : x2.length ≤ 32768) (c3 : x3.length ≤ 32768) (c4 : x4.length ≤ 32768) (c5 : x5.length ≤ 32768) (c6 : x6.length ≤ 32768) (c7 : x7.length ≤ 32768) (c8 : x8.length ≤ 32768) (c9 : x9.length ≤ 32768) (c10 : x10.length ≤ 32768) :
    S1 = x1 ∧ S2 = x2 ∧ S3 = x3 ∧ S4 = x4 ∧ S5 = x5 ∧ S6 = x6 ∧ S7 = x7 ∧ S8 = x8 ∧ S9 = x9 ∧ S10 = x10 ∧ D11 = (T) := by
  rw [h0] at hx
  have e0 := (append_split hx (by rw [hQ, hC])).2
  rw [h1] at e0
  obtain ⟨q1, e1⟩ := peel_str (by omega) (by omega) e0
  rw [h2] at e1
  obtain ⟨q2, e2⟩ := peel_str (by omega) (by omega) e1
  rw [h3] at e2
  obtain ⟨q3, e3⟩ := peel_str (by omega) (by omega) e2
  rw [h4] at e3
  obtain ⟨q4, e4⟩ := peel_str (by omega) (by omega) e3
  rw [h5] at e4
  obtain ⟨q5, e5⟩ := peel_str (by omega) (by omega) e4
  rw [h6] at e5
  obtain ⟨q6, e6⟩ := peel_str (by omega) (by omega) e5
  rw [h7] at e6
  obtain ⟨q7, e7⟩ := peel_str (by omega) (by omega) e6
  rw [h8] at e7
  obtain ⟨q8, e8⟩ := peel_str (by omega) (by omega) e7
  rw [h9] at e8
  obtain ⟨q9, e9⟩ := peel_str (by omega) (by omega) e8
  rw [h10] at e9
  obtain ⟨q10, e10⟩ := peel_str (by omega) (by omega) e9
  exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, e10⟩

theorem kexinit_fits_spec (k : ssh.KexInit) (L : List U8)
    (f1 : k.kex_algorithms.start.val ≤ k.kex_algorithms.end.val) (g1 : (spb L k.kex_algorithms).length = k.kex_algorithms.end.val - k.kex_algorithms.start.val) (m1 : (spb L k.kex_algorithms).length ≤ 32768)
    (f2 : k.server_host_key_algorithms.start.val ≤ k.server_host_key_algorithms.end.val) (g2 : (spb L k.server_host_key_algorithms).length = k.server_host_key_algorithms.end.val - k.server_host_key_algorithms.start.val) (m2 : (spb L k.server_host_key_algorithms).length ≤ 32768)
    (f3 : k.encryption_client_to_server.start.val ≤ k.encryption_client_to_server.end.val) (g3 : (spb L k.encryption_client_to_server).length = k.encryption_client_to_server.end.val - k.encryption_client_to_server.start.val) (m3 : (spb L k.encryption_client_to_server).length ≤ 32768)
    (f4 : k.encryption_server_to_client.start.val ≤ k.encryption_server_to_client.end.val) (g4 : (spb L k.encryption_server_to_client).length = k.encryption_server_to_client.end.val - k.encryption_server_to_client.start.val) (m4 : (spb L k.encryption_server_to_client).length ≤ 32768)
    (f5 : k.mac_client_to_server.start.val ≤ k.mac_client_to_server.end.val) (g5 : (spb L k.mac_client_to_server).length = k.mac_client_to_server.end.val - k.mac_client_to_server.start.val) (m5 : (spb L k.mac_client_to_server).length ≤ 32768)
    (f6 : k.mac_server_to_client.start.val ≤ k.mac_server_to_client.end.val) (g6 : (spb L k.mac_server_to_client).length = k.mac_server_to_client.end.val - k.mac_server_to_client.start.val) (m6 : (spb L k.mac_server_to_client).length ≤ 32768)
    (f7 : k.compression_client_to_server.start.val ≤ k.compression_client_to_server.end.val) (g7 : (spb L k.compression_client_to_server).length = k.compression_client_to_server.end.val - k.compression_client_to_server.start.val) (m7 : (spb L k.compression_client_to_server).length ≤ 32768)
    (f8 : k.compression_server_to_client.start.val ≤ k.compression_server_to_client.end.val) (g8 : (spb L k.compression_server_to_client).length = k.compression_server_to_client.end.val - k.compression_server_to_client.start.val) (m8 : (spb L k.compression_server_to_client).length ≤ 32768)
    (f9 : k.languages_client_to_server.start.val ≤ k.languages_client_to_server.end.val) (g9 : (spb L k.languages_client_to_server).length = k.languages_client_to_server.end.val - k.languages_client_to_server.start.val) (m9 : (spb L k.languages_client_to_server).length ≤ 32768)
    (f10 : k.languages_server_to_client.start.val ≤ k.languages_server_to_client.end.val) (g10 : (spb L k.languages_server_to_client).length = k.languages_server_to_client.end.val - k.languages_server_to_client.start.val) (m10 : (spb L k.languages_server_to_client).length ≤ 32768)
    : ssh.KexInit.fits k ⦃ r => r = if 62 + (spb L k.kex_algorithms).length + (spb L k.server_host_key_algorithms).length + (spb L k.encryption_client_to_server).length + (spb L k.encryption_server_to_client).length + (spb L k.mac_client_to_server).length + (spb L k.mac_server_to_client).length + (spb L k.compression_client_to_server).length + (spb L k.compression_server_to_client).length + (spb L k.languages_client_to_server).length + (spb L k.languages_server_to_client).length ≤ 32768 then .Ok () else .Err .Length ⦄ := by
  unfold ssh.KexInit.fits
  obtain ⟨q1, hq1, hq1v⟩ := span_len_eq k.kex_algorithms
  obtain ⟨q2, hq2, hq2v⟩ := span_len_eq k.server_host_key_algorithms
  obtain ⟨q3, hq3, hq3v⟩ := span_len_eq k.encryption_client_to_server
  obtain ⟨q4, hq4, hq4v⟩ := span_len_eq k.encryption_server_to_client
  obtain ⟨q5, hq5, hq5v⟩ := span_len_eq k.mac_client_to_server
  obtain ⟨q6, hq6, hq6v⟩ := span_len_eq k.mac_server_to_client
  obtain ⟨q7, hq7, hq7v⟩ := span_len_eq k.compression_client_to_server
  obtain ⟨q8, hq8, hq8v⟩ := span_len_eq k.compression_server_to_client
  obtain ⟨q9, hq9, hq9v⟩ := span_len_eq k.languages_client_to_server
  obtain ⟨q10, hq10, hq10v⟩ := span_len_eq k.languages_server_to_client
  simp only [hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, bind_ok, ssh.KEXINIT_FIXED]
  have hmax := usize_max_ge
  step*
  simp only [lift, bind_ok]
  rw [fits_eq, WP.spec_ok]
  simp only [core.num.Usize.saturating_add_val_eq]
  split_ifs <;> first | rfl | (exfalso; scalar_tac)

theorem kex_errL1 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1  : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (h : ¬ ∃ x rest, D1 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  have e := kex_peel0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hx
  exact h ⟨x1, _, e, c1, hn1, hk1⟩

theorem kex_errL2 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 S1 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (h : ¬ ∃ x rest, D2 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, e⟩ := kex_peel1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hx c1
  exact h ⟨x2, _, e, c2, hn2, hk2⟩

theorem kex_errL3 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 S1 S2 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (h : ¬ ∃ x rest, D3 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, e⟩ := kex_peel2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hx c1 c2
  exact h ⟨x3, _, e, c3, hn3, hk3⟩

theorem kex_errL4 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 S1 S2 S3 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (h : ¬ ∃ x rest, D4 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, e⟩ := kex_peel3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hx c1 c2 c3
  exact h ⟨x4, _, e, c4, hn4, hk4⟩

theorem kex_errL5 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 S1 S2 S3 S4 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (h : ¬ ∃ x rest, D5 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, e⟩ := kex_peel4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hx c1 c2 c3 c4
  exact h ⟨x5, _, e, c5, hn5, hk5⟩

theorem kex_errL6 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 S1 S2 S3 S4 S5 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (h : ¬ ∃ x rest, D6 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hx c1 c2 c3 c4 c5
  exact h ⟨x6, _, e, c6, hn6, hk6⟩

theorem kex_errL7 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 D7 S1 S2 S3 S4 S5 S6 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (hd6 : D6 = encStr S6 ++ D7) (hlen6 : S6.length ≤ 32768)
    (h : ¬ ∃ x rest, D7 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hx c1 c2 c3 c4 c5 c6
  exact h ⟨x7, _, e, c7, hn7, hk7⟩

theorem kex_errL8 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 D7 D8 S1 S2 S3 S4 S5 S6 S7 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (hd6 : D6 = encStr S6 ++ D7) (hlen6 : S6.length ≤ 32768)
    (hd7 : D7 = encStr S7 ++ D8) (hlen7 : S7.length ≤ 32768)
    (h : ¬ ∃ x rest, D8 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ x ≠ [] ∧ contentRule .Names x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hx c1 c2 c3 c4 c5 c6 c7
  exact h ⟨x8, _, e, c8, hn8, hk8⟩

theorem kex_errL9 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 D7 D8 D9 S1 S2 S3 S4 S5 S6 S7 S8 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (hd6 : D6 = encStr S6 ++ D7) (hlen6 : S6.length ≤ 32768)
    (hd7 : D7 = encStr S7 ++ D8) (hlen7 : S7.length ≤ 32768)
    (hd8 : D8 = encStr S8 ++ D9) (hlen8 : S8.length ≤ 32768)
    (h : ¬ ∃ x rest, D9 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ contentRule .Languages x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hx c1 c2 c3 c4 c5 c6 c7 c8
  exact h ⟨x9, _, e, c9, hk9⟩

theorem kex_errL10 (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 S1 S2 S3 S4 S5 S6 S7 S8 S9 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (hd6 : D6 = encStr S6 ++ D7) (hlen6 : S6.length ≤ 32768)
    (hd7 : D7 = encStr S7 ++ D8) (hlen7 : S7.length ≤ 32768)
    (hd8 : D8 = encStr S8 ++ D9) (hlen8 : S8.length ≤ 32768)
    (hd9 : D9 = encStr S9 ++ D10) (hlen9 : S9.length ≤ 32768)
    (h : ¬ ∃ x rest, D10 = encStr x ++ rest ∧ x.length ≤ 32768 ∧ contentRule .Languages x = true)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 hx c1 c2 c3 c4 c5 c6 c7 c8 c9
  exact h ⟨x10, _, e, c10, hk10⟩

theorem kex_errB (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 D11 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (hd6 : D6 = encStr S6 ++ D7) (hlen6 : S6.length ≤ 32768)
    (hd7 : D7 = encStr S7 ++ D8) (hlen7 : S7.length ≤ 32768)
    (hd8 : D8 = encStr S8 ++ D9) (hlen8 : S8.length ≤ 32768)
    (hd9 : D9 = encStr S9 ++ D10) (hlen9 : S9.length ≤ 32768)
    (hd10 : D10 = encStr S10 ++ D11) (hlen10 : S10.length ≤ 32768)
    (h : D11 = [])
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 hd10 hlen10 hx c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rw [h] at e
  cases e

theorem kex_errU (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 D11 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (hd6 : D6 = encStr S6 ++ D7) (hlen6 : S6.length ≤ 32768)
    (hd7 : D7 = encStr S7 ++ D8) (hlen7 : S7.length ≤ 32768)
    (hd8 : D8 = encStr S8 ++ D9) (hlen8 : S8.length ≤ 32768)
    (hd9 : D9 = encStr S9 ++ D10) (hlen9 : S9.length ≤ 32768)
    (hd10 : D10 = encStr S10 ++ D11) (hlen10 : S10.length ≤ 32768)
    (D12 : Bytes) (bv : UInt8) (hdb : D11 = bv :: D12) (h : D12.length < 4)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 hd10 hlen10 hx c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  rw [hdb] at e
  simp only [List.cons.injEq] at e
  have := congrArg List.length e.2
  simp only [List.length_append, encU32_length] at this
  omega

theorem kex_errF (source : Slice U8) (a : Usize) (e : ssh.Error) (Q D1 D2 D3 D4 D5 D6 D7 D8 D9 D10 D11 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 : Bytes)
    (hQ : Q.length = 16) (hd0 : (octs source.val).drop a.val = Q ++ D1)
    (hd1 : D1 = encStr S1 ++ D2) (hlen1 : S1.length ≤ 32768)
    (hd2 : D2 = encStr S2 ++ D3) (hlen2 : S2.length ≤ 32768)
    (hd3 : D3 = encStr S3 ++ D4) (hlen3 : S3.length ≤ 32768)
    (hd4 : D4 = encStr S4 ++ D5) (hlen4 : S4.length ≤ 32768)
    (hd5 : D5 = encStr S5 ++ D6) (hlen5 : S5.length ≤ 32768)
    (hd6 : D6 = encStr S6 ++ D7) (hlen6 : S6.length ≤ 32768)
    (hd7 : D7 = encStr S7 ++ D8) (hlen7 : S7.length ≤ 32768)
    (hd8 : D8 = encStr S8 ++ D9) (hlen8 : S8.length ≤ 32768)
    (hd9 : D9 = encStr S9 ++ D10) (hlen9 : S9.length ≤ 32768)
    (hd10 : D10 = encStr S10 ++ D11) (hlen10 : S10.length ≤ 32768)
    (hfit : ¬ 62 + S1.length + S2.length + S3.length + S4.length + S5.length + S6.length + S7.length + S8.length + S9.length + S10.length ≤ 32768)
    : KexRead source a (.Err e) := by
  simp only [KexRead]
  rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := kex_bounds _ _ _ _ _ _ _ _ _ _ hsum
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := kex_peel10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hC hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 hd10 hlen10 hx c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  exact hfit hsum

theorem kexinit_parse_spec (source : Slice U8) (a : Usize) :
    ssh.KexInit.parse source a ⦃ r => KexRead source a r ⦄ := by
  unfold ssh.KexInit.parse
  have hl : source.val.length = source.length := rfl
  apply WP.spec_bind (fixed_cookie_spec source a)
  intro r h
  rcases r with ⟨ck, at1⟩ | e <;> simp only [FixedRead] at h
  · obtain ⟨h0, h0l, hb0⟩ := h
    have hd0 : (octs source.val).drop a.val = octs ck.octets.val ++ (octs source.val).drop at1.val := by
      have : ck.octets.val = ssh.Cookie.bytes ck := rfl
      rw [this, hb0, h0, ← octs_drop source.val a.val, split_at_len source.val a.val 16]
    have hQ : (octs ck.octets.val).length = 16 := by simp [octs_length]
    tryok
    apply WP.spec_bind (algorithms_spec source at1)
    intro r h
    rcases r with ⟨s1, at2⟩ | e <;> simp only [AlgRead] at h
    · obtain ⟨hs1, he1, hl1, hg1, hlen1, hc1, hne1, hd1⟩ := h
      tryok
      apply WP.spec_bind (algorithms_spec source at2)
      intro r h
      rcases r with ⟨s2, at3⟩ | e <;> simp only [AlgRead] at h
      · obtain ⟨hs2, he2, hl2, hg2, hlen2, hc2, hne2, hd2⟩ := h
        tryok
        apply WP.spec_bind (algorithms_spec source at3)
        intro r h
        rcases r with ⟨s3, at4⟩ | e <;> simp only [AlgRead] at h
        · obtain ⟨hs3, he3, hl3, hg3, hlen3, hc3, hne3, hd3⟩ := h
          tryok
          apply WP.spec_bind (algorithms_spec source at4)
          intro r h
          rcases r with ⟨s4, at5⟩ | e <;> simp only [AlgRead] at h
          · obtain ⟨hs4, he4, hl4, hg4, hlen4, hc4, hne4, hd4⟩ := h
            tryok
            apply WP.spec_bind (algorithms_spec source at5)
            intro r h
            rcases r with ⟨s5, at6⟩ | e <;> simp only [AlgRead] at h
            · obtain ⟨hs5, he5, hl5, hg5, hlen5, hc5, hne5, hd5⟩ := h
              tryok
              apply WP.spec_bind (algorithms_spec source at6)
              intro r h
              rcases r with ⟨s6, at7⟩ | e <;> simp only [AlgRead] at h
              · obtain ⟨hs6, he6, hl6, hg6, hlen6, hc6, hne6, hd6⟩ := h
                tryok
                apply WP.spec_bind (algorithms_spec source at7)
                intro r h
                rcases r with ⟨s7, at8⟩ | e <;> simp only [AlgRead] at h
                · obtain ⟨hs7, he7, hl7, hg7, hlen7, hc7, hne7, hd7⟩ := h
                  tryok
                  apply WP.spec_bind (algorithms_spec source at8)
                  intro r h
                  rcases r with ⟨s8, at9⟩ | e <;> simp only [AlgRead] at h
                  · obtain ⟨hs8, he8, hl8, hg8, hlen8, hc8, hne8, hd8⟩ := h
                    tryok
                    apply WP.spec_bind (field_spec source at9 .Languages)
                    intro r h
                    rcases r with ⟨s9, at10⟩ | e <;> simp only [FieldRead] at h
                    · obtain ⟨hs9, he9, hl9, hg9, hlen9, hc9, hd9⟩ := h
                      simp only [climit] at hlen9
                      tryok
                      apply WP.spec_bind (field_spec source at10 .Languages)
                      intro r h
                      rcases r with ⟨s10, at11⟩ | e <;> simp only [FieldRead] at h
                      · obtain ⟨hs10, he10, hl10, hg10, hlen10, hc10, hd10⟩ := h
                        simp only [climit] at hlen10
                        tryok
                        apply WP.spec_bind (boolean_parse_spec source at11)
                        intro r h
                        rcases r with ⟨bf, at12⟩ | e <;> simp only [BoolRead] at h
                        · obtain ⟨hb12, hbl, hdb⟩ := h
                          tryok
                          apply WP.spec_bind (uint32_spec source at12)
                          intro r h
                          rcases r with ⟨rsv, at13⟩ | e <;> simp only [U32Read] at h
                          · obtain ⟨hr13, hrl, hdr⟩ := h
                            tryok
                            apply WP.spec_bind (kexinit_fits_spec _ source.val (by rw [hs1, he1]; exact hg1) (spb_length source.val s1 (by rw [hs1, he1]; exact hg1) (by rw [he1]; exact hl1)) hlen1 (by rw [hs2, he2]; exact hg2) (spb_length source.val s2 (by rw [hs2, he2]; exact hg2) (by rw [he2]; exact hl2)) hlen2 (by rw [hs3, he3]; exact hg3) (spb_length source.val s3 (by rw [hs3, he3]; exact hg3) (by rw [he3]; exact hl3)) hlen3 (by rw [hs4, he4]; exact hg4) (spb_length source.val s4 (by rw [hs4, he4]; exact hg4) (by rw [he4]; exact hl4)) hlen4 (by rw [hs5, he5]; exact hg5) (spb_length source.val s5 (by rw [hs5, he5]; exact hg5) (by rw [he5]; exact hl5)) hlen5 (by rw [hs6, he6]; exact hg6) (spb_length source.val s6 (by rw [hs6, he6]; exact hg6) (by rw [he6]; exact hl6)) hlen6 (by rw [hs7, he7]; exact hg7) (spb_length source.val s7 (by rw [hs7, he7]; exact hg7) (by rw [he7]; exact hl7)) hlen7 (by rw [hs8, he8]; exact hg8) (spb_length source.val s8 (by rw [hs8, he8]; exact hg8) (by rw [he8]; exact hl8)) hlen8 (by rw [hs9, he9]; exact hg9) (spb_length source.val s9 (by rw [hs9, he9]; exact hg9) (by rw [he9]; exact hl9)) hlen9 (by rw [hs10, he10]; exact hg10) (spb_length source.val s10 (by rw [hs10, he10]; exact hg10) (by rw [he10]; exact hl10)) hlen10)
                            intro rf hrf
                            rw [hrf]
                            have hchain : (octs source.val).drop a.val = octs ck.octets.val ++ (encStr (spb source.val s1) ++ (encStr (spb source.val s2) ++ (encStr (spb source.val s3) ++ (encStr (spb source.val s4) ++ (encStr (spb source.val s5) ++ (encStr (spb source.val s6) ++ (encStr (spb source.val s7) ++ (encStr (spb source.val s8) ++ (encStr (spb source.val s9) ++ (encStr (spb source.val s10) ++ (oct bf.value :: (encU32 (UInt32.ofNat rsv.val) ++ (octs source.val).drop at13.val)))))))))))) := by
                              rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hdb, hdr]
                            by_cases hfit : 62 + (spb source.val s1).length + (spb source.val s2).length + (spb source.val s3).length + (spb source.val s4).length + (spb source.val s5).length + (spb source.val s6).length + (spb source.val s7).length + (spb source.val s8).length + (spb source.val s9).length + (spb source.val s10).length ≤ 32768
                            · rw [ite_pos' hfit]
                              tryok
                              simp only [WP.spec_ok, KexRead]
                              exact ⟨hrl, hne1, hc1, hne2, hc2, hne3, hc3, hne4, hc4, hne5, hc5, hne6, hc6, hne7, hc7, hne8, hc8, hc9, hc10, hfit, hchain⟩
                            · rw [ite_neg' hfit]
                              tryerr
                              exact kex_errF source a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 hd10 hlen10 hfit
                          · obtain ⟨-, hue⟩ := h
                            tryerr
                            exact kex_errU source a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 hd10 hlen10 _ _ hdb (by simp only [List.length_drop, octs_length]; omega)
                        · obtain ⟨-, hbe⟩ := h
                          tryerr
                          exact kex_errB source a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 hd10 hlen10 (List.drop_eq_nil_of_le (by simp only [octs_length]; omega))
                      · tryerr
                        simp only [climit] at h
                        exact kex_errL10 source a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 hd9 hlen9 h
                    · tryerr
                      simp only [climit] at h
                      exact kex_errL9 source a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 hd8 hlen8 h
                  · tryerr
                    exact kex_errL8 source a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 hd7 hlen7 h
                · tryerr
                  exact kex_errL7 source a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 hd6 hlen6 h
              · tryerr
                exact kex_errL6 source a _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 hd5 hlen5 h
            · tryerr
              exact kex_errL5 source a _ _ _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 hd4 hlen4 h
          · tryerr
            exact kex_errL4 source a _ _ _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 hd3 hlen3 h
        · tryerr
          exact kex_errL3 source a _ _ _ _ _ _ _ hQ hd0 hd1 hlen1 hd2 hlen2 h
      · tryerr
        exact kex_errL2 source a _ _ _ _ _ hQ hd0 hd1 hlen1 h
    · tryerr
      exact kex_errL1 source a _ _ _ hQ hd0  h
  · obtain ⟨rfl, h16⟩ := h
    tryerr
    simp only [KexRead]
    rintro ⟨C, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, b, rv, rest, hC, hx, hn1, hk1, hn2, hk2, hn3, hk3, hn4, hk4, hn5, hk5, hn6, hk6, hn7, hk7, hn8, hk8, hk9, hk10, hsum⟩
    have := congrArg List.length hx
    simp only [List.length_drop, octs_length, List.length_append, hC] at this
    omega


end SshMessages
