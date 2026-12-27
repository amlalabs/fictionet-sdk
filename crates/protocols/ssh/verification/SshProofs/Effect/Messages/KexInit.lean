import SshProofs.Effect.Messages.Transport

/-! # Effect lemmas for `KexInit.fits` and `KexInit.parse` (RFC 4253 section 7.1) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshMessages

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders

/-- Named postcondition of a successful `ssh.KexInit.parse`. -/
structure KexReadOk (source : Slice U8) (a : Usize) (k : ssh.KexInit) (n : Usize) : Prop where
  in_bounds : n.val ≤ source.length
  ne1 : spb source.val k.kex_algorithms ≠ []
  ok1 : contentRule .Names (spb source.val k.kex_algorithms) = true
  ne2 : spb source.val k.server_host_key_algorithms ≠ []
  ok2 : contentRule .Names (spb source.val k.server_host_key_algorithms) = true
  ne3 : spb source.val k.encryption_client_to_server ≠ []
  ok3 : contentRule .Names (spb source.val k.encryption_client_to_server) = true
  ne4 : spb source.val k.encryption_server_to_client ≠ []
  ok4 : contentRule .Names (spb source.val k.encryption_server_to_client) = true
  ne5 : spb source.val k.mac_client_to_server ≠ []
  ok5 : contentRule .Names (spb source.val k.mac_client_to_server) = true
  ne6 : spb source.val k.mac_server_to_client ≠ []
  ok6 : contentRule .Names (spb source.val k.mac_server_to_client) = true
  ne7 : spb source.val k.compression_client_to_server ≠ []
  ok7 : contentRule .Names (spb source.val k.compression_client_to_server) = true
  ne8 : spb source.val k.compression_server_to_client ≠ []
  ok8 : contentRule .Names (spb source.val k.compression_server_to_client) = true
  ok9 : contentRule .Languages (spb source.val k.languages_client_to_server) = true
  ok10 : contentRule .Languages (spb source.val k.languages_server_to_client) = true
  total_le : 62 + (spb source.val k.kex_algorithms).length +
    (spb source.val k.server_host_key_algorithms).length +
    (spb source.val k.encryption_client_to_server).length +
    (spb source.val k.encryption_server_to_client).length +
    (spb source.val k.mac_client_to_server).length +
    (spb source.val k.mac_server_to_client).length +
    (spb source.val k.compression_client_to_server).length +
    (spb source.val k.compression_server_to_client).length +
    (spb source.val k.languages_client_to_server).length +
    (spb source.val k.languages_server_to_client).length ≤ 32768
  drop_eq : (octs source.val).drop a.val = octs k.cookie.val ++
    (encStr (spb source.val k.kex_algorithms) ++
    (encStr (spb source.val k.server_host_key_algorithms) ++
    (encStr (spb source.val k.encryption_client_to_server) ++
    (encStr (spb source.val k.encryption_server_to_client) ++
    (encStr (spb source.val k.mac_client_to_server) ++
    (encStr (spb source.val k.mac_server_to_client) ++
    (encStr (spb source.val k.compression_client_to_server) ++
    (encStr (spb source.val k.compression_server_to_client) ++
    (encStr (spb source.val k.languages_client_to_server) ++
    (encStr (spb source.val k.languages_server_to_client) ++
    (oct k.first_kex_packet_follows.value ::
      (encU32 (UInt32.ofNat k.reserved.val) ++ (octs source.val).drop n.val))))))))))))

/-- Wire fields of a candidate `SSH_MSG_KEXINIT` payload. -/
structure KexWireData where
  cookie : Bytes
  x1 : Bytes
  x2 : Bytes
  x3 : Bytes
  x4 : Bytes
  x5 : Bytes
  x6 : Bytes
  x7 : Bytes
  x8 : Bytes
  x9 : Bytes
  x10 : Bytes
  follows : UInt8
  reserved : UInt32
  rest : Bytes

/-- Validity of a candidate `SSH_MSG_KEXINIT` payload at offset `a` in `source`. -/
structure KexWire (source : Slice U8) (a : Usize) (w : KexWireData) : Prop where
  cookie_len : w.cookie.length = 16
  drop_eq : (octs source.val).drop a.val = w.cookie ++
    (encStr w.x1 ++ (encStr w.x2 ++ (encStr w.x3 ++ (encStr w.x4 ++
    (encStr w.x5 ++ (encStr w.x6 ++ (encStr w.x7 ++ (encStr w.x8 ++
    (encStr w.x9 ++ (encStr w.x10 ++ (w.follows :: (encU32 w.reserved ++ w.rest))))))))))))
  ne1 : w.x1 ≠ []
  ok1 : contentRule .Names w.x1 = true
  ne2 : w.x2 ≠ []
  ok2 : contentRule .Names w.x2 = true
  ne3 : w.x3 ≠ []
  ok3 : contentRule .Names w.x3 = true
  ne4 : w.x4 ≠ []
  ok4 : contentRule .Names w.x4 = true
  ne5 : w.x5 ≠ []
  ok5 : contentRule .Names w.x5 = true
  ne6 : w.x6 ≠ []
  ok6 : contentRule .Names w.x6 = true
  ne7 : w.x7 ≠ []
  ok7 : contentRule .Names w.x7 = true
  ne8 : w.x8 ≠ []
  ok8 : contentRule .Names w.x8 = true
  ok9 : contentRule .Languages w.x9 = true
  ok10 : contentRule .Languages w.x10 = true
  total_le : 62 + w.x1.length + w.x2.length + w.x3.length + w.x4.length +
    w.x5.length + w.x6.length + w.x7.length + w.x8.length + w.x9.length + w.x10.length ≤ 32768

def KexRead (source : Slice U8) (a : Usize) :
    core.result.Result (ssh.KexInit × Usize) ssh.Error → Prop
  | .Ok (k, n) => KexReadOk source a k n
  | .Err _ => ¬ ∃ w : KexWireData, KexWire source a w

theorem kex_fits_raw (k : ssh.KexInit) :
    ssh.KexInit.fits k ⦃ r =>
      r = if 62 + (k.kex_algorithms.end.val - k.kex_algorithms.start.val) +
        (k.server_host_key_algorithms.end.val - k.server_host_key_algorithms.start.val) +
        (k.encryption_client_to_server.end.val - k.encryption_client_to_server.start.val) +
        (k.encryption_server_to_client.end.val - k.encryption_server_to_client.start.val) +
        (k.mac_client_to_server.end.val - k.mac_client_to_server.start.val) +
        (k.mac_server_to_client.end.val - k.mac_server_to_client.start.val) +
        (k.compression_client_to_server.end.val - k.compression_client_to_server.start.val) +
        (k.compression_server_to_client.end.val - k.compression_server_to_client.start.val) +
        (k.languages_client_to_server.end.val - k.languages_client_to_server.start.val) +
        (k.languages_server_to_client.end.val - k.languages_server_to_client.start.val) ≤ 32768
      then .Ok () else .Err .Length ⦄ := by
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
  rw [g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]
  exact kex_fits_raw k

private theorem peel_kex_field {D D' S x R : Bytes}
    (hS : D = encStr S ++ D') (hR : D = encStr x ++ R)
    (hSl : S.length ≤ 32768) (hxl : x.length ≤ 32768) : S = x ∧ D' = R :=
  peel_str (by omega) (by omega) (hS.symm.trans hR)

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
    intro r h1
    rcases r with ⟨s1, at2⟩ | e <;> simp only [AlgRead] at h1
    · tryok
      apply WP.spec_bind (algorithms_spec source at2)
      intro r h2
      rcases r with ⟨s2, at3⟩ | e <;> simp only [AlgRead] at h2
      · tryok
        apply WP.spec_bind (algorithms_spec source at3)
        intro r h3
        rcases r with ⟨s3, at4⟩ | e <;> simp only [AlgRead] at h3
        · tryok
          apply WP.spec_bind (algorithms_spec source at4)
          intro r h4
          rcases r with ⟨s4, at5⟩ | e <;> simp only [AlgRead] at h4
          · tryok
            apply WP.spec_bind (algorithms_spec source at5)
            intro r h5
            rcases r with ⟨s5, at6⟩ | e <;> simp only [AlgRead] at h5
            · tryok
              apply WP.spec_bind (algorithms_spec source at6)
              intro r h6
              rcases r with ⟨s6, at7⟩ | e <;> simp only [AlgRead] at h6
              · tryok
                apply WP.spec_bind (algorithms_spec source at7)
                intro r h7
                rcases r with ⟨s7, at8⟩ | e <;> simp only [AlgRead] at h7
                · tryok
                  apply WP.spec_bind (algorithms_spec source at8)
                  intro r h8
                  rcases r with ⟨s8, at9⟩ | e <;> simp only [AlgRead] at h8
                  · tryok
                    apply WP.spec_bind (field_spec source at9 .Languages)
                    intro r h9
                    rcases r with ⟨s9, at10⟩ | e <;> simp only [FieldRead] at h9
                    · have hlen9 : (spb source.val s9).length ≤ 32768 := h9.len_le
                      tryok
                      apply WP.spec_bind (field_spec source at10 .Languages)
                      intro r h10
                      rcases r with ⟨s10, at11⟩ | e <;> simp only [FieldRead] at h10
                      · have hlen10 : (spb source.val s10).length ≤ 32768 := h10.len_le
                        tryok
                        apply WP.spec_bind (boolean_parse_spec source at11)
                        intro r hb
                        rcases r with ⟨bf, at12⟩ | e <;> simp only [BoolRead] at hb
                        · obtain ⟨hb12, hbl, hdb⟩ := hb
                          tryok
                          apply WP.spec_bind (uint32_spec source at12)
                          intro r hr
                          rcases r with ⟨rsv, at13⟩ | e <;> simp only [U32Read] at hr
                          · obtain ⟨hr13, hrl, hdr⟩ := hr
                            tryok
                            apply WP.spec_bind (kexinit_fits_spec _ source.val
                              (by rw [h1.start_eq, h1.end_eq]; exact h1.ge_start)
                              (spb_length source.val s1 (by rw [h1.start_eq, h1.end_eq]; exact h1.ge_start) (by rw [h1.end_eq]; exact h1.in_bounds)) h1.len_le
                              (by rw [h2.start_eq, h2.end_eq]; exact h2.ge_start)
                              (spb_length source.val s2 (by rw [h2.start_eq, h2.end_eq]; exact h2.ge_start) (by rw [h2.end_eq]; exact h2.in_bounds)) h2.len_le
                              (by rw [h3.start_eq, h3.end_eq]; exact h3.ge_start)
                              (spb_length source.val s3 (by rw [h3.start_eq, h3.end_eq]; exact h3.ge_start) (by rw [h3.end_eq]; exact h3.in_bounds)) h3.len_le
                              (by rw [h4.start_eq, h4.end_eq]; exact h4.ge_start)
                              (spb_length source.val s4 (by rw [h4.start_eq, h4.end_eq]; exact h4.ge_start) (by rw [h4.end_eq]; exact h4.in_bounds)) h4.len_le
                              (by rw [h5.start_eq, h5.end_eq]; exact h5.ge_start)
                              (spb_length source.val s5 (by rw [h5.start_eq, h5.end_eq]; exact h5.ge_start) (by rw [h5.end_eq]; exact h5.in_bounds)) h5.len_le
                              (by rw [h6.start_eq, h6.end_eq]; exact h6.ge_start)
                              (spb_length source.val s6 (by rw [h6.start_eq, h6.end_eq]; exact h6.ge_start) (by rw [h6.end_eq]; exact h6.in_bounds)) h6.len_le
                              (by rw [h7.start_eq, h7.end_eq]; exact h7.ge_start)
                              (spb_length source.val s7 (by rw [h7.start_eq, h7.end_eq]; exact h7.ge_start) (by rw [h7.end_eq]; exact h7.in_bounds)) h7.len_le
                              (by rw [h8.start_eq, h8.end_eq]; exact h8.ge_start)
                              (spb_length source.val s8 (by rw [h8.start_eq, h8.end_eq]; exact h8.ge_start) (by rw [h8.end_eq]; exact h8.in_bounds)) h8.len_le
                              (by rw [h9.start_eq, h9.end_eq]; exact h9.ge_start)
                              (spb_length source.val s9 (by rw [h9.start_eq, h9.end_eq]; exact h9.ge_start) (by rw [h9.end_eq]; exact h9.in_bounds)) hlen9
                              (by rw [h10.start_eq, h10.end_eq]; exact h10.ge_start)
                              (spb_length source.val s10 (by rw [h10.start_eq, h10.end_eq]; exact h10.ge_start) (by rw [h10.end_eq]; exact h10.in_bounds)) hlen10)
                            intro rf hrf
                            rw [hrf]
                            have hchain : (octs source.val).drop a.val = octs ck.octets.val ++
                                (encStr (spb source.val s1) ++ (encStr (spb source.val s2) ++
                                (encStr (spb source.val s3) ++ (encStr (spb source.val s4) ++
                                (encStr (spb source.val s5) ++ (encStr (spb source.val s6) ++
                                (encStr (spb source.val s7) ++ (encStr (spb source.val s8) ++
                                (encStr (spb source.val s9) ++ (encStr (spb source.val s10) ++
                                (oct bf.value :: (encU32 (UInt32.ofNat rsv.val) ++ (octs source.val).drop at13.val)))))))))))) := by
                              rw [hd0, h1.drop_eq, h2.drop_eq, h3.drop_eq, h4.drop_eq, h5.drop_eq,
                                h6.drop_eq, h7.drop_eq, h8.drop_eq, h9.drop_eq, h10.drop_eq, hdb, hdr]
                            by_cases hfit : 62 + (spb source.val s1).length + (spb source.val s2).length +
                                (spb source.val s3).length + (spb source.val s4).length +
                                (spb source.val s5).length + (spb source.val s6).length +
                                (spb source.val s7).length + (spb source.val s8).length +
                                (spb source.val s9).length + (spb source.val s10).length ≤ 32768
                            · rw [ite_pos' hfit]
                              tryok
                              simp only [WP.spec_ok, KexRead]
                              exact {
                                in_bounds := hrl
                                ne1 := h1.nonempty, ok1 := h1.rule_ok
                                ne2 := h2.nonempty, ok2 := h2.rule_ok
                                ne3 := h3.nonempty, ok3 := h3.rule_ok
                                ne4 := h4.nonempty, ok4 := h4.rule_ok
                                ne5 := h5.nonempty, ok5 := h5.rule_ok
                                ne6 := h6.nonempty, ok6 := h6.rule_ok
                                ne7 := h7.nonempty, ok7 := h7.rule_ok
                                ne8 := h8.nonempty, ok8 := h8.rule_ok
                                ok9 := h9.rule_ok, ok10 := h10.rule_ok
                                total_le := hfit
                                drop_eq := hchain
                              }
                            · rw [ite_neg' hfit]
                              tryerr
                              simp only [KexRead]
                              rintro ⟨w, kw⟩
                              have ht := kw.total_le
                              have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                              obtain ⟨q1, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                              obtain ⟨q2, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                              obtain ⟨q3, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                              obtain ⟨q4, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                              obtain ⟨q5, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                              obtain ⟨q6, e6⟩ := peel_kex_field h6.drop_eq e5 h6.len_le (by omega)
                              obtain ⟨q7, e7⟩ := peel_kex_field h7.drop_eq e6 h7.len_le (by omega)
                              obtain ⟨q8, e8⟩ := peel_kex_field h8.drop_eq e7 h8.len_le (by omega)
                              obtain ⟨q9, e9⟩ := peel_kex_field h9.drop_eq e8 hlen9 (by omega)
                              obtain ⟨q10, _⟩ := peel_kex_field h10.drop_eq e9 hlen10 (by omega)
                              rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10] at hfit
                              exact hfit ht
                          · obtain ⟨-, hue⟩ := hr
                            tryerr
                            simp only [KexRead]
                            rintro ⟨w, kw⟩
                            have ht := kw.total_le
                            have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                            obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                            obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                            obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                            obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                            obtain ⟨_, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                            obtain ⟨_, e6⟩ := peel_kex_field h6.drop_eq e5 h6.len_le (by omega)
                            obtain ⟨_, e7⟩ := peel_kex_field h7.drop_eq e6 h7.len_le (by omega)
                            obtain ⟨_, e8⟩ := peel_kex_field h8.drop_eq e7 h8.len_le (by omega)
                            obtain ⟨_, e9⟩ := peel_kex_field h9.drop_eq e8 hlen9 (by omega)
                            obtain ⟨_, e10⟩ := peel_kex_field h10.drop_eq e9 hlen10 (by omega)
                            have htail : (octs source.val).drop at12.val = encU32 w.reserved ++ w.rest := by
                              have hcons := hdb.symm.trans e10
                              simp only [List.cons.injEq] at hcons
                              exact hcons.2
                            have := congrArg List.length htail
                            simp only [List.length_drop, octs_length, List.length_append, encU32_length] at this
                            omega
                        · obtain ⟨-, hbe⟩ := hb
                          tryerr
                          simp only [KexRead]
                          rintro ⟨w, kw⟩
                          have ht := kw.total_le
                          have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                          obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                          obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                          obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                          obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                          obtain ⟨_, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                          obtain ⟨_, e6⟩ := peel_kex_field h6.drop_eq e5 h6.len_le (by omega)
                          obtain ⟨_, e7⟩ := peel_kex_field h7.drop_eq e6 h7.len_le (by omega)
                          obtain ⟨_, e8⟩ := peel_kex_field h8.drop_eq e7 h8.len_le (by omega)
                          obtain ⟨_, e9⟩ := peel_kex_field h9.drop_eq e8 hlen9 (by omega)
                          obtain ⟨_, e10⟩ := peel_kex_field h10.drop_eq e9 hlen10 (by omega)
                          have hnil : (octs source.val).drop at11.val = [] :=
                            List.drop_eq_nil_of_le (by simp only [octs_length]; omega)
                          rw [hnil] at e10
                          cases e10
                      · tryerr
                        simp only [KexRead]
                        rintro ⟨w, kw⟩
                        have ht := kw.total_le
                        have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                        obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                        obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                        obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                        obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                        obtain ⟨_, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                        obtain ⟨_, e6⟩ := peel_kex_field h6.drop_eq e5 h6.len_le (by omega)
                        obtain ⟨_, e7⟩ := peel_kex_field h7.drop_eq e6 h7.len_le (by omega)
                        obtain ⟨_, e8⟩ := peel_kex_field h8.drop_eq e7 h8.len_le (by omega)
                        obtain ⟨_, e9⟩ := peel_kex_field h9.drop_eq e8 hlen9 (by omega)
                        refine h10 ⟨w.x10, w.follows :: (encU32 w.reserved ++ w.rest), ?_⟩
                        exact ⟨e9, by simp only [climit]; omega, kw.ok10⟩
                    · tryerr
                      simp only [KexRead]
                      rintro ⟨w, kw⟩
                      have ht := kw.total_le
                      have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                      obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                      obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                      obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                      obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                      obtain ⟨_, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                      obtain ⟨_, e6⟩ := peel_kex_field h6.drop_eq e5 h6.len_le (by omega)
                      obtain ⟨_, e7⟩ := peel_kex_field h7.drop_eq e6 h7.len_le (by omega)
                      obtain ⟨_, e8⟩ := peel_kex_field h8.drop_eq e7 h8.len_le (by omega)
                      refine h9 ⟨w.x9, encStr w.x10 ++ (w.follows :: (encU32 w.reserved ++ w.rest)), ?_⟩
                      exact ⟨e8, by simp only [climit]; omega, kw.ok9⟩
                  · tryerr
                    simp only [KexRead]
                    rintro ⟨w, kw⟩
                    have ht := kw.total_le
                    have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                    obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                    obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                    obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                    obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                    obtain ⟨_, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                    obtain ⟨_, e6⟩ := peel_kex_field h6.drop_eq e5 h6.len_le (by omega)
                    obtain ⟨_, e7⟩ := peel_kex_field h7.drop_eq e6 h7.len_le (by omega)
                    exact h8 ⟨w.x8, _, { drop_eq := e7, len_le := by omega, nonempty := kw.ne8, rule_ok := kw.ok8 }⟩
                · tryerr
                  simp only [KexRead]
                  rintro ⟨w, kw⟩
                  have ht := kw.total_le
                  have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                  obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                  obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                  obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                  obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                  obtain ⟨_, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                  obtain ⟨_, e6⟩ := peel_kex_field h6.drop_eq e5 h6.len_le (by omega)
                  exact h7 ⟨w.x7, _, { drop_eq := e6, len_le := by omega, nonempty := kw.ne7, rule_ok := kw.ok7 }⟩
              · tryerr
                simp only [KexRead]
                rintro ⟨w, kw⟩
                have ht := kw.total_le
                have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
                obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
                obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
                obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
                obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
                obtain ⟨_, e5⟩ := peel_kex_field h5.drop_eq e4 h5.len_le (by omega)
                exact h6 ⟨w.x6, _, { drop_eq := e5, len_le := by omega, nonempty := kw.ne6, rule_ok := kw.ok6 }⟩
            · tryerr
              simp only [KexRead]
              rintro ⟨w, kw⟩
              have ht := kw.total_le
              have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
              obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
              obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
              obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
              obtain ⟨_, e4⟩ := peel_kex_field h4.drop_eq e3 h4.len_le (by omega)
              exact h5 ⟨w.x5, _, { drop_eq := e4, len_le := by omega, nonempty := kw.ne5, rule_ok := kw.ok5 }⟩
          · tryerr
            simp only [KexRead]
            rintro ⟨w, kw⟩
            have ht := kw.total_le
            have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
            obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
            obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
            obtain ⟨_, e3⟩ := peel_kex_field h3.drop_eq e2 h3.len_le (by omega)
            exact h4 ⟨w.x4, _, { drop_eq := e3, len_le := by omega, nonempty := kw.ne4, rule_ok := kw.ok4 }⟩
        · tryerr
          simp only [KexRead]
          rintro ⟨w, kw⟩
          have ht := kw.total_le
          have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
          obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
          obtain ⟨_, e2⟩ := peel_kex_field h2.drop_eq e1 h2.len_le (by omega)
          exact h3 ⟨w.x3, _, { drop_eq := e2, len_le := by omega, nonempty := kw.ne3, rule_ok := kw.ok3 }⟩
      · tryerr
        simp only [KexRead]
        rintro ⟨w, kw⟩
        have ht := kw.total_le
        have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
        obtain ⟨_, e1⟩ := peel_kex_field h1.drop_eq e0 h1.len_le (by omega)
        exact h2 ⟨w.x2, _, { drop_eq := e1, len_le := by omega, nonempty := kw.ne2, rule_ok := kw.ok2 }⟩
    · tryerr
      simp only [KexRead]
      rintro ⟨w, kw⟩
      have ht := kw.total_le
      have e0 := (append_split (hd0.symm.trans kw.drop_eq) (hQ.trans kw.cookie_len.symm)).2
      exact h1 ⟨w.x1, _, { drop_eq := e0, len_le := by omega, nonempty := kw.ne1, rule_ok := kw.ok1 }⟩
  · obtain ⟨rfl, h16⟩ := h
    tryerr
    simp only [KexRead]
    rintro ⟨w, kw⟩
    have := congrArg List.length kw.drop_eq
    simp only [List.length_drop, octs_length, List.length_append, kw.cookie_len] at this
    omega

end SshMessages
