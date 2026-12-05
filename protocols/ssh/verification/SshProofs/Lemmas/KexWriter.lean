import SshProofs.Lemmas.MessageWriters

/-! # `KexInit::write` of `protocols/ssh/src/ssh.rs`

The SSH_MSG_KEXINIT body writer against RFC 4253 section 7.1: when it
succeeds it wrote the cookie, the ten name-lists its spans hold, the
boolean and a zero reserved field, every list following its rule; when it
fails, a span runs past `input`, a list breaks its rule, the body makes
more than a payload, or `out` has no room. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshKexWriter

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters

/-- What `put_algorithms` writes: a non-empty name-list a span covers. -/
def AlgWrote (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input sp ∧ spb input.val sp ≠ [] ∧
      contentRule .Names (spb input.val sp) = true ∧ Wrote out a (encStr (spb input.val sp)) n out'
  | .Err _, _ => ¬ (SpanIn input sp ∧ spb input.val sp ≠ [] ∧
      (spb input.val sp).length ≤ 32768 ∧ contentRule .Names (spb input.val sp) = true ∧
      a.val + 4 + (spb input.val sp).length ≤ out.length)

theorem put_algorithms_spec (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) :
    ssh.put_algorithms input sp out a ⦃ r out' => AlgWrote input sp out a r out' ⦄ := by
  unfold ssh.put_algorithms fictionet_codec.parse.Span.is_empty
  simp only [bind_ok]
  by_cases he : sp.end ≤ sp.start
  · rw [ite_pos' (by simpa using he)]
    simp only [WP.spec_ok, WP.uncurry'_pair, AlgWrote]
    rintro ⟨⟨h1, h2⟩, hne, -⟩
    apply hne
    have : (spb input.val sp).length = 0 := by
      rw [spb_length input.val sp h1 (by simpa [Slice.length] using h2)]
      scalar_tac
    exact List.eq_nil_of_length_eq_zero this
  · rw [ite_neg' (by simpa using he)]
    apply WP.spec_mono (put_field_spec input sp out a .Names)
    rintro ⟨r1, out1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · obtain ⟨s1, s1', w1, -, c1⟩ := h1
      refine ⟨⟨s1, s1'⟩, ?_, c1, w1⟩
      intro hn
      have := spb_length input.val sp s1 (by simpa [Slice.length] using s1')
      rw [hn] at this
      simp only [List.length_nil] at this
      scalar_tac
    · rintro ⟨sp1, -, hl, hc, hr⟩
      exact h1 ⟨sp1.1, sp1.2, by simpa [climit] using hl, hc, hr⟩
theorem kex_fits_raw (k : ssh.KexInit) :
    ssh.KexInit.fits k ⦃ r => r = if 62 + (k.kex_algorithms.end.val - k.kex_algorithms.start.val) + (k.server_host_key_algorithms.end.val - k.server_host_key_algorithms.start.val) + (k.encryption_client_to_server.end.val - k.encryption_client_to_server.start.val) + (k.encryption_server_to_client.end.val - k.encryption_server_to_client.start.val) + (k.mac_client_to_server.end.val - k.mac_client_to_server.start.val) + (k.mac_server_to_client.end.val - k.mac_server_to_client.start.val) + (k.compression_client_to_server.end.val - k.compression_client_to_server.start.val) + (k.compression_server_to_client.end.val - k.compression_server_to_client.start.val) + (k.languages_client_to_server.end.val - k.languages_client_to_server.start.val) + (k.languages_server_to_client.end.val - k.languages_server_to_client.start.val) ≤ 32768 then .Ok () else .Err .Length ⦄ := by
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

/-- What `KexInit::write` gives. -/
def KexWrote (input : Slice U8) (k : ssh.KexInit) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => (SpanIn input k.kex_algorithms ∧ (spb input.val k.kex_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.kex_algorithms) = true ∧ SpanIn input k.server_host_key_algorithms ∧ (spb input.val k.server_host_key_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.server_host_key_algorithms) = true ∧ SpanIn input k.encryption_client_to_server ∧ (spb input.val k.encryption_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_client_to_server) = true ∧ SpanIn input k.encryption_server_to_client ∧ (spb input.val k.encryption_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_server_to_client) = true ∧ SpanIn input k.mac_client_to_server ∧ (spb input.val k.mac_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.mac_client_to_server) = true ∧ SpanIn input k.mac_server_to_client ∧ (spb input.val k.mac_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.mac_server_to_client) = true ∧ SpanIn input k.compression_client_to_server ∧ (spb input.val k.compression_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.compression_client_to_server) = true ∧ SpanIn input k.compression_server_to_client ∧ (spb input.val k.compression_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.compression_server_to_client) = true ∧ SpanIn input k.languages_client_to_server ∧ contentRule .Languages (spb input.val k.languages_client_to_server) = true ∧ SpanIn input k.languages_server_to_client ∧ contentRule .Languages (spb input.val k.languages_server_to_client) = true ∧ k.reserved = 0#u32) ∧ 62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ 32768 ∧
      Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server) ++ encStr (spb input.val k.languages_server_to_client) ++ encBool (oct k.first_kex_packet_follows.value != 0) ++ encU32 0) n out'
  | .Err _, _ => ¬ ((SpanIn input k.kex_algorithms ∧ (spb input.val k.kex_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.kex_algorithms) = true ∧ SpanIn input k.server_host_key_algorithms ∧ (spb input.val k.server_host_key_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.server_host_key_algorithms) = true ∧ SpanIn input k.encryption_client_to_server ∧ (spb input.val k.encryption_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_client_to_server) = true ∧ SpanIn input k.encryption_server_to_client ∧ (spb input.val k.encryption_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_server_to_client) = true ∧ SpanIn input k.mac_client_to_server ∧ (spb input.val k.mac_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.mac_client_to_server) = true ∧ SpanIn input k.mac_server_to_client ∧ (spb input.val k.mac_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.mac_server_to_client) = true ∧ SpanIn input k.compression_client_to_server ∧ (spb input.val k.compression_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.compression_client_to_server) = true ∧ SpanIn input k.compression_server_to_client ∧ (spb input.val k.compression_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.compression_server_to_client) = true ∧ SpanIn input k.languages_client_to_server ∧ contentRule .Languages (spb input.val k.languages_client_to_server) = true ∧ SpanIn input k.languages_server_to_client ∧ contentRule .Languages (spb input.val k.languages_server_to_client) = true ∧ k.reserved = 0#u32) ∧
      62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ 32768 ∧ a.val + 61 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ out.length)

theorem cookie_len (k : ssh.KexInit) : (octs k.cookie.val).length = 16 := by
  simp [octs_length]

/-- Each span's octets, when it lies in `input`, count its length. -/
theorem kex_lens (input : Slice U8) (k : ssh.KexInit) (h : SpanIn input k.kex_algorithms ∧ (spb input.val k.kex_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.kex_algorithms) = true ∧ SpanIn input k.server_host_key_algorithms ∧ (spb input.val k.server_host_key_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.server_host_key_algorithms) = true ∧ SpanIn input k.encryption_client_to_server ∧ (spb input.val k.encryption_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_client_to_server) = true ∧ SpanIn input k.encryption_server_to_client ∧ (spb input.val k.encryption_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_server_to_client) = true ∧ SpanIn input k.mac_client_to_server ∧ (spb input.val k.mac_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.mac_client_to_server) = true ∧ SpanIn input k.mac_server_to_client ∧ (spb input.val k.mac_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.mac_server_to_client) = true ∧ SpanIn input k.compression_client_to_server ∧ (spb input.val k.compression_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.compression_client_to_server) = true ∧ SpanIn input k.compression_server_to_client ∧ (spb input.val k.compression_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.compression_server_to_client) = true ∧ SpanIn input k.languages_client_to_server ∧ contentRule .Languages (spb input.val k.languages_client_to_server) = true ∧ SpanIn input k.languages_server_to_client ∧ contentRule .Languages (spb input.val k.languages_server_to_client) = true ∧ k.reserved = 0#u32) :
    (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length = (k.kex_algorithms.end.val - k.kex_algorithms.start.val) + (k.server_host_key_algorithms.end.val - k.server_host_key_algorithms.start.val) + (k.encryption_client_to_server.end.val - k.encryption_client_to_server.start.val) + (k.encryption_server_to_client.end.val - k.encryption_server_to_client.start.val) + (k.mac_client_to_server.end.val - k.mac_client_to_server.start.val) + (k.mac_server_to_client.end.val - k.mac_server_to_client.start.val) + (k.compression_client_to_server.end.val - k.compression_client_to_server.start.val) + (k.compression_server_to_client.end.val - k.compression_server_to_client.start.val) + (k.languages_client_to_server.end.val - k.languages_client_to_server.start.val) + (k.languages_server_to_client.end.val - k.languages_server_to_client.start.val) := by
  obtain ⟨x1, -, -, x2, -, -, x3, -, -, x4, -, -, x5, -, -, x6, -, -, x7, -, -, x8, -, -, x9, -, x10, -, -⟩ := h
  rw [spanIn_length x1, spanIn_length x2, spanIn_length x3, spanIn_length x4, spanIn_length x5, spanIn_length x6, spanIn_length x7, spanIn_length x8, spanIn_length x9, spanIn_length x10]

theorem kw_err0 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val) n o) (h : ¬ (SpanIn input k.kex_algorithms ∧ (spb input.val k.kex_algorithms) ≠ [] ∧ (spb input.val k.kex_algorithms).length ≤ 32768 ∧ contentRule .Names (spb input.val k.kex_algorithms) = true ∧ n.val + 4 + (spb input.val k.kex_algorithms).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y0, m0, by omega, c0, by omega⟩

theorem kw_err1 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms)) n o) (h : ¬ (SpanIn input k.server_host_key_algorithms ∧ (spb input.val k.server_host_key_algorithms) ≠ [] ∧ (spb input.val k.server_host_key_algorithms).length ≤ 32768 ∧ contentRule .Names (spb input.val k.server_host_key_algorithms) = true ∧ n.val + 4 + (spb input.val k.server_host_key_algorithms).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y1, m1, by omega, c1, by omega⟩

theorem kw_err2 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms)) n o) (h : ¬ (SpanIn input k.encryption_client_to_server ∧ (spb input.val k.encryption_client_to_server) ≠ [] ∧ (spb input.val k.encryption_client_to_server).length ≤ 32768 ∧ contentRule .Names (spb input.val k.encryption_client_to_server) = true ∧ n.val + 4 + (spb input.val k.encryption_client_to_server).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y2, m2, by omega, c2, by omega⟩

theorem kw_err3 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server)) n o) (h : ¬ (SpanIn input k.encryption_server_to_client ∧ (spb input.val k.encryption_server_to_client) ≠ [] ∧ (spb input.val k.encryption_server_to_client).length ≤ 32768 ∧ contentRule .Names (spb input.val k.encryption_server_to_client) = true ∧ n.val + 4 + (spb input.val k.encryption_server_to_client).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y3, m3, by omega, c3, by omega⟩

theorem kw_err4 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client)) n o) (h : ¬ (SpanIn input k.mac_client_to_server ∧ (spb input.val k.mac_client_to_server) ≠ [] ∧ (spb input.val k.mac_client_to_server).length ≤ 32768 ∧ contentRule .Names (spb input.val k.mac_client_to_server) = true ∧ n.val + 4 + (spb input.val k.mac_client_to_server).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y4, m4, by omega, c4, by omega⟩

theorem kw_err5 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server)) n o) (h : ¬ (SpanIn input k.mac_server_to_client ∧ (spb input.val k.mac_server_to_client) ≠ [] ∧ (spb input.val k.mac_server_to_client).length ≤ 32768 ∧ contentRule .Names (spb input.val k.mac_server_to_client) = true ∧ n.val + 4 + (spb input.val k.mac_server_to_client).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y5, m5, by omega, c5, by omega⟩

theorem kw_err6 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client)) n o) (h : ¬ (SpanIn input k.compression_client_to_server ∧ (spb input.val k.compression_client_to_server) ≠ [] ∧ (spb input.val k.compression_client_to_server).length ≤ 32768 ∧ contentRule .Names (spb input.val k.compression_client_to_server) = true ∧ n.val + 4 + (spb input.val k.compression_client_to_server).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y6, m6, by omega, c6, by omega⟩

theorem kw_err7 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server)) n o) (h : ¬ (SpanIn input k.compression_server_to_client ∧ (spb input.val k.compression_server_to_client) ≠ [] ∧ (spb input.val k.compression_server_to_client).length ≤ 32768 ∧ contentRule .Names (spb input.val k.compression_server_to_client) = true ∧ n.val + 4 + (spb input.val k.compression_server_to_client).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y7, m7, by omega, c7, by omega⟩

theorem kw_err8 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client)) n o) (h : ¬ (k.languages_client_to_server.start.val ≤ k.languages_client_to_server.end.val ∧ k.languages_client_to_server.end.val ≤ input.length ∧ (spb input.val k.languages_client_to_server).length ≤ climit .Languages ∧ contentRule .Languages (spb input.val k.languages_client_to_server) = true ∧ n.val + 4 + (spb input.val k.languages_client_to_server).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y8.1, y8.2, by simp only [climit]; omega, c8, by omega⟩

theorem kw_err9 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server)) n o) (h : ¬ (k.languages_server_to_client.start.val ≤ k.languages_server_to_client.end.val ∧ k.languages_server_to_client.end.val ≤ input.length ∧ (spb input.val k.languages_server_to_client).length ≤ climit .Languages ∧ contentRule .Languages (spb input.val k.languages_server_to_client) = true ∧ n.val + 4 + (spb input.val k.languages_server_to_client).length ≤ o.length)) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h ⟨y9.1, y9.2, by simp only [climit]; omega, c9, by omega⟩

theorem kw_errc (input : Slice U8) (k : ssh.KexInit) (out o' : Slice U8) (a : Usize) (e : ssh.Error)
    (h : out.length < a.val + (Std.Array.to_slice k.cookie).length) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨-, -, hroom⟩
  have : (Std.Array.to_slice k.cookie).length = 16 := by simp [Slice.length, to_slice_val]
  omega

theorem kw_errb (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server) ++ encStr (spb input.val k.languages_server_to_client)) n o) (h : o.length < n.val + 1) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨-, -, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  omega

theorem kw_erru (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server) ++ encStr (spb input.val k.languages_server_to_client) ++ encBool (oct k.first_kex_packet_follows.value != 0)) n o)
    (h : o.length < n.val + 4) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨-, -, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len, encBool_length] at hn
  omega

theorem kw_errf (input : Slice U8) (k : ssh.KexInit) (out o' : Slice U8) (a : Usize) (e : ssh.Error)
    (h : ¬ 62 + (k.kex_algorithms.end.val - k.kex_algorithms.start.val) + (k.server_host_key_algorithms.end.val - k.server_host_key_algorithms.start.val) + (k.encryption_client_to_server.end.val - k.encryption_client_to_server.start.val) + (k.encryption_server_to_client.end.val - k.encryption_server_to_client.start.val) + (k.mac_client_to_server.end.val - k.mac_client_to_server.start.val) + (k.mac_server_to_client.end.val - k.mac_server_to_client.start.val) + (k.compression_client_to_server.end.val - k.compression_client_to_server.start.val) + (k.compression_server_to_client.end.val - k.compression_server_to_client.start.val) + (k.languages_client_to_server.end.val - k.languages_client_to_server.start.val) + (k.languages_server_to_client.end.val - k.languages_server_to_client.start.val) ≤ 32768) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨hC, hsum, -⟩
  have := kex_lens input k hC
  omega

theorem kw_errr (input : Slice U8) (k : ssh.KexInit) (out o' : Slice U8) (a : Usize) (e : ssh.Error)
    (h : ¬ k.reserved = 0#u32) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, rv⟩, -⟩
  exact h rv

theorem enc_zero : encU32 (UInt32.ofNat (0#u32).val) = encU32 0 := rfl

theorem kexinit_write_spec (k : ssh.KexInit) (input out : Slice U8) (a : Usize) :
    ssh.KexInit.write k input out a ⦃ r out' => KexWrote input k out a r out' ⦄ := by
  unfold ssh.KexInit.write
  apply WP.spec_bind (kex_fits_raw k)
  intro r hr
  subst hr
  by_cases hfit : 62 + (k.kex_algorithms.end.val - k.kex_algorithms.start.val) + (k.server_host_key_algorithms.end.val - k.server_host_key_algorithms.start.val) + (k.encryption_client_to_server.end.val - k.encryption_client_to_server.start.val) + (k.encryption_server_to_client.end.val - k.encryption_server_to_client.start.val) + (k.mac_client_to_server.end.val - k.mac_client_to_server.start.val) + (k.mac_server_to_client.end.val - k.mac_server_to_client.start.val) + (k.compression_client_to_server.end.val - k.compression_client_to_server.start.val) + (k.compression_server_to_client.end.val - k.compression_server_to_client.start.val) + (k.languages_client_to_server.end.val - k.languages_client_to_server.start.val) + (k.languages_server_to_client.end.val - k.languages_server_to_client.start.val) ≤ 32768
  · rw [ite_pos' hfit]
    tryok
    by_cases hrv : k.reserved = 0#u32
    · have hb : (k.reserved != 0#u32) = false := by simp [hrv]
      rw [hb]
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      apply WP.spec_bind (put_spec out a _)
      rintro ⟨r0, o0⟩ h0
      simp only [WP.uncurry'_pair] at h0
      simp only [uncurry_apply_pair]
      rcases r0 with n0 | e0
      · rw [to_slice_val] at h0
        have W0 := h0
        tryok
        apply WP.spec_bind (put_algorithms_spec input k.kex_algorithms o0 n0)
        rintro ⟨r1, o1⟩ h1
        simp only [WP.uncurry'_pair] at h1
        simp only [uncurry_apply_pair]
        rcases r1 with n1 | e1
        · obtain ⟨y0, m0, c0, w1⟩ := h1
          have W1 := wrote_trans W0 w1
          tryok
          apply WP.spec_bind (put_algorithms_spec input k.server_host_key_algorithms o1 n1)
          rintro ⟨r2, o2⟩ h2
          simp only [WP.uncurry'_pair] at h2
          simp only [uncurry_apply_pair]
          rcases r2 with n2 | e2
          · obtain ⟨y1, m1, c1, w2⟩ := h2
            have W2 := wrote_trans W1 w2
            tryok
            apply WP.spec_bind (put_algorithms_spec input k.encryption_client_to_server o2 n2)
            rintro ⟨r3, o3⟩ h3
            simp only [WP.uncurry'_pair] at h3
            simp only [uncurry_apply_pair]
            rcases r3 with n3 | e3
            · obtain ⟨y2, m2, c2, w3⟩ := h3
              have W3 := wrote_trans W2 w3
              tryok
              apply WP.spec_bind (put_algorithms_spec input k.encryption_server_to_client o3 n3)
              rintro ⟨r4, o4⟩ h4
              simp only [WP.uncurry'_pair] at h4
              simp only [uncurry_apply_pair]
              rcases r4 with n4 | e4
              · obtain ⟨y3, m3, c3, w4⟩ := h4
                have W4 := wrote_trans W3 w4
                tryok
                apply WP.spec_bind (put_algorithms_spec input k.mac_client_to_server o4 n4)
                rintro ⟨r5, o5⟩ h5
                simp only [WP.uncurry'_pair] at h5
                simp only [uncurry_apply_pair]
                rcases r5 with n5 | e5
                · obtain ⟨y4, m4, c4, w5⟩ := h5
                  have W5 := wrote_trans W4 w5
                  tryok
                  apply WP.spec_bind (put_algorithms_spec input k.mac_server_to_client o5 n5)
                  rintro ⟨r6, o6⟩ h6
                  simp only [WP.uncurry'_pair] at h6
                  simp only [uncurry_apply_pair]
                  rcases r6 with n6 | e6
                  · obtain ⟨y5, m5, c5, w6⟩ := h6
                    have W6 := wrote_trans W5 w6
                    tryok
                    apply WP.spec_bind (put_algorithms_spec input k.compression_client_to_server o6 n6)
                    rintro ⟨r7, o7⟩ h7
                    simp only [WP.uncurry'_pair] at h7
                    simp only [uncurry_apply_pair]
                    rcases r7 with n7 | e7
                    · obtain ⟨y6, m6, c6, w7⟩ := h7
                      have W7 := wrote_trans W6 w7
                      tryok
                      apply WP.spec_bind (put_algorithms_spec input k.compression_server_to_client o7 n7)
                      rintro ⟨r8, o8⟩ h8
                      simp only [WP.uncurry'_pair] at h8
                      simp only [uncurry_apply_pair]
                      rcases r8 with n8 | e8
                      · obtain ⟨y7, m7, c7, w8⟩ := h8
                        have W8 := wrote_trans W7 w8
                        tryok
                        apply WP.spec_bind (put_field_spec input k.languages_client_to_server o8 n8 .Languages)
                        rintro ⟨r9, o9⟩ h9
                        simp only [WP.uncurry'_pair] at h9
                        simp only [uncurry_apply_pair]
                        rcases r9 with n9 | e9
                        · obtain ⟨f8, g8, w9, -, c8⟩ := h9
                          have y8 : SpanIn input k.languages_client_to_server := ⟨f8, g8⟩
                          have W9 := wrote_trans W8 w9
                          tryok
                          apply WP.spec_bind (put_field_spec input k.languages_server_to_client o9 n9 .Languages)
                          rintro ⟨r10, o10⟩ h10
                          simp only [WP.uncurry'_pair] at h10
                          simp only [uncurry_apply_pair]
                          rcases r10 with n10 | e10
                          · obtain ⟨f9, g9, w10, -, c9⟩ := h10
                            have y9 : SpanIn input k.languages_server_to_client := ⟨f9, g9⟩
                            have W10 := wrote_trans W9 w10
                            tryok
                            apply WP.spec_bind (boolean_write_spec k.first_kex_packet_follows o10 n10)
                            rintro ⟨r11, o11⟩ h11
                            simp only [WP.uncurry'_pair] at h11
                            simp only [uncurry_apply_pair]
                            rcases r11 with n11 | e11
                            · have W11 := wrote_trans W10 h11
                              tryok
                              apply WP.spec_mono (put_uint32_spec o11 n11 0#u32)
                              rintro ⟨r12, o12⟩ h12
                              simp only [WP.uncurry'_pair] at h12 ⊢
                              rcases r12 with n12 | e12
                              · rw [enc_zero] at h12
                                have hC : SpanIn input k.kex_algorithms ∧ (spb input.val k.kex_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.kex_algorithms) = true ∧ SpanIn input k.server_host_key_algorithms ∧ (spb input.val k.server_host_key_algorithms) ≠ [] ∧ contentRule .Names (spb input.val k.server_host_key_algorithms) = true ∧ SpanIn input k.encryption_client_to_server ∧ (spb input.val k.encryption_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_client_to_server) = true ∧ SpanIn input k.encryption_server_to_client ∧ (spb input.val k.encryption_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.encryption_server_to_client) = true ∧ SpanIn input k.mac_client_to_server ∧ (spb input.val k.mac_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.mac_client_to_server) = true ∧ SpanIn input k.mac_server_to_client ∧ (spb input.val k.mac_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.mac_server_to_client) = true ∧ SpanIn input k.compression_client_to_server ∧ (spb input.val k.compression_client_to_server) ≠ [] ∧ contentRule .Names (spb input.val k.compression_client_to_server) = true ∧ SpanIn input k.compression_server_to_client ∧ (spb input.val k.compression_server_to_client) ≠ [] ∧ contentRule .Names (spb input.val k.compression_server_to_client) = true ∧ SpanIn input k.languages_client_to_server ∧ contentRule .Languages (spb input.val k.languages_client_to_server) = true ∧ SpanIn input k.languages_server_to_client ∧ contentRule .Languages (spb input.val k.languages_server_to_client) = true ∧ k.reserved = 0#u32 := ⟨y0, m0, c0, y1, m1, c1, y2, m2, c2, y3, m3, c3, y4, m4, c4, y5, m5, c5, y6, m6, c6, y7, m7, c7, y8, c8, y9, c9, hrv⟩
                                exact ⟨hC, by have := kex_lens input k hC; omega, wrote_trans W11 h12⟩
                              · exact kw_erru input k out o11 o12 a n11 e12 W11 h12.2.2
                            · tryerr
                              simp only [WP.uncurry'_pair]
                              exact kw_errb input k out o10 _ a n10 e11 W10 h11.2.2
                          · tryerr
                            simp only [WP.uncurry'_pair]
                            exact kw_err9 input k out o9 _ a n9 e10 W9 h10
                        · tryerr
                          simp only [WP.uncurry'_pair]
                          exact kw_err8 input k out o8 _ a n8 e9 W8 h9
                      · tryerr
                        simp only [WP.uncurry'_pair]
                        exact kw_err7 input k out o7 _ a n7 e8 W7 h8
                    · tryerr
                      simp only [WP.uncurry'_pair]
                      exact kw_err6 input k out o6 _ a n6 e7 W6 h7
                  · tryerr
                    simp only [WP.uncurry'_pair]
                    exact kw_err5 input k out o5 _ a n5 e6 W5 h6
                · tryerr
                  simp only [WP.uncurry'_pair]
                  exact kw_err4 input k out o4 _ a n4 e5 W4 h5
              · tryerr
                simp only [WP.uncurry'_pair]
                exact kw_err3 input k out o3 _ a n3 e4 W3 h4
            · tryerr
              simp only [WP.uncurry'_pair]
              exact kw_err2 input k out o2 _ a n2 e3 W2 h3
          · tryerr
            simp only [WP.uncurry'_pair]
            exact kw_err1 input k out o1 _ a n1 e2 W1 h2
        · tryerr
          simp only [WP.uncurry'_pair]
          exact kw_err0 input k out o0 _ a n0 e1 W0 h1
      · tryerr
        simp only [WP.uncurry'_pair]
        exact kw_errc input k out _ a e0 h0.2.2
    · have hb : (k.reserved != 0#u32) = true := by simp [hrv]
      rw [hb]
      simp only [↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      exact kw_errr input k out out a _ hrv
  · rw [ite_neg' hfit]
    tryerr
    simp only [WP.uncurry'_pair]
    exact kw_errf input k out out a _ hfit

end SshKexWriter

