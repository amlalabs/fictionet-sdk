import SshProofs.Lemmas.MessageWriters

/-! # Effect lemmas for `put_algorithms` and `KexInit.write` (RFC 4253 section 7.1) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshKexWriter

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters SshMessageWriters

/-- Preconditions sufficient for `ssh.put_algorithms` to succeed. -/
structure AlgWriteReq (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) : Prop where
  span_in : SpanIn input sp
  nonempty : spb input.val sp ≠ []
  len_le : (spb input.val sp).length ≤ 32768
  rule_ok : contentRule .Names (spb input.val sp) = true
  has_room : a.val + 4 + (spb input.val sp).length ≤ out.length

/-- What `put_algorithms` writes: a non-empty name-list a span covers. -/
def AlgWrote (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input sp ∧ spb input.val sp ≠ [] ∧
      contentRule .Names (spb input.val sp) = true ∧ Wrote out a (encStr (spb input.val sp)) n out'
  | .Err _, _ => ¬ AlgWriteReq input sp out a

theorem put_algorithms_spec (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) :
    ssh.put_algorithms input sp out a ⦃ r out' => AlgWrote input sp out a r out' ⦄ := by
  unfold ssh.put_algorithms fictionet_codec.parse.Span.is_empty
  simp only [bind_ok]
  by_cases he : sp.end ≤ sp.start
  · rw [ite_pos' (by simpa using he)]
    simp only [WP.spec_ok, WP.uncurry'_pair, AlgWrote]
    intro req
    apply req.nonempty
    have : (spb input.val sp).length = 0 := by
      rw [spb_length input.val sp req.span_in.1 (by simpa [Slice.length] using req.span_in.2)]
      scalar_tac
    exact List.eq_nil_of_length_eq_zero this
  · rw [ite_neg' (by simpa using he)]
    apply WP.spec_mono (put_field_spec input sp out a .Names)
    rintro ⟨r1, out1⟩ h1
    simp only [WP.uncurry'_pair] at h1 ⊢
    rcases r1 with n1 | e1
    · refine ⟨⟨h1.span_ordered, h1.span_in_bounds⟩, ?_, h1.rule_ok, h1.wrote⟩
      intro hn
      have := spb_length input.val sp h1.span_ordered (by simpa [Slice.length] using h1.span_in_bounds)
      rw [hn] at this
      simp only [List.length_nil] at this
      scalar_tac
    · intro req
      exact h1 {
        span_ordered := req.span_in.1
        span_in_bounds := req.span_in.2
        len_le := by simpa [climit] using req.len_le
        rule_ok := req.rule_ok
        has_room := req.has_room
      }

/-- Validity of all ten span fields and the reserved field of `ssh.KexInit` for writing. -/
structure KexWriteFields (input : Slice U8) (k : ssh.KexInit) : Prop where
  in1 : SpanIn input k.kex_algorithms
  ne1 : spb input.val k.kex_algorithms ≠ []
  ok1 : contentRule .Names (spb input.val k.kex_algorithms) = true
  in2 : SpanIn input k.server_host_key_algorithms
  ne2 : spb input.val k.server_host_key_algorithms ≠ []
  ok2 : contentRule .Names (spb input.val k.server_host_key_algorithms) = true
  in3 : SpanIn input k.encryption_client_to_server
  ne3 : spb input.val k.encryption_client_to_server ≠ []
  ok3 : contentRule .Names (spb input.val k.encryption_client_to_server) = true
  in4 : SpanIn input k.encryption_server_to_client
  ne4 : spb input.val k.encryption_server_to_client ≠ []
  ok4 : contentRule .Names (spb input.val k.encryption_server_to_client) = true
  in5 : SpanIn input k.mac_client_to_server
  ne5 : spb input.val k.mac_client_to_server ≠ []
  ok5 : contentRule .Names (spb input.val k.mac_client_to_server) = true
  in6 : SpanIn input k.mac_server_to_client
  ne6 : spb input.val k.mac_server_to_client ≠ []
  ok6 : contentRule .Names (spb input.val k.mac_server_to_client) = true
  in7 : SpanIn input k.compression_client_to_server
  ne7 : spb input.val k.compression_client_to_server ≠ []
  ok7 : contentRule .Names (spb input.val k.compression_client_to_server) = true
  in8 : SpanIn input k.compression_server_to_client
  ne8 : spb input.val k.compression_server_to_client ≠ []
  ok8 : contentRule .Names (spb input.val k.compression_server_to_client) = true
  in9 : SpanIn input k.languages_client_to_server
  ok9 : contentRule .Languages (spb input.val k.languages_client_to_server) = true
  in10 : SpanIn input k.languages_server_to_client
  ok10 : contentRule .Languages (spb input.val k.languages_server_to_client) = true
  reserved_zero : k.reserved = 0#u32

/-- What `KexInit::write` gives. -/
def KexWrote (input : Slice U8) (k : ssh.KexInit) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => KexWriteFields input k ∧
      62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ 32768 ∧
      Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server) ++ encStr (spb input.val k.languages_server_to_client) ++ encBool (oct k.first_kex_packet_follows.value != 0) ++ encU32 0) n out'
  | .Err _, _ => ¬ (KexWriteFields input k ∧
      62 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ 32768 ∧
      a.val + 61 + (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length ≤ out.length)

theorem cookie_len (k : ssh.KexInit) : (octs k.cookie.val).length = 16 := by
  simp [octs_length]

/-- Each span's octets, when it lies in `input`, count its length. -/
theorem kex_lens (input : Slice U8) (k : ssh.KexInit) (h : KexWriteFields input k) :
    (spb input.val k.kex_algorithms).length + (spb input.val k.server_host_key_algorithms).length + (spb input.val k.encryption_client_to_server).length + (spb input.val k.encryption_server_to_client).length + (spb input.val k.mac_client_to_server).length + (spb input.val k.mac_server_to_client).length + (spb input.val k.compression_client_to_server).length + (spb input.val k.compression_server_to_client).length + (spb input.val k.languages_client_to_server).length + (spb input.val k.languages_server_to_client).length = (k.kex_algorithms.end.val - k.kex_algorithms.start.val) + (k.server_host_key_algorithms.end.val - k.server_host_key_algorithms.start.val) + (k.encryption_client_to_server.end.val - k.encryption_client_to_server.start.val) + (k.encryption_server_to_client.end.val - k.encryption_server_to_client.start.val) + (k.mac_client_to_server.end.val - k.mac_client_to_server.start.val) + (k.mac_server_to_client.end.val - k.mac_server_to_client.start.val) + (k.compression_client_to_server.end.val - k.compression_client_to_server.start.val) + (k.compression_server_to_client.end.val - k.compression_server_to_client.start.val) + (k.languages_client_to_server.end.val - k.languages_client_to_server.start.val) + (k.languages_server_to_client.end.val - k.languages_server_to_client.start.val) := by
  rw [spanIn_length h.in1, spanIn_length h.in2, spanIn_length h.in3, spanIn_length h.in4,
    spanIn_length h.in5, spanIn_length h.in6, spanIn_length h.in7, spanIn_length h.in8,
    spanIn_length h.in9, spanIn_length h.in10]

theorem kw_err0 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val) n o) (h : ¬ AlgWriteReq input k.kex_algorithms o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in1, nonempty := kf.ne1, len_le := by omega, rule_ok := kf.ok1, has_room := by omega }

theorem kw_err1 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms)) n o)
    (h : ¬ AlgWriteReq input k.server_host_key_algorithms o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in2, nonempty := kf.ne2, len_le := by omega, rule_ok := kf.ok2, has_room := by omega }

theorem kw_err2 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms)) n o)
    (h : ¬ AlgWriteReq input k.encryption_client_to_server o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in3, nonempty := kf.ne3, len_le := by omega, rule_ok := kf.ok3, has_room := by omega }

theorem kw_err3 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server)) n o)
    (h : ¬ AlgWriteReq input k.encryption_server_to_client o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in4, nonempty := kf.ne4, len_le := by omega, rule_ok := kf.ok4, has_room := by omega }

theorem kw_err4 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client)) n o)
    (h : ¬ AlgWriteReq input k.mac_client_to_server o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in5, nonempty := kf.ne5, len_le := by omega, rule_ok := kf.ok5, has_room := by omega }

theorem kw_err5 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server)) n o)
    (h : ¬ AlgWriteReq input k.mac_server_to_client o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in6, nonempty := kf.ne6, len_le := by omega, rule_ok := kf.ok6, has_room := by omega }

theorem kw_err6 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client)) n o)
    (h : ¬ AlgWriteReq input k.compression_client_to_server o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in7, nonempty := kf.ne7, len_le := by omega, rule_ok := kf.ok7, has_room := by omega }

theorem kw_err7 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server)) n o)
    (h : ¬ AlgWriteReq input k.compression_server_to_client o n) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h { span_in := kf.in8, nonempty := kf.ne8, len_le := by omega, rule_ok := kf.ok8, has_room := by omega }

theorem kw_err8 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client)) n o)
    (h : ¬ FieldWriteReq input k.languages_client_to_server o n .Languages) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h {
    span_ordered := kf.in9.1
    span_in_bounds := kf.in9.2
    len_le := by simp only [climit]; omega
    rule_ok := kf.ok9
    has_room := by omega
  }

theorem kw_err9 (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server)) n o)
    (h : ¬ FieldWriteReq input k.languages_server_to_client o n .Languages) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨kf, hsum, hroom⟩
  obtain ⟨hn, -, hl, -⟩ := W
  simp only [List.length_append, encStr_length, cookie_len] at hn
  exact h {
    span_ordered := kf.in10.1
    span_in_bounds := kf.in10.2
    len_le := by simp only [climit]; omega
    rule_ok := kf.ok10
    has_room := by omega
  }

theorem kw_errc (input : Slice U8) (k : ssh.KexInit) (out o' : Slice U8) (a : Usize) (e : ssh.Error)
    (h : out.length < a.val + (Std.Array.to_slice k.cookie).length) :
    KexWrote input k out a (.Err e) o' := by
  simp only [KexWrote]
  rintro ⟨-, -, hroom⟩
  have : (Std.Array.to_slice k.cookie).length = 16 := by simp [Slice.length, to_slice_val]
  omega

theorem kw_errb (input : Slice U8) (k : ssh.KexInit) (out o o' : Slice U8) (a n : Usize) (e : ssh.Error)
    (W : Wrote out a (octs k.cookie.val ++ encStr (spb input.val k.kex_algorithms) ++ encStr (spb input.val k.server_host_key_algorithms) ++ encStr (spb input.val k.encryption_client_to_server) ++ encStr (spb input.val k.encryption_server_to_client) ++ encStr (spb input.val k.mac_client_to_server) ++ encStr (spb input.val k.mac_server_to_client) ++ encStr (spb input.val k.compression_client_to_server) ++ encStr (spb input.val k.compression_server_to_client) ++ encStr (spb input.val k.languages_client_to_server) ++ encStr (spb input.val k.languages_server_to_client)) n o)
    (h : o.length < n.val + 1) :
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
  rintro ⟨kf, -⟩
  exact h kf.reserved_zero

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
                        · have y8 : SpanIn input k.languages_client_to_server :=
                            ⟨h9.span_ordered, h9.span_in_bounds⟩
                          have W9 := wrote_trans W8 h9.wrote
                          tryok
                          apply WP.spec_bind (put_field_spec input k.languages_server_to_client o9 n9 .Languages)
                          rintro ⟨r10, o10⟩ h10
                          simp only [WP.uncurry'_pair] at h10
                          simp only [uncurry_apply_pair]
                          rcases r10 with n10 | e10
                          · have y9 : SpanIn input k.languages_server_to_client :=
                              ⟨h10.span_ordered, h10.span_in_bounds⟩
                            have W10 := wrote_trans W9 h10.wrote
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
                                have hC : KexWriteFields input k := {
                                  in1 := y0, ne1 := m0, ok1 := c0
                                  in2 := y1, ne2 := m1, ok2 := c1
                                  in3 := y2, ne3 := m2, ok3 := c2
                                  in4 := y3, ne4 := m3, ok4 := c3
                                  in5 := y4, ne5 := m4, ok5 := c4
                                  in6 := y5, ne6 := m5, ok6 := c5
                                  in7 := y6, ne7 := m6, ok7 := c6
                                  in8 := y7, ne8 := m7, ok8 := c7
                                  in9 := y8, ok9 := h9.rule_ok
                                  in10 := y9, ok10 := h10.rule_ok
                                  reserved_zero := hrv
                                }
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
