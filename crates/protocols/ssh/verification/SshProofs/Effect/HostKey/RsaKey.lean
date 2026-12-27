import SshProofs.Effect.HostKey.Same

/-! # Effect lemmas for `RsaKey.fits`, `RsaKey.parse`, and `RsaKey.write` (RFC 4253 section 6.6) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshHostKey

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters
open SshMessageWriters SshRfcMessages SshRfcWrite SshHostKeyFacts

theorem rsa_key_fits_spec (k : ssh_host.RsaKey) :
    ssh_host.RsaKey.fits k ⦃ r =>
      r = if (k.e.end.val - k.e.start.val) + (k.n.end.val - k.n.start.val) + 19 ≤ 32768
        then .Ok () else .Err .Length ⦄ := by
  unfold ssh_host.RsaKey.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq k.e
  obtain ⟨l2, hl2, hl2v⟩ := span_len_eq k.n
  simp only [hl1, hl2, bind_ok, lift]
  rw [fits_eq, WP.spec_ok]
  have hmax := usize_max_ge
  simp only [core.num.Usize.saturating_add_val_eq]
  have h19 : (19#usize : Usize).val = 19 := rfl
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Named postcondition of a successful `ssh_host.RsaKey.parse`. -/
structure KeyPostOk (source : Slice U8) (k : ssh_host.RsaKey) (n : Usize) : Prop where
  len_eq : n.val = source.length
  e_in : SpanIn source k.e
  n_in : SpanIn source k.n
  bytes_eq : octs source.val =
    encStr (nm "ssh-rsa") ++ (encStr (spb source.val k.e) ++ encStr (spb source.val k.n))
  e_len_le : (spb source.val k.e).length ≤ 32768
  n_len_le : (spb source.val k.n).length ≤ 32768
  total_le : 19 + (spb source.val k.e).length + (spb source.val k.n).length ≤ 32768
  e_minimal : mpintMinimal (spb source.val k.e) = true
  n_minimal : mpintMinimal (spb source.val k.n) = true
  e_pos : 0 < twosVal (spb source.val k.e)
  n_pos : 0 < twosVal (spb source.val k.n)

/-- Named wire representation of a valid RSA key blob. -/
structure KeyWire (source : Slice U8) (E N : Bytes) : Prop where
  bytes_eq : octs source.val = encStr (nm "ssh-rsa") ++ (encStr E ++ encStr N)
  e_minimal : mpintMinimal E = true
  n_minimal : mpintMinimal N = true
  e_pos : 0 < twosVal E
  n_pos : 0 < twosVal N

/-- What `RsaKey::parse` gives: a whole "ssh-rsa" key blob with a minimal
positive exponent and modulus, no longer than a payload. -/
def KeyParseEffect (source : Slice U8) : core.result.Result (ssh_host.RsaKey × Usize) ssh.Error → Prop
  | .Ok (k, n) => KeyPostOk source k n
  | .Err _ => source.length ≤ 32768 → ¬ ∃ E N, KeyWire source E N

theorem key_parse_spec (source : Slice U8) :
    ssh_host.RsaKey.parse source ⦃ r => KeyParseEffect source r ⦄ := by
  unfold ssh_host.RsaKey.parse
  have hS := len_of source
  have h7 : (nm "ssh-rsa").length = 7 := by decide
  have e0 : (0#usize : Usize).val = 0 := rfl
  apply WP.spec_bind (algorithm_spec source 0#usize)
  intro r h
  rcases r with n1 | e1 <;> simp only [AlgoEffect, e0, List.drop_zero] at h
  · obtain ⟨h1l, hd1⟩ := h
    have hl1 := congrArg List.length hd1
    simp only [List.length_append, encStr_length, h7, List.length_drop] at hl1
    tryok
    apply WP.spec_bind (positive_spec source n1)
    intro r2 h2
    rcases r2 with ⟨ke, n2⟩ | e2 <;> simp only [PosRead] at h2
    · have h2l := h2.in_bounds
      have se := h2.span_in
      have hel := h2.len_le
      have hem := h2.minimal
      have hep := h2.pos
      have hd2 := h2.drop_eq
      have hl2 := congrArg List.length hd2
      simp only [List.length_append, encStr_length, List.length_drop] at hl2
      tryok
      apply WP.spec_bind (positive_spec source n2)
      intro r3 h3
      rcases r3 with ⟨kn, n3⟩ | e3 <;> simp only [PosRead] at h3
      · have h3l := h3.in_bounds
        have sn := h3.span_in
        have hnl := h3.len_le
        have hnm := h3.minimal
        have hnp := h3.pos
        have hd3 := h3.drop_eq
        have hl3 := congrArg List.length hd3
        simp only [List.length_append, encStr_length, List.length_drop] at hl3
        tryok
        have hchain : octs source.val = encStr (nm "ssh-rsa") ++ (encStr (spb source.val ke) ++
            (encStr (spb source.val kn) ++ (octs source.val).drop n3.val)) := by
          conv_lhs => rw [hd1, hd2, hd3]
        have hlen := congrArg List.length hchain
        simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
        have hke := spanIn_length se
        have hkn := spanIn_length sn
        apply WP.spec_bind (rsa_key_fits_spec _)
        intro rf hrf
        rw [hrf, ← hke, ← hkn]
        by_cases hfit : (spb source.val ke).length + (spb source.val kn).length + 19 ≤ 32768
        · rw [ite_pos' hfit]
          tryok
          apply WP.spec_bind (whole_spec source n3)
          intro r4 h4
          rcases r4 with n4 | e4
          · obtain ⟨rfl, hle⟩ := h4
            tryok
            simp only [WP.spec_ok, KeyParseEffect]
            have hnil : (octs source.val).drop n4.val = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil, List.append_nil] at hchain
            exact {
              len_eq := by omega
              e_in := se
              n_in := sn
              bytes_eq := hchain
              e_len_le := hel
              n_len_le := hnl
              total_le := by dsimp only; omega
              e_minimal := hem
              n_minimal := hnm
              e_pos := hep
              n_pos := hnp
            }
          · obtain ⟨-, hlt⟩ := h4
            tryerr
            simp only [KeyParseEffect]
            rintro hsl ⟨E, N, kw⟩
            have hE := kw.bytes_eq
            rw [hchain] at hE
            have hl := congrArg List.length hE
            simp only [List.length_append, encStr_length, h7, List.length_drop] at hl
            obtain ⟨-, hr⟩ := peel_str (by omega) (by omega) (List.append_cancel_left hE)
            obtain ⟨-, hr2⟩ := peel_str (by omega) (by omega) (hr.trans (List.append_nil _).symm)
            have := congrArg List.length hr2
            simp only [List.length_drop, List.length_nil] at this
            omega
        · rw [ite_neg' hfit]
          tryerr
          simp only [KeyParseEffect]
          rintro hsl ⟨E, N, kw⟩
          have := congrArg List.length kw.bytes_eq
          simp only [List.length_append, encStr_length, h7] at this
          omega
      · tryerr
        simp only [KeyParseEffect]
        rintro hsl ⟨E, N, kw⟩
        have hE := kw.bytes_eq
        rw [hd1, hd2] at hE
        have hlen := congrArg List.length hE
        simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
        obtain ⟨-, hr⟩ := peel_str (by omega) (by omega) (List.append_cancel_left hE)
        exact h3 ⟨N, [], {
          drop_eq := by rw [List.append_nil]; exact hr
          len_le := by omega
          minimal := kw.n_minimal
          pos := kw.n_pos
        }⟩
    · tryerr
      simp only [KeyParseEffect]
      rintro hsl ⟨E, N, kw⟩
      have hE := kw.bytes_eq
      rw [hd1] at hE
      have hlen := congrArg List.length hE
      simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
      exact h2 ⟨E, encStr N, {
        drop_eq := List.append_cancel_left hE
        len_le := by omega
        minimal := kw.e_minimal
        pos := kw.e_pos
      }⟩
  · tryerr
    simp only [KeyParseEffect]
    rintro hsl ⟨E, N, kw⟩
    exact h ⟨_, kw.bytes_eq⟩

/-- Named postcondition of a successful `ssh_host.RsaKey.write`. -/
structure KeyWroteOk (k : ssh_host.RsaKey) (input out : Slice U8) (a n : Usize)
    (out' : Slice U8) : Prop where
  frame : Frame out a n out'
  bytes_eq : ((octs out'.val).drop a.val).take (n.val - a.val) =
    encStr (nm "ssh-rsa") ++ (encStr (spb input.val k.e) ++ encStr (spb input.val k.n))
  e_minimal : mpintMinimal (spb input.val k.e) = true
  n_minimal : mpintMinimal (spb input.val k.n) = true
  e_pos : 0 < twosVal (spb input.val k.e)
  n_pos : 0 < twosVal (spb input.val k.n)
  total_le : 19 + (spb input.val k.e).length + (spb input.val k.n).length ≤ 32768

/-- Preconditions sufficient for `ssh_host.RsaKey.write` to succeed. -/
structure KeyWriteReq (k : ssh_host.RsaKey) (input out : Slice U8) (a : Usize) : Prop where
  e_in : SpanIn input k.e
  n_in : SpanIn input k.n
  e_minimal : mpintMinimal (spb input.val k.e) = true
  n_minimal : mpintMinimal (spb input.val k.n) = true
  e_pos : 0 < twosVal (spb input.val k.e)
  n_pos : 0 < twosVal (spb input.val k.n)
  total_le : 19 + (spb input.val k.e).length + (spb input.val k.n).length ≤ 32768
  has_room : a.val + 19 + (spb input.val k.e).length + (spb input.val k.n).length ≤ out.length

/-- What `RsaKey::write` gives. -/
def KeyWrote (k : ssh_host.RsaKey) (input out : Slice U8) (a : Usize)
    (r : core.result.Result Usize ssh.Error) (out' : Slice U8) : Prop :=
  match r with
  | .Ok n => KeyWroteOk k input out a n out'
  | .Err _ => ¬ KeyWriteReq k input out a

theorem key_write_spec (k : ssh_host.RsaKey) (input out : Slice U8) (a : Usize) :
    ssh_host.RsaKey.write k input out a ⦃ r out' => KeyWrote k input out a r out' ⦄ := by
  unfold ssh_host.RsaKey.write
  apply WP.spec_bind (rsa_key_fits_spec k)
  intro rf hrf
  rw [hrf]
  by_cases hfit : (k.e.end.val - k.e.start.val) + (k.n.end.val - k.n.start.val) + 19 ≤ 32768
  · rw [ite_pos' hfit]
    tryok
    apply WP.spec_bind (name_wrote out a)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1
    simp only [uncurry_apply_pair]
    rcases r1 with n1 | e1
    · tryok
      apply WP.spec_bind (put_positive_spec input k.e o1 n1)
      rintro ⟨r2, o2⟩ h2
      simp only [WP.uncurry'_pair] at h2
      simp only [uncurry_apply_pair]
      rcases r2 with n2 | e2
      · obtain ⟨se, w2, hem, hep⟩ := h2
        tryok
        apply WP.spec_mono (put_positive_spec input k.n o2 n2)
        rintro ⟨r3, o3⟩ h3
        simp only [WP.uncurry'_pair] at h3 ⊢
        rcases r3 with n3 | e3
        · obtain ⟨sn, w3, hnm, hnp⟩ := h3
          have W := wrote_trans (wrote_trans h1 w2) w3
          have hle : 19 + (spb input.val k.e).length + (spb input.val k.n).length ≤ 32768 := by
            rw [spanIn_length se, spanIn_length sn]
            omega
          exact {
            frame := frame_of W
            bytes_eq := by rw [wrote_bytes W, List.append_assoc]
            e_minimal := hem
            n_minimal := hnm
            e_pos := hep
            n_pos := hnp
            total_le := hle
          }
        · intro req
          obtain ⟨hn1, -, hol1, -⟩ := h1
          obtain ⟨hn2, -, hol2, -⟩ := w2
          have h7 : (nm "ssh-rsa").length = 7 := by decide
          simp only [encStr_length, h7] at hn1 hn2
          have hr := req.has_room
          exact h3 {
            span_in := req.n_in
            minimal := req.n_minimal
            pos := req.n_pos
            len_le := by rw [spanIn_length req.n_in]; omega
            has_room := by omega
          }
      · tryerr
        simp only [WP.uncurry'_pair, KeyWrote]
        intro req
        obtain ⟨hn1, -, hol1, -⟩ := h1
        have h7 : (nm "ssh-rsa").length = 7 := by decide
        simp only [encStr_length, h7] at hn1
        have hr := req.has_room
        exact h2 {
          span_in := req.e_in
          minimal := req.e_minimal
          pos := req.e_pos
          len_le := by rw [spanIn_length req.e_in]; omega
          has_room := by omega
        }
    · tryerr
      simp only [WP.uncurry'_pair, KeyWrote]
      intro req
      have hr := req.has_room
      exact h1 (by omega)
  · rw [ite_neg' hfit]
    tryerr
    simp only [WP.uncurry'_pair, KeyWrote]
    intro req
    have hle := req.total_le
    rw [spanIn_length req.e_in, spanIn_length req.n_in] at hle
    omega

end SshHostKey
