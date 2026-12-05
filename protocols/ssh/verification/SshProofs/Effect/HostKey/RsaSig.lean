import SshProofs.Effect.HostKey.Same

/-! # Effect lemmas for `RsaSignature.fits`, `RsaSignature.parse`, and `RsaSignature.write` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshHostKey

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters
open SshMessageWriters SshRfcMessages SshRfcWrite SshHostKeyFacts

theorem rsa_sig_fits_spec (s : ssh_host.RsaSignature) :
    ssh_host.RsaSignature.fits s ⦃ r =>
      r = if (s.signature.end.val - s.signature.start.val) + 15 ≤ 32768
        then .Ok () else .Err .Length ⦄ := by
  unfold ssh_host.RsaSignature.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq s.signature
  simp only [hl1, bind_ok, lift]
  rw [fits_eq, WP.spec_ok]
  have hmax := usize_max_ge
  simp only [core.num.Usize.saturating_add_val_eq]
  have h15 : (15#usize : Usize).val = 15 := rfl
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Named postcondition of a successful `ssh_host.RsaSignature.parse`. -/
structure SigPostOk (source : Slice U8) (s : ssh_host.RsaSignature) (n : Usize) : Prop where
  len_eq : n.val = source.length
  sig_in : SpanIn source s.signature
  bytes_eq : octs source.val = encStr (nm "ssh-rsa") ++ encStr (spb source.val s.signature)
  len_le : (spb source.val s.signature).length ≤ 32768
  total_le : 15 + (spb source.val s.signature).length ≤ 32768

/-- What `RsaSignature::parse` gives: a whole "ssh-rsa" signature blob no
longer than a payload. -/
def SigParseEffect (source : Slice U8) :
    core.result.Result (ssh_host.RsaSignature × Usize) ssh.Error → Prop
  | .Ok (s, n) => SigPostOk source s n
  | .Err _ => source.length ≤ 32768 → ¬ ∃ S, octs source.val = encStr (nm "ssh-rsa") ++ encStr S

theorem sig_parse_spec (source : Slice U8) :
    ssh_host.RsaSignature.parse source ⦃ r => SigParseEffect source r ⦄ := by
  unfold ssh_host.RsaSignature.parse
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
    apply WP.spec_bind (field_spec source n1 .Binary)
    intro r2 h2
    rcases r2 with ⟨sp, n2⟩ | e2 <;> simp only [FieldRead] at h2
    · have hs := h2.start_eq
      have he := h2.end_eq
      have h2l := h2.in_bounds
      have hge := h2.ge_start
      have hlen2 : (spb source.val sp).length ≤ 32768 := h2.len_le
      have hd2 := h2.drop_eq
      have spIn : SpanIn source sp := ⟨by rw [hs, he]; exact hge, by rw [he]; exact h2l⟩
      tryok
      have hchain : octs source.val = encStr (nm "ssh-rsa") ++ (encStr (spb source.val sp) ++
          (octs source.val).drop n2.val) := by
        conv_lhs => rw [hd1, hd2]
      have hcl := congrArg List.length hchain
      simp only [List.length_append, encStr_length, h7, List.length_drop] at hcl
      have hsp := spanIn_length spIn
      apply WP.spec_bind (rsa_sig_fits_spec _)
      intro rf hrf
      rw [hrf, ← hsp]
      by_cases hfit : (spb source.val sp).length + 15 ≤ 32768
      · rw [ite_pos' hfit]
        tryok
        apply WP.spec_bind (whole_spec source n2)
        intro r4 h4
        rcases r4 with n4 | e4
        · obtain ⟨rfl, hle⟩ := h4
          tryok
          simp only [WP.spec_ok, SigParseEffect]
          have hnil : (octs source.val).drop n4.val = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil, List.append_nil] at hchain
          exact {
            len_eq := by omega
            sig_in := spIn
            bytes_eq := hchain
            len_le := hlen2
            total_le := by dsimp only; omega
          }
        · obtain ⟨-, hlt⟩ := h4
          tryerr
          simp only [SigParseEffect]
          rintro hsl ⟨S, hE⟩
          rw [hchain] at hE
          have hE' := List.append_cancel_left hE
          have hlen := congrArg List.length hE
          simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
          obtain ⟨-, hr⟩ := peel_str (by omega) (by omega) (hE'.trans (List.append_nil _).symm)
          have := congrArg List.length hr
          simp only [List.length_drop, List.length_nil] at this
          omega
      · rw [ite_neg' hfit]
        tryerr
        simp only [SigParseEffect]
        rintro hsl ⟨S, hE⟩
        rw [hchain] at hE
        have hlen := congrArg List.length hE
        simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
        omega
    · tryerr
      simp only [SigParseEffect]
      rintro hsl ⟨S, hE⟩
      rw [hd1] at hE
      have hlen := congrArg List.length hE
      simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
      refine h2 ⟨S, [], ?_⟩
      exact ⟨by rw [List.append_nil]; exact List.append_cancel_left hE, by simp only [climit]; omega, rfl⟩
  · tryerr
    simp only [SigParseEffect]
    rintro hsl ⟨S, hE⟩
    exact h ⟨_, hE⟩

/-- What `RsaSignature::write` gives. -/
def SigWrote (s : ssh_host.RsaSignature) (input out : Slice U8) (a : Usize)
    (r : core.result.Result Usize ssh.Error) (out' : Slice U8) : Prop :=
  match r with
  | .Ok n => Frame out a n out' ∧
      ((octs out'.val).drop a.val).take (n.val - a.val) =
        encStr (nm "ssh-rsa") ++ encStr (spb input.val s.signature) ∧
      15 + (spb input.val s.signature).length ≤ 32768
  | .Err _ => ¬ (SpanIn input s.signature ∧ 15 + (spb input.val s.signature).length ≤ 32768 ∧
      a.val + 15 + (spb input.val s.signature).length ≤ out.length)

theorem sig_write_spec (s : ssh_host.RsaSignature) (input out : Slice U8) (a : Usize) :
    ssh_host.RsaSignature.write s input out a ⦃ r out' => SigWrote s input out a r out' ⦄ := by
  unfold ssh_host.RsaSignature.write
  apply WP.spec_bind (rsa_sig_fits_spec s)
  intro rf hrf
  rw [hrf]
  by_cases hfit : (s.signature.end.val - s.signature.start.val) + 15 ≤ 32768
  · rw [ite_pos' hfit]
    tryok
    apply WP.spec_bind (name_wrote out a)
    rintro ⟨r1, o1⟩ h1
    simp only [WP.uncurry'_pair] at h1
    simp only [uncurry_apply_pair]
    rcases r1 with n1 | e1
    · tryok
      apply WP.spec_mono (put_field_spec input s.signature o1 n1 .Binary)
      rintro ⟨r2, o2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      rcases r2 with n2 | e2
      · have sp1 : SpanIn input s.signature := ⟨h2.span_ordered, h2.span_in_bounds⟩
        have W := wrote_trans h1 h2.wrote
        refine ⟨frame_of W, wrote_bytes W, ?_⟩
        rw [spanIn_length sp1]
        omega
      · rintro ⟨sp, hl, hr⟩
        obtain ⟨hn1, -, hol1, -⟩ := h1
        have h7 : (nm "ssh-rsa").length = 7 := by decide
        simp only [encStr_length, h7] at hn1
        exact h2 {
          span_ordered := sp.1
          span_in_bounds := sp.2
          len_le := by simp only [climit]; omega
          rule_ok := rfl
          has_room := by omega
        }
    · tryerr
      simp only [WP.uncurry'_pair, SigWrote]
      rintro ⟨-, -, hr⟩
      exact h1 (by omega)
  · rw [ite_neg' hfit]
    tryerr
    simp only [WP.uncurry'_pair, SigWrote]
    rintro ⟨sp, hle, -⟩
    rw [spanIn_length sp] at hle
    omega

end SshHostKey
