import SshProofs.Lemmas.RfcWrite
import SshProofs.Lemmas.HostKeyFacts

/-! # RSA host keys and signatures against the RFC spec

`ssh_host::RsaKey` and `ssh_host::RsaSignature`
(`protocols/ssh/src/ssh/transport/host.rs`, the "ssh-rsa" formats of RFC
4253 section 6.6) against `decodeHostKey`, `PublicKeyBlobOk`,
`decodeSignature`, `encSignature` and `signatureFormatMatches` of the RFC
spec (`rfc/ssh`). A blob the parser reads is a whole blob of that format;
a blob it refuses is not one, is longer than a payload, or (for a key) has
an exponent or modulus that is not positive. The writers write the blob of
their fields. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshHostKey

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters
open SshMessageWriters SshRfcMessages SshRfcWrite SshHostKeyFacts

/-! ## Octet helpers over the translation -/

theorem octs_inj : ∀ {a b : List U8}, octs a = octs b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [octs] at h
  | _ :: _, [], h => by simp [octs] at h
  | x :: xs, y :: ys, h => by
    simp only [octs, List.map_cons, List.cons.injEq] at h
    obtain ⟨hxy, hr⟩ := h
    exact congrArg₂ List.cons ((SshCodec.oct_eq_iff x y).mp hxy) (octs_inj (by simpa [octs] using hr))

theorem rsa_name : octs ssh_host.SSH_RSA.val = nm "ssh-rsa" := by
  unfold ssh_host.SSH_RSA
  decide

theorem same_loop_false (a b : Slice U8) (i : Usize) : ssh.same_loop a b false i = ok false := by
  rw [ssh.same_loop]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem same_loop_spec (a b : Slice U8) (hl : a.length = b.length) (k : Nat) :
    ∀ (i : Usize), i.val ≤ a.length → a.length - i.val = k →
      ssh.same_loop a b true i ⦃ r => r = decide (a.val.drop i.val = b.val.drop i.val) ⦄ := by
  have hal : a.val.length = a.length := rfl
  have hbl : b.val.length = b.length := rfl
  induction k with
  | zero =>
    intro i hi hk
    rw [ssh.same_loop]
    have hnot : ¬ i < Slice.len a := by scalar_tac
    simp only [hnot, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    rw [ssh.same_loop]
    have hlt : i < Slice.len a := by scalar_tac
    have hia : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    simp only [hlt, decide_true, Bool.and_self, ↓reduceIte]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨i1, hi1⟩
    rw [← List.getElem_cons_drop hia, ← List.getElem_cons_drop hib, ← hx, ← hy]
    by_cases hxy : x = y
    · simp only [hxy, decide_true]
      apply WP.spec_mono (ih i1 (by scalar_tac) (by scalar_tac))
      intro r hr
      rw [hr, show i1.val = i.val + 1 by scalar_tac]
      simp
    · simp only [hxy, decide_false, same_loop_false, WP.spec_ok]
      simp [hxy]

theorem same_spec (a b : Slice U8) : ssh.same a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold ssh.same
  by_cases hl : a.length = b.length
  · have he : Slice.len a = Slice.len b := by scalar_tac
    simp only [he, decide_true]
    apply WP.spec_mono (same_loop_spec a b hl _ 0#usize (by simp) rfl)
    intro r hr
    rw [hr]
    simp
  · have he : ¬ Slice.len a = Slice.len b := by scalar_tac
    simp only [he, decide_false, same_loop_false, WP.spec_ok]
    symm
    rw [decide_eq_false_iff_not]
    intro h
    exact hl (by simp only [Slice.length, h])

/-! ## The readers -/

/-- What `algorithm` reads at `a`: the string "ssh-rsa". -/
def AlgoRead (source : Slice U8) (a : Usize) : core.result.Result Usize ssh.Error → Prop
  | .Ok n => n.val ≤ source.length ∧
      (octs source.val).drop a.val = encStr (nm "ssh-rsa") ++ (octs source.val).drop n.val
  | .Err _ => ¬ ∃ rest, (octs source.val).drop a.val = encStr (nm "ssh-rsa") ++ rest

theorem algorithm_spec (source : Slice U8) (a : Usize) :
    ssh_host.algorithm source a ⦃ r => AlgoRead source a r ⦄ := by
  unfold ssh_host.algorithm
  have h7 : (nm "ssh-rsa").length = 7 := by decide
  apply WP.spec_bind (field_spec source a .Binary)
  intro r h
  rcases r with ⟨sp, n⟩ | e <;> simp only [FieldRead] at h
  · obtain ⟨hs, he, hnl, hge, hlen, -, hd⟩ := h
    simp only [climit] at hlen
    tryok
    apply WP.spec_bind (part_spec source sp)
    intro r2 h2
    rcases r2 with d | e2 <;> simp only at h2
    · obtain ⟨-, -, hdv⟩ := h2
      tryok
      have hspb : octs d.val = spb source.val sp := by rw [hdv]; rfl
      apply WP.spec_bind (same_spec d ssh_host.SSH_RSA)
      intro b hb
      subst hb
      by_cases hq : d.val = ssh_host.SSH_RSA.val
      · simp only [hq, decide_true, ↓reduceIte, WP.spec_ok, AlgoRead]
        refine ⟨hnl, ?_⟩
        rw [hd, ← hspb, hq, rsa_name]
      · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AlgoRead]
        rintro ⟨rest, hr⟩
        rw [hd] at hr
        obtain ⟨hx, -⟩ := peel_str (by omega) (by omega) hr
        apply hq
        apply octs_inj
        rw [hspb, hx, rsa_name]
    · exfalso
      obtain ⟨-, hbad⟩ := h2
      exact hbad ⟨by scalar_tac, by rw [he]; exact hnl⟩
  · tryerr
    simp only [AlgoRead]
    rintro ⟨rest, hr⟩
    exact h ⟨nm "ssh-rsa", rest, hr, by simp only [climit]; omega, rfl⟩

theorem check_positive_spec (data : Slice U8) :
    ssh.check_positive data ⦃ r => r = if mpintMinimal (octs data.val) = true ∧
      0 < twosVal (octs data.val) then .Ok () else .Err .Mpint ⦄ := by
  unfold ssh.check_positive
  apply WP.spec_bind (check_mpint_spec data)
  intro r hr
  subst hr
  by_cases hm : mpintMinimal (octs data.val) = true
  · have key := twos_pos _ hm
    simp only [hm, ↓reduceIte, true_and]
    step as ⟨b, hb⟩
    by_cases he : b = true
    · subst he
      simp only [↓reduceIte, WP.spec_ok]
      have h0 : data.val = [] := by
        have : data.length = 0 := by scalar_tac
        exact List.eq_nil_of_length_eq_zero this
      rw [ite_neg']
      intro hp
      obtain ⟨x, r, hx, -⟩ := key.mp hp
      rw [h0] at hx
      simp [octs] at hx
    · have hne : 0 < data.length := by
        have : b = false := by simpa using he
        subst this
        scalar_tac
      simp only [he, Bool.false_eq_true, ↓reduceIte]
      step as ⟨x, hx⟩
      obtain ⟨x0, rest, h0⟩ : ∃ x0 rest, data.val = x0 :: rest := by
        match h : data.val, hne with
        | x0 :: rest, _ => exact ⟨x0, rest, rfl⟩
        | [], h' => simp [Slice.length, h] at h'
      have e0 : x = x0 := by simp [hx, h0]
      subst e0
      have key2 : (∃ b r, octs data.val = b :: r ∧ b < 128) ↔ ¬ x ≥ 128#u8 := by
        rw [h0]
        simp only [octs, List.map_cons, List.cons.injEq]
        constructor
        · rintro ⟨b, r, ⟨rfl, -⟩, hb⟩
          rw [show (128 : UInt8) = oct 128#u8 from rfl, oct_lt_oct] at hb
          scalar_tac
        · intro h
          refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
          rw [show (128 : UInt8) = oct 128#u8 from rfl, oct_lt_oct]
          scalar_tac
      split
      · rename_i hge
        simp only [WP.spec_ok]
        rw [ite_neg' (fun h => key2.mp (key.mp h) hge)]
      · rename_i hge
        simp only [WP.spec_ok]
        rw [ite_pos' (key.mpr (key2.mpr hge))]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, false_and, WP.spec_ok]

/-- What `positive` reads at `a`: a minimal positive mpint. -/
def PosRead (source : Slice U8) (a : Usize) :
    core.result.Result (fictionet_codec.parse.Span × Usize) ssh.Error → Prop
  | .Ok (sp, n) => n.val ≤ source.length ∧ SpanIn source sp ∧ (spb source.val sp).length ≤ 32768 ∧
      mpintMinimal (spb source.val sp) = true ∧ 0 < twosVal (spb source.val sp) ∧
      (octs source.val).drop a.val = encStr (spb source.val sp) ++ (octs source.val).drop n.val
  | .Err _ => ¬ ∃ x rest, (octs source.val).drop a.val = encStr x ++ rest ∧ x.length ≤ 32768 ∧
      mpintMinimal x = true ∧ 0 < twosVal x

theorem positive_spec (source : Slice U8) (a : Usize) :
    ssh_host.positive source a ⦃ r => PosRead source a r ⦄ := by
  unfold ssh_host.positive
  apply WP.spec_bind (field_spec source a .Mpint)
  intro r h
  rcases r with ⟨sp, n⟩ | e <;> simp only [FieldRead] at h
  · obtain ⟨hs, he, hnl, hge, hlen, hc, hd⟩ := h
    simp only [climit] at hlen
    simp only [contentRule] at hc
    tryok
    apply WP.spec_bind (part_spec source sp)
    intro r2 h2
    rcases r2 with d | e2 <;> simp only at h2
    · obtain ⟨-, -, hdv⟩ := h2
      tryok
      have hspb : octs d.val = spb source.val sp := by rw [hdv]; rfl
      apply WP.spec_bind (check_positive_spec d)
      intro r3 hr3
      subst hr3
      rw [hspb]
      by_cases hp : 0 < twosVal (spb source.val sp)
      · rw [ite_pos' ⟨hc, hp⟩]
        tryok
        simp only [WP.spec_ok, PosRead]
        exact ⟨hnl, ⟨by rw [hs, he]; exact hge, by rw [he]; exact hnl⟩, hlen, hc, hp, hd⟩
      · rw [ite_neg' (fun h => hp h.2)]
        tryerr
        simp only [PosRead]
        rintro ⟨x, rest, hx, hxl, -, hxp⟩
        rw [hd] at hx
        obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) hx
        exact hp hxp
    · exfalso
      obtain ⟨-, hbad⟩ := h2
      exact hbad ⟨by scalar_tac, by rw [he]; exact hnl⟩
  · tryerr
    simp only [PosRead]
    rintro ⟨x, rest, hx, hxl, hxm, -⟩
    exact h ⟨x, rest, hx, by simp only [climit]; omega, hxm⟩

/-- What `RsaKey::parse` gives: a whole "ssh-rsa" key blob with a minimal
positive exponent and modulus, no longer than a payload. -/
def KeyPost (source : Slice U8) : core.result.Result (ssh_host.RsaKey × Usize) ssh.Error → Prop
  | .Ok (k, n) => n.val = source.length ∧
      octs source.val = encStr (nm "ssh-rsa") ++ (encStr (spb source.val k.e) ++ encStr (spb source.val k.n)) ∧
      (spb source.val k.e).length ≤ 32768 ∧ (spb source.val k.n).length ≤ 32768 ∧
      mpintMinimal (spb source.val k.e) = true ∧ mpintMinimal (spb source.val k.n) = true ∧
      0 < twosVal (spb source.val k.e) ∧ 0 < twosVal (spb source.val k.n)
  | .Err _ => source.length ≤ 32768 → ¬ ∃ E N,
      octs source.val = encStr (nm "ssh-rsa") ++ (encStr E ++ encStr N) ∧
      mpintMinimal E = true ∧ mpintMinimal N = true ∧ 0 < twosVal E ∧ 0 < twosVal N

theorem key_parse_spec (source : Slice U8) :
    ssh_host.RsaKey.parse source ⦃ r => KeyPost source r ⦄ := by
  unfold ssh_host.RsaKey.parse
  have hS := len_of source
  have h7 : (nm "ssh-rsa").length = 7 := by decide
  have e0 : (0#usize : Usize).val = 0 := rfl
  apply WP.spec_bind (algorithm_spec source 0#usize)
  intro r h
  rcases r with n1 | e1 <;> simp only [AlgoRead, e0, List.drop_zero] at h
  · obtain ⟨h1l, hd1⟩ := h
    have hl1 := congrArg List.length hd1
    simp only [List.length_append, encStr_length, h7, List.length_drop] at hl1
    tryok
    apply WP.spec_bind (positive_spec source n1)
    intro r2 h2
    rcases r2 with ⟨ke, n2⟩ | e2 <;> simp only [PosRead] at h2
    · obtain ⟨h2l, se, hel, hem, hep, hd2⟩ := h2
      have hl2 := congrArg List.length hd2
      simp only [List.length_append, encStr_length, List.length_drop] at hl2
      tryok
      apply WP.spec_bind (positive_spec source n2)
      intro r3 h3
      rcases r3 with ⟨kn, n3⟩ | e3 <;> simp only [PosRead] at h3
      · obtain ⟨h3l, sn, hnl, hnm, hnp, hd3⟩ := h3
        have hl3 := congrArg List.length hd3
        simp only [List.length_append, encStr_length, List.length_drop] at hl3
        tryok
        have hchain : octs source.val = encStr (nm "ssh-rsa") ++ (encStr (spb source.val ke) ++
            (encStr (spb source.val kn) ++ (octs source.val).drop n3.val)) := by
          conv_lhs => rw [hd1, hd2, hd3]
        have hlen := congrArg List.length hchain
        simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
        unfold ssh_host.RsaKey.fits
        obtain ⟨l1, hl1, hl1v⟩ := span_len_eq ke
        obtain ⟨l2, hl2, hl2v⟩ := span_len_eq kn
        simp only [hl1, hl2, bind_ok, lift]
        rw [fits_eq]
        have hmax := usize_max_ge
        have hke : (spb source.val ke).length = l1.val := by rw [hl1v, spanIn_length se]
        have hkn : (spb source.val kn).length = l2.val := by rw [hl2v, spanIn_length sn]
        have hsat : (core.num.Usize.saturating_add (core.num.Usize.saturating_add l1 l2) 19#usize).val =
            l1.val + l2.val + 19 := by
          rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq]
          have : (19#usize : Usize).val = 19 := rfl
          omega
        by_cases hfit : l1.val + l2.val + 19 ≤ 32768
        · rw [ite_pos' (by rw [hsat]; exact hfit), bind_ok]
          tryok
          apply WP.spec_bind (whole_spec source n3)
          intro r4 h4
          rcases r4 with n4 | e4
          · obtain ⟨rfl, hle⟩ := h4
            tryok
            simp only [WP.spec_ok, KeyPost]
            have hnil : (octs source.val).drop n4.val = [] := List.drop_eq_nil_of_le (by omega)
            rw [hnil, List.append_nil] at hchain
            exact ⟨by omega, hchain, hel, hnl, hem, hnm, hep, hnp⟩
          · obtain ⟨-, hlt⟩ := h4
            tryerr
            simp only [KeyPost]
            rintro hsl ⟨E, N, hE, -, -, -, -⟩
            rw [hchain] at hE
            have hl := congrArg List.length hE
            simp only [List.length_append, encStr_length, h7, List.length_drop] at hl
            obtain ⟨-, hr⟩ := peel_str (by omega) (by omega) (List.append_cancel_left hE)
            obtain ⟨-, hr2⟩ := peel_str (by omega) (by omega) (hr.trans (List.append_nil _).symm)
            have := congrArg List.length hr2
            simp only [List.length_drop, List.length_nil] at this
            omega
        · rw [ite_neg' (by rw [hsat]; exact hfit), bind_ok]
          tryerr
          simp only [KeyPost]
          rintro hsl ⟨E, N, hE, -, -, -, -⟩
          have := congrArg List.length hE
          simp only [List.length_append, encStr_length, h7] at this
          omega
      · tryerr
        simp only [KeyPost]
        rintro hsl ⟨E, N, hE, hEm, hNm, hEp, hNp⟩
        rw [hd1, hd2] at hE
        have hlen := congrArg List.length hE
        simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
        obtain ⟨-, hr⟩ := peel_str (by omega) (by omega) (List.append_cancel_left hE)
        exact h3 ⟨N, [], by rw [List.append_nil]; exact hr, by omega, hNm, hNp⟩
    · tryerr
      simp only [KeyPost]
      rintro hsl ⟨E, N, hE, hEm, hNm, hEp, hNp⟩
      rw [hd1] at hE
      have hlen := congrArg List.length hE
      simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
      exact h2 ⟨E, encStr N, (List.append_cancel_left hE), by omega, hEm, hEp⟩
  · tryerr
    simp only [KeyPost]
    rintro hsl ⟨E, N, hE, -⟩
    exact h ⟨_, hE⟩

/-- What `RsaSignature::parse` gives: a whole "ssh-rsa" signature blob no
longer than a payload. -/
def SigPost (source : Slice U8) :
    core.result.Result (ssh_host.RsaSignature × Usize) ssh.Error → Prop
  | .Ok (s, n) => n.val = source.length ∧
      octs source.val = encStr (nm "ssh-rsa") ++ encStr (spb source.val s.signature) ∧
      (spb source.val s.signature).length ≤ 32768
  | .Err _ => source.length ≤ 32768 → ¬ ∃ S, octs source.val = encStr (nm "ssh-rsa") ++ encStr S

theorem sig_parse_spec (source : Slice U8) :
    ssh_host.RsaSignature.parse source ⦃ r => SigPost source r ⦄ := by
  unfold ssh_host.RsaSignature.parse
  have hS := len_of source
  have h7 : (nm "ssh-rsa").length = 7 := by decide
  have e0 : (0#usize : Usize).val = 0 := rfl
  apply WP.spec_bind (algorithm_spec source 0#usize)
  intro r h
  rcases r with n1 | e1 <;> simp only [AlgoRead, e0, List.drop_zero] at h
  · obtain ⟨h1l, hd1⟩ := h
    have hl1 := congrArg List.length hd1
    simp only [List.length_append, encStr_length, h7, List.length_drop] at hl1
    tryok
    apply WP.spec_bind (field_spec source n1 .Binary)
    intro r2 h2
    rcases r2 with ⟨sp, n2⟩ | e2 <;> simp only [FieldRead] at h2
    · obtain ⟨hs, he, h2l, hge, hlen2, -, hd2⟩ := h2
      simp only [climit] at hlen2
      tryok
      have hchain : octs source.val = encStr (nm "ssh-rsa") ++ (encStr (spb source.val sp) ++
          (octs source.val).drop n2.val) := by
        conv_lhs => rw [hd1, hd2]
      have hcl := congrArg List.length hchain
      simp only [List.length_append, encStr_length, h7, List.length_drop] at hcl
      unfold ssh_host.RsaSignature.fits
      obtain ⟨l1, hl1, hl1v⟩ := span_len_eq sp
      simp only [hl1, bind_ok, lift]
      rw [fits_eq]
      have hmax := usize_max_ge
      have hsp : (spb source.val sp).length = l1.val := by
        rw [hl1v, spanIn_length ⟨by rw [hs, he]; exact hge, by rw [he]; exact h2l⟩]
      have hsat : (core.num.Usize.saturating_add l1 15#usize).val = l1.val + 15 := by
        rw [core.num.Usize.saturating_add_val_eq]
        have : (15#usize : Usize).val = 15 := rfl
        omega
      by_cases hfit : l1.val + 15 ≤ 32768
      · rw [ite_pos' (by rw [hsat]; exact hfit), bind_ok]
        tryok
        apply WP.spec_bind (whole_spec source n2)
        intro r4 h4
        rcases r4 with n4 | e4
        · obtain ⟨rfl, hle⟩ := h4
          tryok
          simp only [WP.spec_ok, SigPost]
          have hnil : (octs source.val).drop n4.val = [] := List.drop_eq_nil_of_le (by omega)
          rw [hnil, List.append_nil] at hchain
          exact ⟨by omega, hchain, hlen2⟩
        · obtain ⟨-, hlt⟩ := h4
          tryerr
          simp only [SigPost]
          rintro hsl ⟨S, hE⟩
          rw [hchain] at hE
          have hE' := List.append_cancel_left hE
          have hlen := congrArg List.length hE
          simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
          obtain ⟨-, hr⟩ := peel_str (by omega) (by omega) (hE'.trans (List.append_nil _).symm)
          have := congrArg List.length hr
          simp only [List.length_drop, List.length_nil] at this
          omega
      · rw [ite_neg' (by rw [hsat]; exact hfit), bind_ok]
        tryerr
        simp only [SigPost]
        rintro hsl ⟨S, hE⟩
        rw [hchain] at hE
        have hlen := congrArg List.length hE
        simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
        omega
    · tryerr
      simp only [SigPost]
      rintro hsl ⟨S, hE⟩
      rw [hd1] at hE
      have hlen := congrArg List.length hE
      simp only [List.length_append, encStr_length, h7, List.length_drop] at hlen
      exact h2 ⟨S, [], by rw [List.append_nil]; exact List.append_cancel_left hE, by simp only [climit]; omega, rfl⟩
  · tryerr
    simp only [SigPost]
    rintro hsl ⟨S, hE⟩
    exact h ⟨_, hE⟩

/-! ## The writers -/

/-- What `put_positive` writes: a minimal positive mpint a span of `input`
covers. -/
def PutPos (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input sp ∧ Wrote out a (encStr (spb input.val sp)) n out' ∧
      mpintMinimal (spb input.val sp) = true ∧ 0 < twosVal (spb input.val sp)
  | .Err _, _ => ¬ (SpanIn input sp ∧ mpintMinimal (spb input.val sp) = true ∧
      0 < twosVal (spb input.val sp) ∧ (spb input.val sp).length ≤ 32768 ∧
      a.val + 4 + (spb input.val sp).length ≤ out.length)

theorem put_positive_spec (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) :
    ssh_host.put_positive input sp out a ⦃ r out' => PutPos input sp out a r out' ⦄ := by
  unfold ssh_host.put_positive
  apply WP.spec_bind (part_spec input sp)
  intro r h
  rcases r with d | e <;> simp only at h
  · obtain ⟨h1, h2, hd⟩ := h
    tryok
    have hspb : octs d.val = spb input.val sp := by rw [hd]; rfl
    apply WP.spec_bind (check_positive_spec d)
    intro r3 hr3
    subst hr3
    rw [hspb]
    by_cases hp : mpintMinimal (spb input.val sp) = true ∧ 0 < twosVal (spb input.val sp)
    · rw [ite_pos' hp]
      tryok
      apply WP.spec_mono (put_string_spec out a d .Mpint)
      rintro ⟨r4, out4⟩ h4
      simp only [WP.uncurry'_pair] at h4 ⊢
      rw [hspb] at h4
      rcases r4 with n4 | e4
      · obtain ⟨hw, -, -⟩ := h4
        exact ⟨⟨h1, h2⟩, hw, hp.1, hp.2⟩
      · rintro ⟨-, hm, -, hl, hr⟩
        exact h4 ⟨by simp only [climit]; exact hl, by simp only [contentRule]; exact hm, hr⟩
    · rw [ite_neg' hp]
      tryerr
      simp only [WP.uncurry'_pair, PutPos]
      rintro ⟨-, hm, hpos, -⟩
      exact hp ⟨hm, hpos⟩
  · obtain ⟨-, hbad⟩ := h
    tryerr
    simp only [WP.uncurry'_pair, PutPos]
    rintro ⟨⟨h1, h2⟩, -⟩
    exact hbad ⟨h1, h2⟩

theorem name_wrote (out : Slice U8) (a : Usize) :
    ssh.put_string out a ssh_host.SSH_RSA .Binary ⦃ r out' => match r with
      | .Ok n => Wrote out a (encStr (nm "ssh-rsa")) n out'
      | .Err _ => ¬ (a.val + 11 ≤ out.length) ⦄ := by
  apply WP.spec_mono (put_string_spec out a ssh_host.SSH_RSA .Binary)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rw [rsa_name] at h
  have h7 : (nm "ssh-rsa").length = 7 := by decide
  rcases r with n | e
  · exact h.1
  · intro hr
    exact h ⟨by simp only [climit, h7]; omega, rfl, by rw [h7]; omega⟩

/-- What `RsaKey::write` gives. -/
def KeyWrote (k : ssh_host.RsaKey) (input out : Slice U8) (a : Usize)
    (r : core.result.Result Usize ssh.Error) (out' : Slice U8) : Prop :=
  match r with
  | .Ok n => Frame out a n out' ∧
      ((octs out'.val).drop a.val).take (n.val - a.val) =
        encStr (nm "ssh-rsa") ++ (encStr (spb input.val k.e) ++ encStr (spb input.val k.n)) ∧
      mpintMinimal (spb input.val k.e) = true ∧ mpintMinimal (spb input.val k.n) = true ∧
      0 < twosVal (spb input.val k.e) ∧ 0 < twosVal (spb input.val k.n) ∧
      19 + (spb input.val k.e).length + (spb input.val k.n).length ≤ 32768
  | .Err _ => ¬ (SpanIn input k.e ∧ SpanIn input k.n ∧
      mpintMinimal (spb input.val k.e) = true ∧ mpintMinimal (spb input.val k.n) = true ∧
      0 < twosVal (spb input.val k.e) ∧ 0 < twosVal (spb input.val k.n) ∧
      19 + (spb input.val k.e).length + (spb input.val k.n).length ≤ 32768 ∧
      a.val + 19 + (spb input.val k.e).length + (spb input.val k.n).length ≤ out.length)

theorem key_write_spec (k : ssh_host.RsaKey) (input out : Slice U8) (a : Usize) :
    ssh_host.RsaKey.write k input out a ⦃ r out' => KeyWrote k input out a r out' ⦄ := by
  unfold ssh_host.RsaKey.write ssh_host.RsaKey.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq k.e
  obtain ⟨l2, hl2, hl2v⟩ := span_len_eq k.n
  simp only [hl1, hl2, bind_ok, lift]
  rw [fits_eq]
  have hmax := usize_max_ge
  have hsat : (core.num.Usize.saturating_add (core.num.Usize.saturating_add l1 l2) 19#usize).val ≤ 32768 ↔
      l1.val + l2.val + 19 ≤ 32768 := by
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq]
    have : (19#usize : Usize).val = 19 := rfl
    omega
  by_cases hfit : l1.val + l2.val + 19 ≤ 32768
  · rw [ite_pos' (hsat.mpr hfit), bind_ok]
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
          refine ⟨frame_of W, ?_, hem, hnm, hep, hnp, hle⟩
          rw [wrote_bytes W, List.append_assoc]
        · rintro ⟨se', sn, -, hnm, -, hnp, -, hr⟩
          obtain ⟨hn1, -, hol1, -⟩ := h1
          obtain ⟨hn2, -, hol2, -⟩ := w2
          have h7 : (nm "ssh-rsa").length = 7 := by decide
          simp only [encStr_length, h7] at hn1 hn2
          exact h3 ⟨sn, hnm, hnp, by rw [spanIn_length sn]; omega, by omega⟩
      · tryerr
        simp only [WP.uncurry'_pair, KeyWrote]
        rintro ⟨se, sn, hem, -, hep, -, -, hr⟩
        obtain ⟨hn1, -, hol1, -⟩ := h1
        have h7 : (nm "ssh-rsa").length = 7 := by decide
        simp only [encStr_length, h7] at hn1
        exact h2 ⟨se, hem, hep, by rw [spanIn_length se]; omega, by omega⟩
    · tryerr
      simp only [WP.uncurry'_pair, KeyWrote]
      rintro ⟨-, -, -, -, -, -, -, hr⟩
      exact h1 (by omega)
  · rw [ite_neg' (fun h => hfit (hsat.mp h)), bind_ok]
    tryerr
    simp only [WP.uncurry'_pair, KeyWrote]
    rintro ⟨se, sn, -, -, -, -, hle, -⟩
    rw [spanIn_length se, spanIn_length sn] at hle
    omega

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
  unfold ssh_host.RsaSignature.write ssh_host.RsaSignature.fits
  obtain ⟨l1, hl1, hl1v⟩ := span_len_eq s.signature
  simp only [hl1, bind_ok, lift]
  rw [fits_eq]
  have hmax := usize_max_ge
  have hsat : (core.num.Usize.saturating_add l1 15#usize).val ≤ 32768 ↔ l1.val + 15 ≤ 32768 := by
    rw [core.num.Usize.saturating_add_val_eq]
    have : (15#usize : Usize).val = 15 := rfl
    omega
  by_cases hfit : l1.val + 15 ≤ 32768
  · rw [ite_pos' (hsat.mpr hfit), bind_ok]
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
      · obtain ⟨s1, s2, w2, -, -⟩ := h2
        have W := wrote_trans h1 w2
        refine ⟨frame_of W, wrote_bytes W, ?_⟩
        rw [spanIn_length ⟨s1, s2⟩]
        omega
      · rintro ⟨sp, hl, hr⟩
        obtain ⟨hn1, -, hol1, -⟩ := h1
        have h7 : (nm "ssh-rsa").length = 7 := by decide
        simp only [encStr_length, h7] at hn1
        exact h2 ⟨sp.1, sp.2, by simp only [climit]; omega, rfl, by omega⟩
    · tryerr
      simp only [WP.uncurry'_pair, SigWrote]
      rintro ⟨-, -, hr⟩
      exact h1 (by omega)
  · rw [ite_neg' (fun h => hfit (hsat.mp h)), bind_ok]
    tryerr
    simp only [WP.uncurry'_pair, SigWrote]
    rintro ⟨sp, hle, -⟩
    rw [spanIn_length sp] at hle
    omega

/-! ## The top theorems -/

/-- `RsaKey::parse` against RFC 4253 section 6.6: a blob it reads is, as a
whole, the "ssh-rsa" key `decodeHostKey` reads, with a positive exponent
and modulus; a blob of at most 32768 octets it refuses is no "ssh-rsa" key
with a positive exponent and modulus. -/
theorem rsa_key_parse_rfc (source : Slice U8) :
    ssh_host.RsaKey.parse source ⦃ r => match r with
      | .Ok (k, n) => n.val = source.length ∧
          Ssh.decodeHostKey (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
            .ok (some (.rsa (Ssh.twosVal ((source.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (Ssh.twosVal ((source.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv))))) ∧
          0 < Ssh.twosVal ((source.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          0 < Ssh.twosVal ((source.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv))
      | .Err _ => source.length ≤ 32768 → ∀ e n,
          Ssh.decodeHostKey (source.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok (some (.rsa e n)) →
            ¬ (0 < e ∧ 0 < n) ⦄ := by
  apply WP.spec_mono (key_parse_spec source)
  intro r h
  rcases r with ⟨k, n⟩ | e
  · obtain ⟨hn, hS, hel, hnl, hem, hnm, hep, hnp⟩ := h
    refine ⟨hn, ?_, hep, hnp⟩
    show decodeHostKey (octs source.val) = _
    rw [hS, encStr_minimal _ hem, encStr_minimal _ hnm]
    apply dec_rsa
    · rw [← mpint_unique _ _ ⟨hem, rfl⟩]; omega
    · rw [← mpint_unique _ _ ⟨hnm, rfl⟩]; omega
  · intro hl e n hd hpos
    obtain ⟨hS, he, hn⟩ := inv_rsa _ _ _ hd
    obtain ⟨hme, hve⟩ := mpintBytes_rep e
    obtain ⟨hmn, hvn⟩ := mpintBytes_rep n
    apply h hl
    refine ⟨mpintBytes e, mpintBytes n, hS, hme, hmn, by rw [hve]; exact hpos.1, by rw [hvn]; exact hpos.2⟩

/-- `RsaKey::write` against RFC 4253 section 6.6: when it succeeds it
changed only the bytes from `a` to `n` of `out`, and those bytes are the
"ssh-rsa" key blob of the exponent and modulus its spans give, positive
integers, which `decodeHostKey` reads back and which `PublicKeyBlobOk`
allows for every RSA public key algorithm. When it fails, a span is outside
`input`, an integer is not minimal and positive, the key is longer than a
payload, or it does not fit in `out`. -/
theorem rsa_key_write_rfc (k : ssh_host.RsaKey) (input out : Slice U8) (a : Usize) :
    ssh_host.RsaKey.write k input out a ⦃ r out' => match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
          ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) =
            Ssh.encStr (Ssh.nm "ssh-rsa") ++ (Ssh.encMpint (Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv))) ++
              Ssh.encMpint (Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)))) ∧
          Ssh.decodeHostKey (((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val)) =
            .ok (some (.rsa (Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv))))) ∧
          0 < Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          0 < Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          ∀ alg ∈ [Ssh.nm "ssh-rsa", Ssh.nm "rsa-sha2-256", Ssh.nm "rsa-sha2-512"],
            Ssh.PublicKeyBlobOk alg (((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val))
      | .Err _ => ¬ ((k.e.start.val ≤ k.e.end.val ∧ k.e.end.val ≤ input.length) ∧
          (k.n.start.val ≤ k.n.end.val ∧ k.n.end.val ≤ input.length) ∧
          Ssh.mpintMinimal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
          Ssh.mpintMinimal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
          0 < Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          0 < Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          19 + ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)).length +
            ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
          a.val + 19 + ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)).length +
            ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ out.length) ⦄ := by
  apply WP.spec_mono (key_write_spec k input out a)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · obtain ⟨hf, hb, hem, hnm, hep, hnp, hle⟩ := h
    have hb' : ((octs out'.val).drop a.val).take (n.val - a.val) = encStr (nm "ssh-rsa") ++
        (encMpint (twosVal (spb input.val k.e)) ++ encMpint (twosVal (spb input.val k.n))) := by
      rw [hb, encStr_minimal _ hem, encStr_minimal _ hnm]
    have hd : decodeHostKey (((octs out'.val).drop a.val).take (n.val - a.val)) =
        .ok (some (.rsa (twosVal (spb input.val k.e)) (twosVal (spb input.val k.n)))) := by
      rw [hb']
      apply dec_rsa
      · rw [← mpint_unique _ _ ⟨hem, rfl⟩]; omega
      · rw [← mpint_unique _ _ ⟨hnm, rfl⟩]; omega
    refine ⟨hf, hb', hd, hep, hnp, ?_⟩
    intro alg halg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at halg
    have hdss1 : ¬ nm "ssh-rsa" = nm "ssh-dss" := by decide
    have hdss2 : ¬ nm "rsa-sha2-256" = nm "ssh-dss" := by decide
    have hdss3 : ¬ nm "rsa-sha2-512" = nm "ssh-dss" := by decide
    rcases halg with rfl | rfl | rfl <;>
      simp only [PublicKeyBlobOk, hdss1, hdss2, hdss3, ↓reduceIte, true_or, or_true] <;>
      exact ⟨_, _, hd⟩
  · exact h

/-- `RsaSignature::parse` against RFC 4253 section 6.6: a blob it reads is,
as a whole, the signature `decodeSignature` reads, whose format matches the
"ssh-rsa" key format; every signature a blob of at most 32768 octets it
refuses decodes to has another format. -/
theorem rsa_signature_parse_rfc (source : Slice U8) :
    ssh_host.RsaSignature.parse source ⦃ r => match r with
      | .Ok (s, n) => n.val = source.length ∧
          Ssh.decodeSignature (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
            .ok ⟨Ssh.nm "ssh-rsa", (source.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩ ∧
          Ssh.signatureFormatMatches (Ssh.nm "ssh-rsa")
            ⟨Ssh.nm "ssh-rsa", (source.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩
      | .Err _ => source.length ≤ 32768 → ∀ sig,
          Ssh.decodeSignature (source.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok sig →
            ¬ Ssh.signatureFormatMatches (Ssh.nm "ssh-rsa") sig ⦄ := by
  apply WP.spec_mono (sig_parse_spec source)
  intro r h
  rcases r with ⟨s, n⟩ | e
  · obtain ⟨hn, hS, hl⟩ := h
    refine ⟨hn, ?_, rfl⟩
    show decodeSignature (octs source.val) = _
    rw [hS]
    exact dec_sig _ _ (by decide) (by omega)
  · intro hl sig hd hf
    obtain ⟨hS, -, -⟩ := inv_sig _ _ hd
    apply h hl
    refine ⟨sig.blob, ?_⟩
    have hS' : octs source.val = encStr sig.format ++ encStr sig.blob := hS
    rw [hS', show sig.format = nm "ssh-rsa" from hf]

/-- `RsaSignature::write` against RFC 4253 section 6.6: when it succeeds it
changed only the bytes from `a` to `n` of `out`, and those bytes are
`encSignature` of the "ssh-rsa" signature its span gives, which
`decodeSignature` reads back. When it fails, the span is outside `input`,
the signature is longer than a payload, or it does not fit in `out`. -/
theorem rsa_signature_write_rfc (s : ssh_host.RsaSignature) (input out : Slice U8) (a : Usize) :
    ssh_host.RsaSignature.write s input out a ⦃ r out' => match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
          ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) =
            Ssh.encSignature ⟨Ssh.nm "ssh-rsa", (input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩ ∧
          Ssh.decodeSignature (((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val)) =
            .ok ⟨Ssh.nm "ssh-rsa", (input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩
      | .Err _ => ¬ ((s.signature.start.val ≤ s.signature.end.val ∧ s.signature.end.val ≤ input.length) ∧
          15 + ((input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
          a.val + 15 + ((input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ out.length) ⦄ := by
  apply WP.spec_mono (sig_write_spec s input out a)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · obtain ⟨hf, hb, hle⟩ := h
    refine ⟨hf, hb, ?_⟩
    show decodeSignature (((octs out'.val).drop a.val).take (n.val - a.val)) = _
    rw [hb]
    exact dec_sig _ _ (by decide) (by omega)
  · exact h

end SshHostKey
