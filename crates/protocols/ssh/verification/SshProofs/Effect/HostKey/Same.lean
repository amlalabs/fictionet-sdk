import SshProofs.Lemmas.RfcWrite
import SshProofs.Lemmas.HostKeyFacts

/-! # Effect lemmas for host-key comparison, algorithm, and positive mpint helpers

`SSH_RSA`, `same_loop`, `same`, `algorithm`, `check_positive`, `positive`,
and `put_positive`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshHostKey

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters
open SshMessageWriters SshRfcMessages SshRfcWrite SshHostKeyFacts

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

/-- What `algorithm` reads at `a`: the string "ssh-rsa". -/
def AlgoEffect (source : Slice U8) (a : Usize) : core.result.Result Usize ssh.Error → Prop
  | .Ok n => n.val ≤ source.length ∧
      (octs source.val).drop a.val = encStr (nm "ssh-rsa") ++ (octs source.val).drop n.val
  | .Err _ => ¬ ∃ rest, (octs source.val).drop a.val = encStr (nm "ssh-rsa") ++ rest

theorem algorithm_spec (source : Slice U8) (a : Usize) :
    ssh_host.algorithm source a ⦃ r => AlgoEffect source a r ⦄ := by
  unfold ssh_host.algorithm
  have h7 : (nm "ssh-rsa").length = 7 := by decide
  apply WP.spec_bind (field_spec source a .Binary)
  intro r h
  rcases r with ⟨sp, n⟩ | e <;> simp only [FieldRead] at h
  · have hs := h.start_eq
    have he := h.end_eq
    have hnl := h.in_bounds
    have hge := h.ge_start
    have hlen : (spb source.val sp).length ≤ 32768 := h.len_le
    have hd := h.drop_eq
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
      · simp only [hq, decide_true, ↓reduceIte, WP.spec_ok, AlgoEffect]
        refine ⟨hnl, ?_⟩
        rw [hd, ← hspb, hq, rsa_name]
      · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, AlgoEffect]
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
    simp only [AlgoEffect]
    rintro ⟨rest, hr⟩
    refine h ⟨nm "ssh-rsa", rest, ?_⟩
    exact ⟨hr, by simp only [climit]; omega, rfl⟩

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

/-- Named postcondition of a successful `ssh_host.positive` read. -/
structure PosReadOk (source : Slice U8) (a : Usize) (sp : fictionet_codec.parse.Span)
    (n : Usize) : Prop where
  in_bounds : n.val ≤ source.length
  span_in : SpanIn source sp
  len_le : (spb source.val sp).length ≤ 32768
  minimal : mpintMinimal (spb source.val sp) = true
  pos : 0 < twosVal (spb source.val sp)
  drop_eq : (octs source.val).drop a.val = encStr (spb source.val sp) ++ (octs source.val).drop n.val

/-- Named wire representation of a valid positive mpint at offset `a`. -/
structure PosWire (source : Slice U8) (a : Usize) (x rest : Bytes) : Prop where
  drop_eq : (octs source.val).drop a.val = encStr x ++ rest
  len_le : x.length ≤ 32768
  minimal : mpintMinimal x = true
  pos : 0 < twosVal x

/-- What `positive` reads at `a`: a minimal positive mpint. -/
def PosRead (source : Slice U8) (a : Usize) :
    core.result.Result (fictionet_codec.parse.Span × Usize) ssh.Error → Prop
  | .Ok (sp, n) => PosReadOk source a sp n
  | .Err _ => ¬ ∃ x rest, PosWire source a x rest

theorem positive_spec (source : Slice U8) (a : Usize) :
    ssh_host.positive source a ⦃ r => PosRead source a r ⦄ := by
  unfold ssh_host.positive
  apply WP.spec_bind (field_spec source a .Mpint)
  intro r h
  rcases r with ⟨sp, n⟩ | e <;> simp only [FieldRead] at h
  · have hs := h.start_eq
    have he := h.end_eq
    have hnl := h.in_bounds
    have hge := h.ge_start
    have hlen : (spb source.val sp).length ≤ 32768 := h.len_le
    have hc : mpintMinimal (spb source.val sp) = true := h.rule_ok
    have hd := h.drop_eq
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
        exact {
          in_bounds := hnl
          span_in := ⟨by rw [hs, he]; exact hge, by rw [he]; exact hnl⟩
          len_le := hlen
          minimal := hc
          pos := hp
          drop_eq := hd
        }
      · rw [ite_neg' (fun h => hp h.2)]
        tryerr
        simp only [PosRead]
        rintro ⟨x, rest, pw⟩
        have hx := pw.drop_eq
        have hxl := pw.len_le
        rw [hd] at hx
        obtain ⟨rfl, -⟩ := peel_str (by omega) (by omega) hx
        exact hp pw.pos
    · exfalso
      obtain ⟨-, hbad⟩ := h2
      exact hbad ⟨by scalar_tac, by rw [he]; exact hnl⟩
  · tryerr
    simp only [PosRead]
    rintro ⟨x, rest, pw⟩
    have hxl := pw.len_le
    refine h ⟨x, rest, ?_⟩
    exact ⟨pw.drop_eq, by simp only [climit]; omega, pw.minimal⟩

/-- Preconditions sufficient for `ssh_host.put_positive` to succeed. -/
structure PutPosReq (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8)
    (a : Usize) : Prop where
  span_in : SpanIn input sp
  minimal : mpintMinimal (spb input.val sp) = true
  pos : 0 < twosVal (spb input.val sp)
  len_le : (spb input.val sp).length ≤ 32768
  has_room : a.val + 4 + (spb input.val sp).length ≤ out.length

/-- What `put_positive` writes: a minimal positive mpint a span of `input`
covers. -/
def PutPos (input : Slice U8) (sp : fictionet_codec.parse.Span) (out : Slice U8) (a : Usize) :
    core.result.Result Usize ssh.Error → Slice U8 → Prop
  | .Ok n, out' => SpanIn input sp ∧ Wrote out a (encStr (spb input.val sp)) n out' ∧
      mpintMinimal (spb input.val sp) = true ∧ 0 < twosVal (spb input.val sp)
  | .Err _, _ => ¬ PutPosReq input sp out a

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
      · intro req
        exact h4 ⟨by simp only [climit]; exact req.len_le, by simp only [contentRule]; exact req.minimal, req.has_room⟩
    · rw [ite_neg' hp]
      tryerr
      simp only [WP.uncurry'_pair, PutPos]
      intro req
      exact hp ⟨req.minimal, req.pos⟩
  · obtain ⟨-, hbad⟩ := h
    tryerr
    simp only [WP.uncurry'_pair, PutPos]
    intro req
    exact hbad req.span_in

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

end SshHostKey
