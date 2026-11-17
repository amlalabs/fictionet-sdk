import Proofs
import SshPacket
import SshIdentFacts

/-! # The identification exchange over the translation

`protocols/ssh/src/ident.rs` against `recvClientIdent` (RFC 4253 sections
4.2 and 5.1): the field `recvClientIdent` of
`Ssh.Interface.CodecObligations`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshIdent

open Ssh SshPacket SshIdentFacts

/-! ## Bytes -/

theorem oct_inj {a b : U8} (h : oct a = oct b) : a = b := by
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat h
  simpa using this

theorem oct_ne (a b : U8) : (oct a != oct b) = (a != b) := by
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq]
  exact ⟨fun h1 h2 => h1 (h2 ▸ rfl), fun h1 h2 => h1 (oct_inj h2)⟩

/-- The run before `sep` in the spec bytes is the run before it in the
Rust bytes. -/
theorem runBefore_octs (sep : U8) (l : List U8) :
    runBefore (oct sep) (octs l) = (l.takeWhile (fun b => b != sep)).length := by
  unfold runBefore octs
  rw [List.takeWhile_map, List.length_map]
  congr 2

/-- `ascii.leading` over a class whose test is `b != sep` gives the run
before `sep`. -/
theorem leading_run {C : Type} (CI : fictionet_codec.ascii.Class C) (sep : U8)
    (hC : ∀ b, CI.has b = ok (b != sep)) (s : Slice U8) :
    fictionet_codec.ascii.leading CI s ⦃ n => n.val = runBefore (oct sep) (octs s.val) ⦄ := by
  obtain ⟨n, hn, hv⟩ := CodecInputProofs.leading_spec CI (fun b => b != sep) hC s
  rw [hn, WP.spec_ok, runBefore_octs]
  exact hv

/-- The bytes of a span. -/
def spanOf (l : List U8) (sp : fictionet_codec.parse.Span) : Bytes :=
  octs (l.slice sp.start.val sp.end.val)

/-- The spec identification of a Rust one over the bytes `l`. -/
def identOf (l : List U8) (i : ident.Ident) : Ssh.Ident :=
  ⟨spanOf l i.proto, spanOf l i.software, i.comments.map (spanOf l)⟩

/-- The spec mode of a Rust one. -/
def modeOf : ident.IdentMode → IdentMode
  | .Strict => .strict
  | .Lenient => .lenient

/-- The spec error of a Rust one over the bytes `l`. -/
def errOf (l : List U8) : ident.IdentError → IdentError
  | .Incomplete => .incomplete
  | .TooLong => .tooLong
  | .MissingCr => .missingCR
  | .NotIdent => .notIdent
  | .Malformed => .malformed
  | .BadChar => .badChar
  | .NullChar => .nullChar
  | .VersionNotSupported sp => .versionNotSupported (spanOf l sp)

/-- Comparing spec bytes is comparing the Rust bytes. -/
theorem octs_beq (l m : List U8) : (octs l == octs m) = (l == m) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ e => oct_inj e) h, fun h => h ▸ rfl⟩

theorem nm_ssh : nm "SSH-" = octs [83#u8, 83#u8, 72#u8, 45#u8] := by decide

theorem nm_two : nm "2.0" = octs [50#u8, 46#u8, 48#u8] := by decide

theorem nm_one : nm "1.99" = octs [49#u8, 46#u8, 57#u8, 57#u8] := by decide

theorem octs_getElem? (l : List U8) (k : Nat) (b : U8) :
    (octs l)[k]? = some (oct b) ↔ l[k]? = some b := by
  simp only [octs, List.getElem?_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, ha, e⟩ => oct_inj e ▸ ha, fun h => ⟨b, h, rfl⟩⟩

/-! ## The helpers -/

theorem strip_cr_spec (mode : ident.IdentMode) (bytes : Slice U8) (lf : Usize)
    (h : lf.val < bytes.length) :
    ident.strip_cr mode bytes lf ⦃ r => match r with
      | .Ok e => e.val ≤ lf.val ∧
          stripCR (modeOf mode)
            ((octs bytes.val).take lf.val) = .ok ((octs bytes.val).take e.val)
      | .Err er => stripCR (modeOf mode)
            ((octs bytes.val).take lf.val) = .error (errOf bytes.val er) ⦄ := by
  have hl : lf.val ≤ (octs bytes.val).length := by simp [Slice.length] at h ⊢; omega
  unfold ident.strip_cr
  rw [stripCR_take _ _ _ hl]
  split
  · rename_i hpos
    have hpos' : 0 < lf.val := by scalar_tac
    step*
    · rename_i hcr
      have hcr' : (octs bytes.val)[lf.val - 1]? = some 13 := by
        have : (octs bytes.val)[lf.val - 1]? = some (oct 13#u8) := by
          rw [octs_getElem?]; simp only [i_post] at i1_post ⊢
          rw [List.getElem?_eq_getElem (by simp [Slice.length] at h; omega)]
          simp [← hcr, i1_post]
        simpa [oct] using this
      simp only [hpos', hcr', and_self, ↓reduceIte]
      exact ⟨by omega, by rw [i_post]⟩
    all_goals
      have hne : ¬ (0 < lf.val ∧ (octs bytes.val)[lf.val - 1]? = some 13) := by
        rintro ⟨-, h13⟩
        have : (octs bytes.val)[lf.val - 1]? = some (oct 13#u8) := by simpa [oct] using h13
        rw [octs_getElem?] at this
        rw [List.getElem?_eq_getElem (by simp [Slice.length] at h; omega)] at this
        simp only [Option.some.injEq] at this
        simp_all
      cases mode <;> simp [hne, errOf, modeOf]
  · rename_i hz
    have hne : ¬ (0 < lf.val ∧ (octs bytes.val)[lf.val - 1]? = some 13) := by
      rintro ⟨h0, -⟩; scalar_tac
    cases mode <;> simp [hne, errOf, modeOf]

/-- Four bytes at the front of a list of at least four. -/
theorem four (l : List U8) (h : 4 ≤ l.length) :
    ∃ x0 x1 x2 x3 rest, l = x0 :: x1 :: x2 :: x3 :: rest := by
  match l, h with
  | x0 :: x1 :: x2 :: x3 :: rest, _ => exact ⟨x0, x1, x2, x3, rest, rfl⟩

theorem starts_ssh_spec (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length) :
    ident.starts_ssh bytes 0#usize e ⦃ b => b = startsWithSSH ((octs bytes.val).take e.val) ⦄ := by
  have hs := startsWithSSH_take (octs bytes.val) e.val
  unfold ident.starts_ssh
  rw [hs, ← octs_take, nm_ssh, octs_beq]
  by_cases h4 : 4 ≤ e.val
  · obtain ⟨x0, x1, x2, x3, rest, hl⟩ := four bytes.val (by simp [Slice.length] at he; omega)
    have hd : decide (4 ≤ e.val) = true := by simp [h4]
    rw [hd, Bool.true_and, hl]
    simp only [List.take_succ_cons, List.take_zero]
    step*
    all_goals (simp_all; try exact Bool.eq_iff_iff.mpr (by simp))
  · have hd : decide (4 ≤ e.val) = false := by simp [h4]
    rw [hd, Bool.false_and]
    step*

theorem is_two_spec (bytes : Slice U8) (a e : Usize) (hae : a.val ≤ e.val)
    (he : e.val ≤ bytes.length) :
    ident.is_two bytes a e ⦃ b => b = serverAccepts.contains (octs (bytes.val.slice a.val e.val)) ⦄ := by
  have hc : serverAccepts.contains (octs (bytes.val.slice a.val e.val)) =
      (bytes.val.slice a.val e.val == [50#u8, 46#u8, 48#u8]) := by
    simp only [serverAccepts, List.contains_cons, List.contains_nil, Bool.or_false]
    rw [nm_two]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ e => oct_inj e) h, fun h => h ▸ rfl⟩)
  rw [hc]
  unfold ident.is_two
  by_cases h3 : e.val - a.val = 3
  · obtain ⟨x0, x1, x2, rest, hl⟩ : ∃ x0 x1 x2 rest, bytes.val.drop a.val = x0 :: x1 :: x2 :: rest := by
      match hd : bytes.val.drop a.val, (show 3 ≤ (bytes.val.drop a.val).length by
          simp [Slice.length] at he ⊢; omega) with
      | x0 :: x1 :: x2 :: rest, _ => exact ⟨x0, x1, x2, rest, rfl⟩
    have hsl : bytes.val.slice a.val e.val = [x0, x1, x2] := by
      simp only [List.slice, hl, h3, List.take_succ_cons, List.take_zero]
    have hlen : a.val + 3 ≤ bytes.val.length := by simp [Slice.length] at he; omega
    have g : ∀ k (hk : a.val + k < bytes.val.length) x,
        (bytes.val.drop a.val)[k]? = some x → bytes.val[a.val + k] = x := by
      intro k hk x h
      rw [List.getElem?_drop, List.getElem?_eq_getElem hk] at h
      simpa using h
    have g0 : bytes.val[a.val]'(by omega) = x0 := g 0 (by omega) x0 (by rw [hl]; rfl)
    have g1 : bytes.val[a.val + 1]'(by omega) = x1 := g 1 (by omega) x1 (by rw [hl]; rfl)
    have g2 : bytes.val[a.val + 2]'(by omega) = x2 := g 2 (by omega) x2 (by rw [hl]; rfl)
    rw [hsl]
    step*
    all_goals (simp_all; try exact Bool.eq_iff_iff.mpr (by simp))
  · have hne : (bytes.val.slice a.val e.val == [50#u8, 46#u8, 48#u8]) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg List.length h
      simp [List.slice] at this
      simp [Slice.length] at he
      omega
    rw [hne]
    step*

/-! ## Slices of the body -/

theorem slice_take (l : List U8) (a b e : Nat) (hab : a ≤ b) (hbe : b ≤ e) :
    (octs (l.slice a e)).take (b - a) = octs (l.slice a b) := by
  simp only [List.slice, ← octs_take, List.take_take]
  congr 2
  omega

theorem slice_drop (l : List U8) (a k e : Nat) :
    (octs (l.slice a e)).drop k = octs (l.slice (a + k) e) := by
  simp only [List.slice, ← octs_drop, List.drop_take, List.drop_drop]
  congr 2
  omega

theorem body_drop (l : List U8) (e : Nat) : ((octs l).take e).drop 4 = octs (l.slice 4 e) := by
  simp only [List.slice, ← octs_take, ← octs_drop, List.drop_take]

/-- `VersionChar`'s test is `versionChar`. -/
theorem version_has (b : U8) :
    ident.VersionChar.Insts.Fictionet_codecAsciiClass.has b =
      ok (versionChar (oct b)) := by
  unfold ident.VersionChar.Insts.Fictionet_codecAsciiClass.has versionChar isVisible
  congr 1

/-- `ascii.leading` over `VersionChar` reaches the end exactly when every
byte is a version character. -/
theorem leading_version (s : Slice U8) :
    fictionet_codec.ascii.leading ident.VersionChar.Insts.Fictionet_codecAsciiClass s
      ⦃ n => n.val = s.length ↔ (octs s.val).all versionChar = true ⦄ := by
  obtain ⟨n, hn, hv⟩ := CodecInputProofs.leading_spec
    ident.VersionChar.Insts.Fictionet_codecAsciiClass (fun b => versionChar (oct b)) version_has s
  rw [hn, WP.spec_ok, all_iff, hv]
  unfold octs
  rw [List.takeWhile_map, List.length_map, List.length_map]
  rfl

theorem notnul_has (b : U8) : ident.NotNul.Insts.Fictionet_codecAsciiClass.has b = ok (b != 0#u8) :=
  rfl

theorem notminus_has (b : U8) :
    ident.NotMinus.Insts.Fictionet_codecAsciiClass.has b = ok (b != 45#u8) := rfl

theorem notspace_has (b : U8) :
    ident.NotSpace.Insts.Fictionet_codecAsciiClass.has b = ok (b != 32#u8) := rfl

theorem notlf_has (b : U8) : ident.NotLf.Insts.Fictionet_codecAsciiClass.has b = ok (b != 10#u8) :=
  rfl

/-- `parse_body` reads the body `bytes[..e]` of a line that starts with
"SSH-" as `parseIdentBody` does for a server. -/
theorem parse_body_spec (bytes : Slice U8) (e : Usize) (h4 : 4 ≤ e.val)
    (he : e.val ≤ bytes.length) :
    ident.parse_body bytes e ⦃ r => match r with
      | .Ok i => parseIdentBody serverAccepts ((octs bytes.val).take e.val) =
          .ok (identOf bytes.val i)
      | .Err er => parseIdentBody serverAccepts ((octs bytes.val).take e.val) =
          .error (errOf bytes.val er) ⦄ := by
  have hlen : bytes.val.length = bytes.length := rfl
  have hB : ((octs bytes.val).take e.val).length = e.val := by simp; omega
  rw [parseIdentBody_eq, body_drop]
  unfold ident.parse_body
  step
  step with leading_run ident.NotNul.Insts.Fictionet_codecAsciiClass 0#u8 notnul_has
  have hbody : octs body.val = (octs bytes.val).take e.val := by
    rw [body_post, List.slice_zero_j, octs_take]
  rw [hbody] at i_post
  have hz : oct 0#u8 = 0 := rfl
  rw [hz] at i_post
  have hle0 := runBefore_le 0 ((octs bytes.val).take e.val)
  split
  · rename_i hne
    have hnull : runBefore 0 ((octs bytes.val).take e.val) < ((octs bytes.val).take e.val).length := by
      have : i.val ≠ e.val := by simpa using hne
      omega
    simp only [WP.spec_ok, hnull, ↓reduceIte, errOf]
  · rename_i heq
    have hnull : ¬ runBefore 0 ((octs bytes.val).take e.val) <
        ((octs bytes.val).take e.val).length := by
      have : i.val = e.val := by simpa using heq
      omega
    simp only [hnull, ↓reduceIte]
    step
    step with leading_run ident.NotMinus.Insts.Fictionet_codecAsciiClass 45#u8 notminus_has
    rw [rest_post] at proto_len_post
    have h45 : oct 45#u8 = 45 := rfl
    rw [h45] at proto_len_post
    have hrl : (octs (bytes.val.slice 4 e.val)).length = e.val - 4 := by
      simp [List.slice]; omega
    have hlem := runBefore_le 45 (octs (bytes.val.slice 4 e.val))
    split
    · rename_i hmal
      have : runBefore 45 (octs (bytes.val.slice 4 e.val)) =
          (octs (bytes.val.slice 4 e.val)).length := by
        rw [← proto_len_post, hmal, Slice.len_val]; scalar_tac
      simp only [WP.spec_ok, this, ↓reduceIte, errOf]
    · rename_i hmal
      have hp : ¬ runBefore 45 (octs (bytes.val.slice 4 e.val)) =
          (octs (bytes.val.slice 4 e.val)).length := by
        intro h; apply hmal; apply UScalar.eq_of_val_eq
        rw [Slice.len_val]; scalar_tac
      simp only [hp, ↓reduceIte]
      have hplt : proto_len.val < e.val - 4 := by omega
      have hproto : (octs (bytes.val.slice 4 e.val)).take
          (runBefore 45 (octs (bytes.val.slice 4 e.val))) =
          octs (bytes.val.slice 4 (4 + proto_len.val)) := by
        rw [← proto_len_post]
        have := slice_take bytes.val 4 (4 + proto_len.val) e.val (by omega) (by omega)
        simpa using this
      have hafter : (octs (bytes.val.slice 4 e.val)).drop
          (runBefore 45 (octs (bytes.val.slice 4 e.val)) + 1) =
          octs (bytes.val.slice (5 + proto_len.val) e.val) := by
        rw [← proto_len_post, slice_drop]
        congr 2
        omega
      rw [hproto, hafter]
      step
      step
      step
      step with leading_run ident.NotSpace.Insts.Fictionet_codecAsciiClass 32#u8 notspace_has
      have h32 : oct 32#u8 = 32 := rfl
      rw [s_post, h32] at software_len_post
      have hafter_v : after.val = 5 + proto_len.val := by scalar_tac
      rw [hafter_v] at software_len_post
      have hal : (octs (bytes.val.slice (5 + proto_len.val) e.val)).length =
          e.val - (5 + proto_len.val) := by simp [List.slice]; omega
      have hwle := runBefore_le 32 (octs (bytes.val.slice (5 + proto_len.val) e.val))
      have hsw : (octs (bytes.val.slice (5 + proto_len.val) e.val)).take
          (runBefore 32 (octs (bytes.val.slice (5 + proto_len.val) e.val))) =
          octs (bytes.val.slice (5 + proto_len.val) (5 + proto_len.val + software_len.val)) := by
        rw [← software_len_post]
        have := slice_take bytes.val (5 + proto_len.val) (5 + proto_len.val + software_len.val)
          e.val (by omega) (by omega)
        simpa using this
      have hcm : (octs (bytes.val.slice (5 + proto_len.val) e.val)).drop
          (runBefore 32 (octs (bytes.val.slice (5 + proto_len.val) e.val)) + 1) =
          octs (bytes.val.slice (5 + proto_len.val + software_len.val + 1) e.val) := by
        rw [← software_len_post, slice_drop]
        congr 2
      rw [hsw, hcm, ← software_len_post, hal]
      step
      have hswe : software_end.val = 5 + proto_len.val + software_len.val := by scalar_tac
      have hpe : proto_end.val = 4 + proto_len.val := by scalar_tac
      have hsle : software_end.val ≤ e.val := by omega
      split
      on_goal 2 => step
      all_goals
        try simp only [bind_ok]
        step
        step with leading_version
        rw [s1_post, s1_post1, hpe, Nat.add_sub_cancel_left] at i2_post
        split
        · rename_i hbad
          have hn : ¬ (octs (bytes.val.slice 4 (4 + proto_len.val))).all versionChar = true := by
            intro h
            have := i2_post.mpr h
            simp only [bne_iff_ne, ne_eq] at hbad
            exact hbad (UScalar.eq_of_val_eq this)
          simp only [WP.spec_ok, hn, Bool.false_and, Bool.not_false, ↓reduceIte, errOf]
        · rename_i hok
          have hy : (octs (bytes.val.slice 4 (4 + proto_len.val))).all versionChar = true := by
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hok
            exact i2_post.mp (by rw [hok])
          step
          step with leading_version
          rw [s2_post, s2_post1, hafter_v, hswe, Nat.add_sub_cancel_left] at i3_post
          split
          · rename_i hbad
            have hn : ¬ (octs (bytes.val.slice (5 + proto_len.val)
                (5 + proto_len.val + software_len.val))).all versionChar = true := by
              intro h
              have := i3_post.mpr h
              simp only [bne_iff_ne, ne_eq] at hbad
              exact hbad (UScalar.eq_of_val_eq this)
            simp only [WP.spec_ok, hy, hn, Bool.true_and, Bool.not_false, ↓reduceIte, errOf]
          · rename_i hok2
            have hy2 : (octs (bytes.val.slice (5 + proto_len.val)
                (5 + proto_len.val + software_len.val))).all versionChar = true := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hok2
              exact i3_post.mp (by rw [hok2])
            step with is_two_spec bytes 4#usize proto_end (by have : (4#usize).val = 4 := rfl; omega) (by omega)
            rw [hpe] at b_post
            simp only [hy, hy2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split
            · rename_i htwo
              rw [htwo] at b_post
              simp only [WP.spec_ok, ← b_post, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                identOf, spanOf, hpe, hafter_v, hswe]
              have h4u : (4#usize).val = 4 := rfl
              rw [h4u]
              split_ifs with hc
              · first
                | rfl
                | (exfalso
                   have hne : ¬ software_end = e := ‹_›
                   exact hne (UScalar.eq_of_val_eq (by omega)))
              · first
                | (exfalso
                   have heq : software_end = e := ‹_›
                   have := congrArg UScalar.val heq
                   omega)
                | (have hcv : comments.val = 5 + proto_len.val + software_len.val + 1 := by
                     scalar_tac
                   simp only [Option.map_some, spanOf, hcv])
            · rename_i htwo
              have hf : serverAccepts.contains (octs (bytes.val.slice 4 (4 + proto_len.val))) =
                  false := by rw [← b_post]; exact Bool.eq_false_iff.mpr htwo
              simp only [WP.spec_ok, hf, Bool.not_false, ↓reduceIte, errOf, spanOf, hpe]
              rfl

/-! ## Reading the client's identification -/

/-- `recvClientIdent`: for every input and every count `scanned` of front
bytes known to hold no LF (0 always qualifies), `recv_client_ident`
returns, and gives exactly what `recvClientIdent` gives: the
identification's spans and where the bytes after its line start, or the
same error. -/
theorem recv_client_ident_spec (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_client_ident mode bytes scanned ⦃ r => match r with
      | .Ok (i, n) => Ssh.recvClientIdent (modeOf mode) (octs bytes.val) =
          .ok (identOf bytes.val i, (octs bytes.val).drop n.val)
      | .Err er => Ssh.recvClientIdent (modeOf mode) (octs bytes.val) =
          .error (errOf bytes.val er) ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hlen : (octs bytes.val).length = bytes.length := by simp [Slice.length]
  have hmax : ident.MAX_LINE.val = 255 := by simp [ident.MAX_LINE]
  unfold Ssh.recvClientIdent
  rw [takeIdentLine_eq, hlen]
  unfold ident.recv_client_ident
  have hite : ∀ (c : Prop) [Decidable c] (a b : Usize),
      (if c then (ok a : Result Usize) else ok b) = ok (if c then a else b) := by
    intro c _ a b; split <;> rfl
  simp only [hite, bind_ok]
  have hw : (if Slice.len bytes < ident.MAX_LINE then Slice.len bytes else ident.MAX_LINE).val =
      min bytes.length 255 := by
    split <;> scalar_tac
  generalize hwd : (if Slice.len bytes < ident.MAX_LINE then Slice.len bytes
    else ident.MAX_LINE) = w at hw
  have hf : (if scanned < w then scanned else w).val = min scanned.val w.val := by
    split <;> scalar_tac
  generalize hfd : (if scanned < w then scanned else w) = f at hf
  have hwl : w.val ≤ bytes.length := by omega
  have hfw : f.val ≤ w.val := by omega
  step
  step with leading_run ident.NotLf.Insts.Fictionet_codecAsciiClass 10#u8 notlf_has
  have h10 : oct 10#u8 = 10 := rfl
  rw [s_post, h10] at i1_post
  have htw : (octs bytes.val).take 255 = (octs bytes.val).take w.val := by
    rw [List.take_eq_take_iff]; simp only [octs_length]; omega
  have hsl : octs (bytes.val.slice f.val w.val) = ((octs bytes.val).take w.val).drop f.val := by
    simp only [List.slice, ← octs_take, ← octs_drop, List.drop_take]
  have htl : ((octs bytes.val).take 255).length = w.val := by
    simp only [List.length_take, octs_length]; omega
  have hK : runBefore 10 ((octs bytes.val).take 255) = f.val + i1.val := by
    rw [htw, i1_post, hsl]
    apply runBefore_split
    · simp only [List.length_take, octs_length]; omega
    · intro j hj
      have hb := hscan j (by omega)
      intro hc
      apply hb
      have : (octs bytes.val)[j]? = some (oct 10#u8) := by
        rw [List.getElem?_take] at hc
        simp only [show j < w.val by omega, ↓reduceIte] at hc
        simpa [h10] using hc
      exact (octs_getElem? _ _ _).mp this
  have hKle := runBefore_le 10 ((octs bytes.val).take 255)
  step
  rw [hK, ← lf_post]
  split
  · rename_i hlw
    have hlv : lf.val = min bytes.length 255 := by rw [hlw]; exact hw
    simp only [hlv, ↓reduceIte]
    split
    · rename_i hm
      have : min bytes.length 255 = 255 := by rw [← hw, hm, hmax]
      simp only [WP.spec_ok, this, ↓reduceIte, errOf]
    · rename_i hm
      have : ¬ min bytes.length 255 = 255 := by
        intro h; apply hm; apply UScalar.eq_of_val_eq; rw [hw, h, hmax]
      simp only [WP.spec_ok, this, ↓reduceIte, errOf]
  · rename_i hlw
    have hlv : ¬ lf.val = min bytes.length 255 := by
      intro h; apply hlw; apply UScalar.eq_of_val_eq; omega
    simp only [hlv, ↓reduceIte]
    have hlt : lf.val < bytes.length := by
      have h1 : lf.val ≤ w.val := by rw [lf_post, ← hK, ← htl]; exact hKle
      have h2 : lf.val ≠ w.val := fun h => hlw (UScalar.eq_of_val_eq h)
      omega
    step with strip_cr_spec mode bytes lf hlt
    split
    · rename_i e
      obtain ⟨hel, hst⟩ := r_post
      rw [hst]
      simp only
      step with starts_ssh_spec bytes e (by omega)
      rw [← b_post]
      split
      · rename_i hb
        have h4 : 4 ≤ e.val := by
          rw [startsWithSSH_take, hb] at b_post
          by_contra hlt
          have hd : decide (4 ≤ e.val) = false := decide_eq_false hlt
          rw [hd, Bool.false_and] at b_post
          exact Bool.noConfusion b_post
        simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        step with parse_body_spec bytes e h4 (by omega)
        split
        · rename_i i hi
          simp only at r1_post
          rw [r1_post]
          step
          rw [i2_post]
        · rename_i er hr
          simp only at r1_post
          rw [r1_post]
          simp only [WP.spec_ok]
      · rename_i hb
        simp only [hb, Bool.not_false, ↓reduceIte, WP.spec_ok, errOf]
    · rename_i er
      simp only at r_post
      rw [r_post]
      simp only [WP.spec_ok]

end SshIdent
