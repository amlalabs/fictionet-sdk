import Proofs
import SshProofs.Lemmas.Packet
import SshProofs.Lemmas.IdentFacts

/-! # The identification exchange over the translation

`protocols/ssh/src/ident.rs` against RFC 4253 sections 4.2 and 5.1, for the
fields `recvClientIdent` (`recv_client_ident_spec`), `recvServerIdent`
(`recv_server_ident_spec`), `identLineSound` and `identLineComplete`
(`ident_line_spec`) of `Ssh.Interface.CodecObligations`, each stated over
the Rust arguments (slices and `usize` offsets). -/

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
  unfold ident.VersionChar.Insts.Fictionet_codecAsciiClass.has ident.version_character
  have hne : (oct b != (45 : UInt8)) = (b != 45#u8) := oct_ne b 45#u8
  simp only [versionChar, isVisible, hne, UInt8.le_iff_toNat_le, oct_toNat, UScalar.le_equiv]
  repeat' split
  all_goals simp_all [bne_iff_ne]
  all_goals
    first
    | omega
    | intro _
      apply UScalar.eq_of_val_eq
      change b.val = 45
      omega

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

/-! ## Sides, bounds and runs -/

/-- The protoversions a side accepts: a client also accepts "1.99". -/
def acceptsOf : Bool → List Bytes
  | true => clientAccepts
  | false => serverAccepts

theorem acceptsOf_contains (client : Bool) (p : Bytes) :
    (acceptsOf client).contains p = (serverAccepts.contains p || (client && p == nm "1.99")) := by
  cases client <;>
    simp only [acceptsOf, clientAccepts, serverAccepts, List.contains_cons, List.contains_nil,
      Bool.or_false, Bool.false_and, Bool.true_and]

/-- A span within the first `n` bytes. -/
def SpanIn (n : Nat) (sp : fictionet_codec.parse.Span) : Prop :=
  sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ n

/-- An identification whose spans lie within the first `n` bytes. -/
def IdentIn (n : Nat) (i : ident.Ident) : Prop :=
  SpanIn n i.proto ∧ SpanIn n i.software ∧ ∀ c, i.comments = some c → SpanIn n c

/-- An error whose span, if it has one, lies within the first `n` bytes. -/
def ErrIn (n : Nat) : ident.IdentError → Prop
  | .VersionNotSupported sp => SpanIn n sp
  | _ => True

/-- `run` counts the leading bytes in its class, as `ascii.leading` does. -/
theorem run_spec {C : Type} (CI : fictionet_codec.ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (s : Slice U8) :
    ident.run CI s ⦃ n => n.val = CodecInputProofs.cnt pc s.val ⦄ := by
  unfold ident.run
  dsimp only
  split
  · obtain ⟨n, hn, hv⟩ := CodecInputProofs.leading_short_spec CI pc hC s
    rw [hn, WP.spec_ok]; exact hv
  · obtain ⟨n, hn, hv⟩ := CodecInputProofs.leading_spec CI pc hC s
    rw [hn, WP.spec_ok]; exact hv

/-- `run` over a class whose test is `b != sep` gives the run before `sep`. -/
theorem run_sep {C : Type} (CI : fictionet_codec.ascii.Class C) (sep : U8)
    (hC : ∀ b, CI.has b = ok (b != sep)) (s : Slice U8) :
    ident.run CI s ⦃ n => n.val = runBefore (oct sep) (octs s.val) ⦄ := by
  apply WP.spec_mono (run_spec CI (fun b => b != sep) hC s)
  intro n hn
  rw [hn, runBefore_octs]
  rfl

/-- The run before LF in `bytes[f..e]`, counted from `f`: the count of
`run` over that slice, as `find_lf` gives it. -/
theorem lf_run_spec (bytes : Slice U8) (f e : Usize) (hf : f.val ≤ e.val)
    (he : e.val ≤ bytes.length) :
    (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bytes { start := f, «end» := e }
      let i ← ident.run ident.NotLf.Insts.Fictionet_codecAsciiClass s
      f + i) ⦃ lf => lf.val = f.val + runBefore 10 (octs (bytes.val.slice f.val e.val)) ⦄ := by
  step as ⟨s, hs, hsl⟩
  step with run_sep ident.NotLf.Insts.Fictionet_codecAsciiClass 10#u8 notlf_has as ⟨i, hi⟩
  have h10 : oct 10#u8 = 10 := rfl
  rw [h10] at hi
  have hle := runBefore_le 10 (octs s.val)
  have hsv : s.val.length = s.length := rfl
  rw [octs_length, hsv, hsl, ← hi] at hle
  rw [hs] at hi
  step as ⟨lf, hlf⟩
  rw [hlf, hi]

/-- `find_lf`: where the first LF from `f` is, or `e` when there is none
before `e`. -/
theorem find_lf_spec (bytes : Slice U8) (f e : Usize) (hf : f.val ≤ e.val)
    (he : e.val ≤ bytes.length) :
    ident.find_lf bytes f e ⦃ lf => lf.val = f.val + runBefore 10 (octs (bytes.val.slice f.val e.val)) ⦄ := by
  unfold ident.find_lf
  step as ⟨d, hd⟩
  split
  · rename_i h1
    have hd1 : e.val = f.val + 1 := by
      have : d.val = 1 := by rw [h1]; rfl
      omega
    step as ⟨b, hb⟩
    split
    · rename_i hne
      simp only [WP.spec_ok]
      have hfl : f.val < bytes.val.length := by
        have : bytes.val.length = bytes.length := rfl
        omega
      have hsl : bytes.val.slice f.val e.val = [b] := by
        rw [hd1, hb]
        simp only [List.slice, Nat.add_sub_cancel_left]
        rw [List.drop_eq_getElem_cons hfl, List.take_succ_cons, List.take_zero]
      rw [hsl, hd1]
      have hb10 : (oct b != (10 : UInt8)) = true := by
        rw [show (10 : UInt8) = oct 10#u8 from rfl, oct_ne]; simpa using hne
      simp only [octs, List.map_cons, List.map_nil, runBefore_cons]
      have : ¬ oct b = 10 := by simpa using hb10
      simp [this]
    · exact lf_run_spec bytes f e hf he
  · exact lf_run_spec bytes f e hf he

/-- The run that passes a test passes it. -/
theorem takeWhile_all_self (p : U8 → Bool) (l : List U8) : ((l.takeWhile p).all p) = true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : p b = true
    · simp [hb, ih]
    · have : p b = false := by simpa using hb
      simp [this]

theorem takeWhile_eq_take_u8 (p : U8 → Bool) (s : List U8) :
    s.takeWhile p = s.take (s.takeWhile p).length := by
  induction s with
  | nil => rfl
  | cons b r ih =>
    by_cases hb : p b = true
    · simp only [List.takeWhile_cons, hb, ↓reduceIte, List.length_cons, List.take_succ_cons]
      exact congrArg _ ih
    · have hf : p b = false := by simpa using hb
      simp [hf]

/-- The first `cnt` bytes of a run of version characters are version
characters. -/
theorem version_run (l : List U8) :
    (octs (l.take (CodecInputProofs.cnt (fun b => versionChar (oct b)) l))).all versionChar =
      true := by
  unfold CodecInputProofs.cnt
  rw [← takeWhile_eq_take_u8]
  have := takeWhile_all_self (fun b => versionChar (oct b)) l
  simp only [octs, List.all_map]
  exact this

theorem is_one_99_spec (bytes : Slice U8) (a e : Usize) (hae : a.val ≤ e.val)
    (he : e.val ≤ bytes.length) :
    ident.is_one_99 bytes a e ⦃ b => b = (octs (bytes.val.slice a.val e.val) == nm "1.99") ⦄ := by
  have hc : (octs (bytes.val.slice a.val e.val) == nm "1.99") =
      (bytes.val.slice a.val e.val == [49#u8, 46#u8, 57#u8, 57#u8]) := by
    rw [nm_one, octs_beq]
  rw [hc]
  unfold ident.is_one_99
  by_cases h4 : e.val - a.val = 4
  · obtain ⟨x0, x1, x2, x3, rest, hl⟩ :
        ∃ x0 x1 x2 x3 rest, bytes.val.drop a.val = x0 :: x1 :: x2 :: x3 :: rest := by
      match hd : bytes.val.drop a.val, (show 4 ≤ (bytes.val.drop a.val).length by
          simp [Slice.length] at he ⊢; omega) with
      | x0 :: x1 :: x2 :: x3 :: rest, _ => exact ⟨x0, x1, x2, x3, rest, rfl⟩
    have hsl : bytes.val.slice a.val e.val = [x0, x1, x2, x3] := by
      simp only [List.slice, hl, h4, List.take_succ_cons, List.take_zero]
    have hlen : a.val + 4 ≤ bytes.val.length := by simp [Slice.length] at he; omega
    have g : ∀ k (hk : a.val + k < bytes.val.length) x,
        (bytes.val.drop a.val)[k]? = some x → bytes.val[a.val + k] = x := by
      intro k hk x h
      rw [List.getElem?_drop, List.getElem?_eq_getElem hk] at h
      simpa using h
    have g0 : bytes.val[a.val]'(by omega) = x0 := g 0 (by omega) x0 (by rw [hl]; rfl)
    have g1 : bytes.val[a.val + 1]'(by omega) = x1 := g 1 (by omega) x1 (by rw [hl]; rfl)
    have g2 : bytes.val[a.val + 2]'(by omega) = x2 := g 2 (by omega) x2 (by rw [hl]; rfl)
    have g3 : bytes.val[a.val + 3]'(by omega) = x3 := g 3 (by omega) x3 (by rw [hl]; rfl)
    rw [hsl]
    step*
    all_goals (simp_all; try exact Bool.eq_iff_iff.mpr (by simp))
  · have hne : (bytes.val.slice a.val e.val == [49#u8, 46#u8, 57#u8, 57#u8]) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have := congrArg List.length h
      simp [List.slice] at this
      simp [Slice.length] at he
      omega
    rw [hne]
    step*

theorem accepts_spec (bytes : Slice U8) (a e : Usize) (client : Bool) (hae : a.val ≤ e.val)
    (he : e.val ≤ bytes.length) :
    ident.accepts bytes a e client
      ⦃ b => b = (acceptsOf client).contains (octs (bytes.val.slice a.val e.val)) ⦄ := by
  rw [acceptsOf_contains]
  unfold ident.accepts
  step with is_two_spec bytes a e hae he
  split
  · rename_i hb
    simp only [WP.spec_ok]
    rw [← b_post, hb, Bool.true_or]
  · rename_i hb
    have hf : serverAccepts.contains (octs (bytes.val.slice a.val e.val)) = false := by
      rw [← b_post]; simpa using hb
    rw [hf, Bool.false_or]
    cases client
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Bool.false_and]
    · simp only [↓reduceIte, Bool.true_and]
      exact is_one_99_spec bytes a e hae he

/-- `parse_body` reads the body `bytes[..e]` of a line that starts with
"SSH-" as `parseIdentBody` does for the side (`client`), within the body. -/
theorem parse_body_spec (bytes : Slice U8) (e : Usize) (client : Bool) (h4 : 4 ≤ e.val)
    (he : e.val ≤ bytes.length) :
    ident.parse_body bytes e client ⦃ r => match r with
      | .Ok i => parseIdentBody (acceptsOf client) ((octs bytes.val).take e.val) =
          .ok (identOf bytes.val i) ∧ IdentIn e.val i
      | .Err er => parseIdentBody (acceptsOf client) ((octs bytes.val).take e.val) =
          .error (errOf bytes.val er) ∧ ErrIn e.val er ⦄ := by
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
    simp only [WP.spec_ok, hnull, ↓reduceIte, errOf, ErrIn, and_true]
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
      simp only [WP.spec_ok, this, ↓reduceIte, errOf, ErrIn, and_true]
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
          simp only [WP.spec_ok, hn, Bool.false_and, Bool.not_false, ↓reduceIte, errOf, ErrIn, and_true]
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
            simp only [WP.spec_ok, hy, hn, Bool.true_and, Bool.not_false, ↓reduceIte, errOf, ErrIn, and_true]
          · rename_i hok2
            have hy2 : (octs (bytes.val.slice (5 + proto_len.val)
                (5 + proto_len.val + software_len.val))).all versionChar = true := by
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hok2
              exact i3_post.mp (by rw [hok2])
            step with accepts_spec bytes 4#usize proto_end client
              (by have : (4#usize).val = 4 := rfl; omega) (by omega)
            rw [hpe] at b_post
            simp only [hy, hy2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h4u : (4#usize).val = 4 := rfl
            split
            · rename_i htwo
              rw [htwo] at b_post
              simp only [WP.spec_ok, ← b_post, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, ?_⟩
              · simp only [identOf, spanOf, hpe, hafter_v, hswe]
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
              · refine ⟨⟨by simp only [h4u, hpe]; omega, by simp only [hpe]; omega⟩,
                  ⟨by simp only [hafter_v, hswe]; omega, by simp only [hswe]; omega⟩, ?_⟩
                intro c hc
                first
                | (cases hc; done)
                | cases hc; exact ⟨by
                  have : software_end.val ≠ e.val := fun h =>
                    ‹¬ software_end = e› (UScalar.eq_of_val_eq h)
                  scalar_tac, le_refl _⟩
            · rename_i htwo
              have hf : (acceptsOf client).contains (octs (bytes.val.slice 4 (4 + proto_len.val))) =
                  false := by rw [← b_post]; exact Bool.eq_false_iff.mpr htwo
              simp only [WP.spec_ok, hf, Bool.not_false, ↓reduceIte, errOf, spanOf, hpe, ErrIn,
                SpanIn, h4u]
              exact ⟨trivial, by omega, by omega⟩

/-! ## Bounds -/

theorem identIn_mono {m n : Nat} (h : m ≤ n) {i : ident.Ident} (hi : IdentIn m i) : IdentIn n i :=
  ⟨⟨hi.1.1, by have := hi.1.2; omega⟩, ⟨hi.2.1.1, by have := hi.2.1.2; omega⟩,
    fun c hc => ⟨(hi.2.2 c hc).1, by have := (hi.2.2 c hc).2; omega⟩⟩

theorem errIn_mono {m n : Nat} (h : m ≤ n) {er : ident.IdentError} (he : ErrIn m er) :
    ErrIn n er := by
  cases er <;> simp only [ErrIn] at he ⊢
  exact ⟨he.1, by have := he.2; omega⟩

/-! ## Slices -/

theorem slice_split (l : List U8) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    l.slice a c = l.slice a b ++ l.slice b c := by
  simp only [List.slice]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop]
  congr 3
  omega

theorem slice_cons (l : List U8) (a c : Nat) (hac : a < c) (hc : c ≤ l.length) :
    l.slice a c = l[a]'(by omega) :: l.slice (a + 1) c := by
  simp only [List.slice]
  rw [List.drop_eq_getElem_cons (by omega)]
  rw [show c - a = (c - (a + 1)) + 1 by omega, List.take_succ_cons]

theorem slice_take_run (l : List U8) (a e k : Nat) (hk : k ≤ e - a) :
    (l.slice a e).take k = l.slice a (a + k) := by
  simp only [List.slice, List.take_take]
  congr 1
  omega

/-- The bytes of a body that starts "SSH-2.0-". -/
theorem head8 (l : List U8) (e : Nat) (he : 8 ≤ e) (hle : e ≤ l.length)
    (hs : startsWithSSH ((octs l).take e) = true)
    (h4 : l[4]'(by omega) = 50#u8) (h5 : l[5]'(by omega) = 46#u8)
    (h6 : l[6]'(by omega) = 48#u8) (h7 : l[7]'(by omega) = 45#u8) :
    (octs l).take e = nm "SSH-2.0-" ++ octs (l.slice 8 e) := by
  rw [startsWithSSH_take] at hs
  have hs4 : (octs l).take 4 = nm "SSH-" := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact hs.2
  match l, (show 8 ≤ l.length by omega) with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest, hle =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h4 h5 h6 h7
    subst h4 h5 h6 h7
    have hn : nm "SSH-" = [83, 83, 72, 45] := by decide
    rw [hn] at hs4
    simp only [octs, List.map_cons, List.take_succ_cons, List.take_zero, List.cons.injEq,
      and_true] at hs4
    obtain ⟨h0, h1, h2, h3⟩ := hs4
    have h8 : nm "SSH-2.0-" = [83, 83, 72, 45, 50, 46, 48, 45] := by decide
    rw [h8]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 8 := ⟨e - 8, by omega⟩
    simp only [octs, List.map_cons, List.take_succ_cons, h0, h1, h2, h3, List.slice,
      List.drop_succ_cons, List.drop_zero, Nat.add_sub_cancel, List.cons_append,
      List.nil_append, List.map_take]
    rfl

/-! ## The quick reading -/

/-- `quick_body` reads only bodies `parseIdentBody` reads as it does, for
any side that accepts "2.0", within the body. -/
theorem quick_body_spec (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length)
    (hs : startsWithSSH ((octs bytes.val).take e.val) = true) :
    ident.quick_body bytes e ⦃ r => ∀ i, r = some i →
      (∀ acc : List Bytes, acc.contains (nm "2.0") = true →
        parseIdentBody acc ((octs bytes.val).take e.val) = .ok (identOf bytes.val i)) ∧
      IdentIn e.val i ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  unfold ident.quick_body
  split
  · simp
  · rename_i h8
    have h8' : 8 ≤ e.val := by scalar_tac
    step
    split
    · rename_i h4
      step
      split
      · rename_i h5
        step
        split
        · rename_i h6
          step
          split
          · rename_i h7
            have hhead := head8 bytes.val e.val h8' (by omega) hs
              (by simp_all) (by simp_all) (by simp_all) (by simp_all)
            step
            step with run_spec ident.VersionChar.Insts.Fictionet_codecAsciiClass
              (fun b => versionChar (oct b)) version_has
            have hcl : CodecInputProofs.cnt (fun b => versionChar (oct b)) s.val ≤ s.val.length :=
              (List.takeWhile_sublist _).length_le
            rw [s_post] at i4_post hcl
            have hsl8 : (bytes.val.slice 8 e.val).length = e.val - 8 := by
              simp [List.slice]; omega
            step
            have hrun : (octs (bytes.val.slice 8 software_end.val)).all versionChar = true := by
              have := version_run (bytes.val.slice 8 e.val)
              rw [← i4_post, slice_take_run _ _ _ _ (by omega)] at this
              rw [software_end_post]
              exact this
            have h20 : spanOf bytes.val { start := 4#usize, «end» := 7#usize } = nm "2.0" := by
              show octs (List.slice 4 7 bytes.val) = nm "2.0"
              have hx : octs (List.slice 4 7 bytes.val) =
                  (((octs bytes.val).take e.val).drop 4).take 3 := by
                simp only [List.slice, ← octs_take, ← octs_drop, List.drop_take, List.take_take]
                congr 3
                omega
              have h8n : nm "SSH-2.0-" = [83, 83, 72, 45, 50, 46, 48, 45] := by decide
              have h2n : nm "2.0" = [50, 46, 48] := by decide
              rw [hx, hhead, h8n, h2n]
              rfl
            have hse : software_end.val = 8 + i4.val := software_end_post
            have h4v : (4#usize).val = 4 := rfl
            have h7v : (7#usize).val = 7 := rfl
            have h8v : (8#usize).val = 8 := rfl
            split
            · rename_i hend
              have hev : software_end.val = e.val := by rw [hend]
              simp only [WP.spec_ok, Option.some.injEq]
              rintro i rfl
              refine ⟨?_, ?_⟩
              · intro acc hacc
                have hq := parseIdentBody_quick acc hacc (octs (bytes.val.slice 8 e.val)) none
                  (by rw [← hev]; exact hrun) (by simp)
                rw [hhead]
                simp only [tailBytes, List.append_nil] at hq
                rw [hq, ← h20, ← hev]
                rfl
              · dsimp only [IdentIn, SpanIn]
                refine ⟨⟨by decide, by omega⟩, ⟨by omega, by omega⟩, fun c hc => by cases hc⟩
            · rename_i hend
              have hlt : software_end.val < e.val := by
                have : software_end.val ≠ e.val := fun h => hend (UScalar.eq_of_val_eq h)
                omega
              step
              split
              · simp
              · rename_i hsp
                have hsp' : bytes.val[software_end.val]'(by omega) = 32#u8 := by
                  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsp
                  simp_all
                step as ⟨start, hst⟩
                step
                step with run_sep ident.NotNul.Insts.Fictionet_codecAsciiClass 0#u8 notnul_has
                step
                split
                · simp
                · rename_i hz
                  have hz' : i6.val = i7.val := by
                    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hz
                    rw [hz]
                  have hnul : (octs (bytes.val.slice start.val e.val)).contains 0 = false := by
                    rw [Bool.eq_false_iff]
                    intro hc
                    rw [contains_iff] at hc
                    rw [s1_post] at i6_post
                    have hlen : (octs (bytes.val.slice start.val e.val)).length =
                        e.val - start.val := by simp [List.slice]; omega
                    have : oct 0#u8 = 0 := rfl
                    rw [this] at i6_post
                    omega
                  simp only [WP.spec_ok, Option.some.injEq]
                  rintro i rfl
                  refine ⟨?_, ?_⟩
                  · intro acc hacc
                    have hq := parseIdentBody_quick acc hacc
                      (octs (bytes.val.slice 8 software_end.val))
                      (some (octs (bytes.val.slice start.val e.val))) hrun
                      (by intro c hc; cases hc; exact hnul)
                    have hsplit : (octs bytes.val).take e.val = nm "SSH-2.0-" ++
                        octs (bytes.val.slice 8 software_end.val) ++
                        tailBytes (some (octs (bytes.val.slice start.val e.val))) := by
                      rw [hhead, slice_split bytes.val 8 software_end.val e.val (by omega)
                        (by omega), slice_cons bytes.val software_end.val e.val hlt (by omega),
                        hsp']
                      have hst' : start.val = software_end.val + 1 := hst
                      simp only [octs, List.map_append, List.map_cons, tailBytes, hst',
                        List.append_assoc]
                      rfl
                    rw [hsplit, hq, ← h20]
                    rfl
                  · dsimp only [IdentIn, SpanIn]
                    refine ⟨⟨by decide, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
                    intro c hc
                    cases hc
                    exact ⟨by omega, le_refl _⟩
          · simp
        · simp
      · simp
    · simp


/-! ## A line, once its LF is found -/

/-- `read_line` reads the line before the LF at `lf` as `readBody` does for
the side (`client`): the identification within the line, and the bytes
after its LF. -/
theorem read_line_spec (mode : ident.IdentMode) (bytes : Slice U8) (lf : Usize) (client : Bool)
    (h : lf.val < bytes.length) :
    ident.read_line mode bytes lf client ⦃ r => match r with
      | .Ok (i, n) => readBody (acceptsOf client) (modeOf mode) ((octs bytes.val).take lf.val)
            ((octs bytes.val).drop (lf.val + 1)) =
          .ok (identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val = lf.val + 1 ∧ IdentIn lf.val i
      | .Err er => readBody (acceptsOf client) (modeOf mode) ((octs bytes.val).take lf.val)
            ((octs bytes.val).drop (lf.val + 1)) = .error (errOf bytes.val er) ∧
          ErrIn lf.val er ⦄ := by
  have hacc : (acceptsOf client).contains (nm "2.0") = true := by cases client <;> decide
  unfold ident.read_line readBody
  step with strip_cr_spec mode bytes lf h
  cases r with
  | Ok e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨hel, hst⟩ := r_post
    rw [hst]
    simp only
    step with starts_ssh_spec bytes e (by omega)
    split
    · rename_i hb
      rw [hb] at b_post
      rw [← b_post]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h4 : 4 ≤ e.val := by
        have := b_post.symm
        rw [startsWithSSH_take] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      step with quick_body_spec bytes e (by omega) b_post.symm
      split
      · step with parse_body_spec bytes e client h4 (by omega)
        split
        · rename_i i _
          obtain ⟨hp, hin⟩ := r1_post
          rw [hp]
          step as ⟨n, hn⟩
          exact ⟨by rw [hn], hn, identIn_mono (by omega) hin⟩
        · rename_i er _
          obtain ⟨hp, hin⟩ := r1_post
          rw [hp]
          simp only [WP.spec_ok]
          exact ⟨trivial, errIn_mono (by omega) hin⟩
      · rename_i _ i
        obtain ⟨hp, hin⟩ := o_post i rfl
        rw [hp _ hacc]
        step as ⟨n, hn⟩
        exact ⟨by rw [hn], hn, identIn_mono (by omega) hin⟩
    · rename_i hb
      have hf : b = false := by simpa using hb
      rw [hf] at b_post
      rw [← b_post]
      simp [WP.spec_ok, errOf, ErrIn]
  | Err er =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have residual :
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (ident.Ident × Usize) (core.convert.FromSame ident.IdentError)
          (.Err er) = ok (.Err er) := by
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    rw [residual]
    simp only at r_post
    rw [r_post]
    simp only [WP.spec_ok]
    refine ⟨trivial, ?_⟩
    cases er
    case VersionNotSupported sp =>
      exfalso
      unfold stripCR at r_post
      split at r_post
      · cases r_post
      · split at r_post <;> cases r_post
    all_goals trivial


/-! ## Reading an identification line -/

/-- `recv_line` reads the line at the front of `bytes` as `readIdentLine`
does for the side (`client`), for every input and every count `scanned` of
front bytes known to hold no LF (0 always qualifies). -/
theorem recv_line_spec (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (client : Bool) (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_line mode bytes scanned client ⦃ r => match r with
      | .Ok (i, n) => readIdentLine (acceptsOf client) (modeOf mode) (octs bytes.val) =
          .ok (identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val ≤ bytes.length ∧ IdentIn bytes.length i
      | .Err er => readIdentLine (acceptsOf client) (modeOf mode) (octs bytes.val) =
          .error (errOf bytes.val er) ∧ ErrIn bytes.length er ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hlen : (octs bytes.val).length = bytes.length := by simp [Slice.length]
  have hmax : ident.MAX_LINE.val = 255 := by simp [ident.MAX_LINE]
  rw [readIdentLine_eq, hlen]
  unfold ident.recv_line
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
  step with find_lf_spec bytes f w hfw hwl as ⟨lf, lf_post⟩
  have h10 : oct 10#u8 = 10 := rfl
  have htw : (octs bytes.val).take 255 = (octs bytes.val).take w.val := by
    rw [List.take_eq_take_iff]; simp only [octs_length]; omega
  have hsl : octs (bytes.val.slice f.val w.val) = ((octs bytes.val).take w.val).drop f.val := by
    simp only [List.slice, ← octs_take, ← octs_drop, List.drop_take]
  have htl : ((octs bytes.val).take 255).length = w.val := by
    simp only [List.length_take, octs_length]; omega
  have hK : runBefore 10 ((octs bytes.val).take 255) = lf.val := by
    rw [htw, lf_post, hsl]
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
  rw [hK]
  split
  · rename_i hlw
    have hlv : lf.val = min bytes.length 255 := by rw [hlw]; exact hw
    simp only [hlv, ↓reduceIte]
    split
    · rename_i hm
      have : min bytes.length 255 = 255 := by rw [← hw, hm, hmax]
      simp only [WP.spec_ok, this, ↓reduceIte, errOf, ErrIn, and_true]
    · rename_i hm
      have : ¬ min bytes.length 255 = 255 := by
        intro h; apply hm; apply UScalar.eq_of_val_eq; rw [hw, h, hmax]
      simp only [WP.spec_ok, this, ↓reduceIte, errOf, ErrIn, and_true]
  · rename_i hlw
    have hlv : ¬ lf.val = min bytes.length 255 := by
      intro h; apply hlw; apply UScalar.eq_of_val_eq; omega
    simp only [hlv, ↓reduceIte]
    have hlt : lf.val < bytes.length := by
      have h1 : lf.val ≤ w.val := by rw [← hK, ← htl]; exact hKle
      have h2 : lf.val ≠ w.val := fun h => hlw (UScalar.eq_of_val_eq h)
      omega
    apply WP.spec_mono (read_line_spec mode bytes lf client hlt)
    rintro (⟨i, n⟩ | er) hr
    · obtain ⟨hp, hn, hin⟩ := hr
      exact ⟨hp, by omega, identIn_mono (by omega) hin⟩
    · exact ⟨hr.1, errIn_mono (by omega) hr.2⟩

/-- `recvClientIdent`: for every input and every count `scanned` of front
bytes known to hold no LF (0 always qualifies), `recv_client_ident`
returns, and gives exactly what `recvClientIdent` gives: the
identification's spans and where the bytes after its line start, or the
same error. -/
theorem recv_client_ident_spec (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_client_ident mode bytes scanned ⦃ r => match r with
      | .Ok (i, n) => Ssh.recvClientIdent (modeOf mode) (octs bytes.val) =
          .ok (identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val ≤ bytes.length ∧ IdentIn bytes.length i
      | .Err er => Ssh.recvClientIdent (modeOf mode) (octs bytes.val) =
          .error (errOf bytes.val er) ∧ ErrIn bytes.length er ⦄ := by
  unfold ident.recv_client_ident
  rw [recvClientIdent_eq]
  exact recv_line_spec mode bytes scanned false hscan

/-! ## The client reading the server's lines -/

/-- The server's line at the front of `bytes`: either its identification
line, read as `recvServerIdent` reads it there, or another line, which
`recvServerIdent` skips, keeping it without its CR LF, before reading on
from the next line. -/
theorem recv_server_line_spec (mode : ident.IdentMode) (bytes : Slice U8) (scanned : Usize)
    (hscan : ∀ j, j < scanned.val → bytes.val[j]? ≠ some 10#u8) :
    ident.recv_server_line mode bytes scanned ⦃ r => match r with
      | .Ok (.Ident i n) => recvServerIdent (modeOf mode) (octs bytes.val) =
          .ok ([], identOf bytes.val i, (octs bytes.val).drop n.val) ∧
          n.val ≤ bytes.length ∧ IdentIn bytes.length i
      | .Ok (.Other n) => 0 < n.val ∧ n.val ≤ bytes.length ∧
          runBefore 10 ((octs bytes.val).take (n.val - 1)) = n.val - 1 ∧
          octs bytes.val = (octs bytes.val).take (n.val - 1) ++ 10 :: (octs bytes.val).drop n.val ∧
          recvServerIdent (modeOf mode) (octs bytes.val) =
            (match recvServerIdent (modeOf mode) ((octs bytes.val).drop n.val) with
              | .ok (ls, i, r) => .ok (dropCR ((octs bytes.val).take (n.val - 1)) :: ls, i, r)
              | .error e => .error e)
      | .Err er => recvServerIdent (modeOf mode) (octs bytes.val) = .error (errOf bytes.val er) ∧
          ErrIn bytes.length er ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hlen : (octs bytes.val).length = bytes.length := by simp [Slice.length]
  have htake : (octs bytes.val).take (Slice.len bytes).val = octs bytes.val := by
    rw [Slice.len_val, List.take_of_length_le (by rw [hlen])]
  unfold ident.recv_server_line
  obtain ⟨b, hb0, b_post⟩ := Library.ok_of_spec
    (starts_ssh_spec bytes (Slice.len bytes) (by simp))
  dsimp only
  rw [hb0, bind_ok]
  rw [htake] at b_post
  split
  · rename_i hb
    rw [hb] at b_post
    rw [recvServerIdent_ssh _ _ b_post.symm]
    step with recv_line_spec mode bytes scanned true hscan
    split
    · rename_i _ p
      obtain ⟨i, n⟩ := p
      obtain ⟨hp, hn, hin⟩ := r_post
      show (ok (core.result.Result.Ok (ident.ServerLine.Ident i n)) : Result _) ⦃ _ ⦄
      simp only [WP.spec_ok]
      rw [show acceptsOf true = clientAccepts from rfl] at hp
      rw [hp]
      exact ⟨rfl, hn, hin⟩
    · rename_i er _
      obtain ⟨hp, hin⟩ := r_post
      simp only [WP.spec_ok]
      rw [show acceptsOf true = clientAccepts from rfl] at hp
      rw [hp]
      exact ⟨rfl, hin⟩
  · rename_i hb
    have hb' : startsWithSSH (octs bytes.val) = false := by
      rw [← b_post]; simpa using hb
    rw [recvServerIdent_other _ _ hb', splitLine_eq]
    have hite : ∀ (c : Prop) [Decidable c] (a b : Usize),
        (if c then (ok a : Result Usize) else ok b) = ok (if c then a else b) := by
      intro c _ a b; split <;> rfl
    simp only [hite, bind_ok]
    have hf : (if scanned < Slice.len bytes then scanned else Slice.len bytes).val =
        min scanned.val bytes.length := by
      split <;> scalar_tac
    generalize hfd : (if scanned < Slice.len bytes then scanned else Slice.len bytes) = f at hf
    have hfl : f.val ≤ (Slice.len bytes).val := by rw [Slice.len_val]; omega
    step with find_lf_spec bytes f (Slice.len bytes) hfl (by rw [Slice.len_val]) as ⟨lf, lf_post⟩
    have h10 : oct 10#u8 = 10 := rfl
    have hsl : octs (bytes.val.slice f.val (Slice.len bytes).val) = (octs bytes.val).drop f.val := by
      rw [Slice.len_val, List.slice, List.take_of_length_le, octs_drop]
      simp only [List.length_drop]; omega
    have hK : runBefore 10 (octs bytes.val) = lf.val := by
      rw [lf_post, hsl]
      apply runBefore_split
      · simp only [octs_length]; omega
      · intro j hj hc
        apply hscan j (by omega)
        have : (octs bytes.val)[j]? = some (oct 10#u8) := by simpa [h10] using hc
        exact (octs_getElem? _ _ _).mp this
    have hKle := runBefore_le 10 (octs bytes.val)
    split
    · rename_i hlw
      have hlv : lf.val = bytes.length := by rw [hlw]; simp
      have hno : ¬ runBefore 10 (octs bytes.val) < (octs bytes.val).length := by
        rw [hK, hlen]; omega
      simp only [hno, ↓reduceIte, WP.spec_ok, errOf, ErrIn, and_true]
    · rename_i hlw
      have hlv : lf.val ≠ bytes.length := fun h => hlw (by
        apply UScalar.eq_of_val_eq; simp [h])
      have hlt : runBefore 10 (octs bytes.val) < (octs bytes.val).length := by
        rw [hK, hlen]; rw [hK] at hKle; rw [hlen] at hKle; omega
      step as ⟨n, hn⟩
      simp only [hlt, ↓reduceIte]
      have hnv : n.val - 1 = runBefore 10 (octs bytes.val) := by omega
      rw [hnv]
      refine ⟨by omega, by rw [hlen] at hlt; omega, runBefore_take_self 10 _, ?_, ?_⟩
      · rw [show n.val = runBefore 10 (octs bytes.val) + 1 by omega]
        exact runBefore_cut 10 _ hlt
      · rw [show n.val = runBefore 10 (octs bytes.val) + 1 by omega]
        rfl

/-! ## Spans further on -/

theorem take_cut (T R : Bytes) (x : UInt8) (m : Nat) (h : T.length < m) :
    (T ++ x :: R).take m = T ++ x :: R.take (m - T.length - 1) := by
  induction T generalizing m with
  | nil =>
    cases m with
    | zero => simp at h
    | succ m => simp
  | cons b T ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      simp only [List.length_cons] at h
      have e : m + 1 - (T.length + 1) - 1 = m - T.length - 1 := by omega
      rw [List.cons_append, List.take_succ_cons, ih m (by omega), List.length_cons, e]
      rfl

theorem shift_spec (sp : fictionet_codec.parse.Span) (a : Usize)
    (h : sp.start.val ≤ sp.end.val) (hm : sp.end.val + a.val ≤ Usize.max) :
    ident.shift sp a ⦃ sp' => sp'.start.val = sp.start.val + a.val ∧
      sp'.end.val = sp.end.val + a.val ⦄ := by
  unfold ident.shift
  step*

theorem spanOf_drop (l : List U8) (sp : fictionet_codec.parse.Span) (a : Nat)
    (sp' : fictionet_codec.parse.Span) (h1 : sp'.start.val = sp.start.val + a)
    (h2 : sp'.end.val = sp.end.val + a) :
    spanOf (l.drop a) sp = spanOf l sp' := by
  simp only [spanOf, List.slice, List.drop_drop, h1, h2]
  congr 2
  · omega
  · congr 1; omega

/-- The slice from `at` to `at`: no other lines. -/
theorem preamble_empty (l : List U8) (a : Nat) : preambleLines (octs (l.slice a a)) = [] := by
  simp only [List.slice, Nat.sub_self, List.take_zero, octs, List.map_nil]
  rfl

/-- The client reading from byte `at`: where the other lines end, the
identification, and where the bytes after its line start, as
`recvServerIdent` reads the bytes from `at`. -/
theorem recv_server_ident_loop_spec (mode : ident.IdentMode) (bytes : Slice U8) (a : Usize)
    (ha : a.val ≤ bytes.length) :
    ident.recv_server_ident_loop mode bytes a ⦃ r => match r with
      | .Ok (p, i, n) => a.val ≤ p.val ∧ p.val ≤ bytes.length ∧
          recvServerIdent (modeOf mode) ((octs bytes.val).drop a.val) =
            .ok (preambleLines (octs (bytes.val.slice a.val p.val)), identOf bytes.val i,
              (octs bytes.val).drop n.val)
      | .Err er => recvServerIdent (modeOf mode) ((octs bytes.val).drop a.val) =
          .error (errOf bytes.val er) ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hmax : bytes.length ≤ Usize.max := by scalar_tac
  generalize hk : bytes.length - a.val = k
  induction k using Nat.strong_induction_on generalizing a with
  | _ k ih =>
  rw [ident.recv_server_ident_loop]
  split
  · rename_i hlt
    have hlt' : a.val < bytes.length := by simpa [Slice.len_val] using hlt
    step
    have hso : octs s.val = (octs bytes.val).drop a.val := by rw [s_post, octs_drop]
    have hsl : s.length = bytes.length - a.val := s_post1
    step with recv_server_line_spec mode s 0#usize (by intro j hj; simp at hj)
    rw [hso] at r_post
    rcases r with sl | er
    · rcases sl with nx | ⟨i, nx⟩
      · obtain ⟨hpos, hle, hrun, hcut, hrec⟩ := r_post
        simp only
        step as ⟨a1, ha1⟩
        have hdd : ((octs bytes.val).drop a.val).drop nx.val = (octs bytes.val).drop a1.val := by
          rw [List.drop_drop]; congr 1; omega
        apply WP.spec_mono (ih (bytes.length - a1.val) (by omega) a1 (by omega) rfl)
        rintro (⟨p, i, n⟩ | er) h
        · obtain ⟨h1, h2, h3⟩ := h
          refine ⟨by omega, h2, ?_⟩
          rw [hrec, hdd, h3]
          simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
          have hT : ((octs bytes.val).drop a.val).take (nx.val - 1) =
              ((octs bytes.val).drop a.val).take (nx.val - 1) := rfl
          have hTl : (((octs bytes.val).drop a.val).take (nx.val - 1)).length = nx.val - 1 := by
            simp only [List.length_take, List.length_drop, octs_length]; omega
          have hsplit : octs (bytes.val.slice a.val p.val) =
              ((octs bytes.val).drop a.val).take (nx.val - 1) ++
                10 :: octs (bytes.val.slice a1.val p.val) := by
            have hs1 : octs (bytes.val.slice a.val p.val) =
                ((octs bytes.val).drop a.val).take (p.val - a.val) := by
              simp only [List.slice, ← octs_take, ← octs_drop]
            have hs2 : octs (bytes.val.slice a1.val p.val) =
                ((octs bytes.val).drop a1.val).take (p.val - a1.val) := by
              simp only [List.slice, ← octs_take, ← octs_drop]
            rw [hs1, hs2, hcut, ← hdd, take_cut _ _ _ _ (by rw [hTl]; omega), hTl]
            congr 3
            omega
          rw [hsplit, preambleLines_line _ _ (by rw [hrun, hTl])]
        · rw [hrec, hdd, h]
      · obtain ⟨hrec, hle, hin⟩ := r_post
        obtain ⟨⟨hp1, hp2⟩, ⟨hs1, hs2⟩, hc⟩ := hin
        have hsv : s.val = bytes.val.drop a.val := s_post
        have hcomm : ∀ sp, i.comments = some sp → sp.start.val ≤ sp.end.val ∧
            sp.end.val ≤ s.length := hc
        have hfin : ∀ (s1 s2 : fictionet_codec.parse.Span) (cm : Option fictionet_codec.parse.Span)
            (n1 : Usize),
            s1.start.val = i.proto.start.val + a.val → s1.end.val = i.proto.end.val + a.val →
            s2.start.val = i.software.start.val + a.val →
            s2.end.val = i.software.end.val + a.val →
            cm.map (spanOf bytes.val) = i.comments.map (spanOf (bytes.val.drop a.val)) →
            n1.val = a.val + nx.val →
            a.val ≤ a.val ∧ a.val ≤ bytes.length ∧
              recvServerIdent (modeOf mode) ((octs bytes.val).drop a.val) =
                .ok (preambleLines (octs (bytes.val.slice a.val a.val)),
                  identOf bytes.val { proto := s1, software := s2, comments := cm },
                  (octs bytes.val).drop n1.val) := by
          intro s1 s2 cm n1 h1 h2 h3 h4 h5 h6
          refine ⟨le_refl _, by omega, ?_⟩
          rw [hrec, preamble_empty, hsv, h6, List.drop_drop]
          simp only [identOf, h5, spanOf_drop bytes.val i.proto a.val s1 h1 h2,
            spanOf_drop bytes.val i.software a.val s2 h3 h4]
        dsimp only
        cases hci : i.comments with
        | none =>
          simp only [core.option.Option.map_none, bind_ok]
          step with shift_spec i.proto a hp1 (by omega) as ⟨q1, hq1, hq1'⟩
          step with shift_spec i.software a hs1 (by omega) as ⟨q2, hq2, hq2'⟩
          step as ⟨n1, hn1⟩
          exact hfin q1 q2 none n1 hq1 hq1' hq2 hq2' (by rw [hci]; rfl)
            hn1
        | some sp =>
          simp only [core.option.Option.map_some,
            ident.recv_server_ident.closure.Insts.CoreOpsFunctionFnOnceTupleSpanSpan.call_once]
          obtain ⟨hc1, hc2⟩ := hcomm sp hci
          have shifted : (do
              let position ← ident.shift sp a
              ok (some position)) ⦃ cm =>
                cm.map (spanOf bytes.val) = (some sp).map (spanOf (bytes.val.drop a.val)) ⦄ := by
            step with shift_spec sp a hc1 (by omega) as ⟨q, hq, hq'⟩
            simp only [Option.map_some, spanOf_drop bytes.val sp a.val q hq hq']
          step with shifted as ⟨cm, hcm⟩
          step with shift_spec i.proto a hp1 (by omega) as ⟨q1, hq1, hq1'⟩
          step with shift_spec i.software a hs1 (by omega) as ⟨q2, hq2, hq2'⟩
          step as ⟨n1, hn1⟩
          exact hfin q1 q2 cm n1 hq1 hq1' hq2 hq2' (by rw [hci]; exact hcm) hn1
    · obtain ⟨hrec, hin⟩ := r_post
      have hsv : s.val = bytes.val.drop a.val := s_post
      cases er
      case VersionNotSupported sp =>
        simp only [ErrIn, SpanIn] at hin
        step with shift_spec sp a hin.1 (by omega) as ⟨q, hq, hq'⟩
        rw [hrec]
        simp only [errOf, hsv]
        rw [spanOf_drop bytes.val sp a.val q hq hq']
      all_goals
        simp only [WP.spec_ok]
        rw [hrec]
        rfl
  · rename_i hge
    have hav : a.val = bytes.length := by
      have : ¬ a.val < bytes.length := by simpa [Slice.len_val] using hge
      omega
    simp only [WP.spec_ok, errOf]
    rw [hav, ← hbl, ← octs_length, List.drop_length]
    exact recvServerIdent_nil _

/-- The client reader returns the server's preamble, identification and
unconsumed suffix, or the specified error. Preamble bytes are represented
by a span of the caller's input. -/
theorem recv_server_ident_spec (mode : ident.IdentMode) (bytes : Slice U8) :
    ident.recv_server_ident mode bytes ⦃ r => match r with
      | .Ok (p, i, n) => p.val ≤ bytes.length ∧
          recvServerIdent (modeOf mode) (octs bytes.val) =
            .ok (preambleLines (octs (bytes.val.take p.val)), identOf bytes.val i,
              (octs bytes.val).drop n.val)
      | .Err er => recvServerIdent (modeOf mode) (octs bytes.val) =
          .error (errOf bytes.val er) ⦄ := by
  unfold ident.recv_server_ident
  apply WP.spec_mono (recv_server_ident_loop_spec mode bytes 0#usize (by scalar_tac))
  rintro (⟨p, i, n⟩ | er) h
  · simpa [List.slice] using h.2
  · simpa using h

/-! ## Writing the identification line -/

/-- The identification a call of `ident_line` names. -/
def identArgs (proto software : Slice U8) (comments : Option (Slice U8)) : Ssh.Ident :=
  ⟨octs proto.val, octs software.val, comments.map (fun t => octs t.val)⟩

/-- What `ident_line` gives: `out` keeps its length; a line it reports is
an identification that follows the sender rules, written exactly as
`identLine` at the front of `out`; and every identification that follows
them is written when `out` has room for a line of 255 bytes. -/
def LinePost (proto software : Slice U8) (comments : Option (Slice U8)) (out : Slice U8)
    (r : Option Usize) (out' : Slice U8) : Prop :=
  out'.length = out.length ∧
  (∀ n, r = some n → (identArgs proto software comments).SendValid ∧
    (octs out'.val).take n.val = Ssh.identLine (identArgs proto software comments)) ∧
  ((identArgs proto software comments).SendValid → 255 ≤ out.length → r.isSome = true)

/-- No line, for an identification that breaks a sender rule. -/
theorem line_none {proto software : Slice U8} {comments : Option (Slice U8)} {out : Slice U8}
    (h : ¬ (identArgs proto software comments).SendValid) :
    (ok (none, out) : Result (Option Usize × Slice U8)) ⦃ r out' =>
      LinePost proto software comments out r out' ⦄ := by
  simp only [WP.spec_ok, WP.uncurry']
  exact ⟨rfl, fun _ e => (by cases e), fun hv => absurd hv h⟩

/-- No line, for an `out` shorter than 255 bytes. -/
theorem line_short {proto software : Slice U8} {comments : Option (Slice U8)} {out : Slice U8}
    (h : out.length < 255) :
    (ok (none, out) : Result (Option Usize × Slice U8)) ⦃ r out' =>
      LinePost proto software comments out r out' ⦄ := by
  simp only [WP.spec_ok, WP.uncurry']
  exact ⟨rfl, fun _ e => (by cases e), fun _ h255 => absurd h255 (by omega)⟩

/-- `run` reaches the end of its slice exactly when every byte is in its
class. -/
theorem run_all {C : Type} (CI : fictionet_codec.ascii.Class C) (pc : U8 → Bool)
    (hC : ∀ b, CI.has b = ok (pc b)) (s : Slice U8) :
    ident.run CI s ⦃ n => (n.val = s.length ↔ s.val.all pc = true) ⦄ := by
  apply WP.spec_mono (run_spec CI pc hC s)
  intro n hn
  rw [hn, CodecInputProofs.cnt, ← takeWhile_length_iff]

theorem oct_eq_iff (a b : U8) : oct a = oct b ↔ a = b :=
  ⟨oct_inj, fun h => h ▸ rfl⟩

/-- The comments test of `CommentByte` is the sender rule on comments. -/
theorem comment_all_iff (t : List U8) :
    t.all (fun b => (b != 0#u8) && (b != 10#u8)) = true ↔
      (¬ (octs t).contains 0 ∧ ¬ (octs t).contains 10) := by
  have h0 : (0 : UInt8) = oct 0#u8 := rfl
  have h10 : (10 : UInt8) = oct 10#u8 := rfl
  rw [h0, h10]
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem, octs,
    List.mem_map, oct_eq_iff, exists_eq_right]
  constructor
  · intro h
    exact ⟨fun hm => (h _ hm).1 rfl, fun hm => (h _ hm).2 rfl⟩
  · intro ⟨h1, h2⟩ b hb
    exact ⟨fun e => h1 (e ▸ hb), fun e => h2 (e ▸ hb)⟩

/-- A count that is not the slice's length. -/
theorem ne_len {n : Usize} {s : Slice U8} (h : (n != Slice.len s) = true) : n.val ≠ s.length := by
  intro e
  simp only [bne_iff_ne, ne_eq] at h
  exact h (UScalar.eq_of_val_eq (by rw [e, Slice.len_val]))

/-- A count that is the slice's length. -/
theorem eq_len {n : Usize} {s : Slice U8} (h : ¬ (n != Slice.len s) = true) : n.val = s.length := by
  simp only [bne_iff_ne, ne_eq, not_not] at h
  rw [h, Slice.len_val]

/-- `comments_len`: the bytes the comments add to the line, space included,
when they hold no null character or LF and are shorter than a line. -/
theorem comments_len_spec (comments : Option (Slice U8)) :
    ident.comments_len comments ⦃ r => match comments with
      | none => r = some 0#usize
      | some t => (r.isSome = true ↔ (t.length < 255 ∧ ¬ (octs t.val).contains 0 ∧
          ¬ (octs t.val).contains 10)) ∧ ∀ n, r = some n → n.val = t.length + 1 ⦄ := by
  unfold ident.comments_len
  have hmax : ident.MAX_LINE.val = 255 := by simp [ident.MAX_LINE]
  cases comments with
  | none => simp only [WP.spec_ok]
  | some t =>
    dsimp only
    split
    · rename_i hge
      have : t.length ≥ 255 := by scalar_tac
      simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, reduceCtorEq,
        false_implies, implies_true, and_true]
      intro h
      omega
    · rename_i hlt
      have htl : t.length < 255 := by scalar_tac
      step with run_all ident.CommentByte.Insts.Fictionet_codecAsciiClass
        (fun b => (b != 0#u8) && (b != 10#u8))
        (fun b => by
          change (if b != 0#u8 then ok (b != 10#u8) else ok false) = _
          cases b != 0#u8 <;> simp) t as ⟨i1, hi1⟩
      rw [comment_all_iff] at hi1
      split
      · rename_i hne
        simp only [WP.spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, reduceCtorEq,
          false_implies, implies_true, and_true]
        intro ⟨_, hc⟩
        exact ne_len hne (hi1.mpr hc)
      · rename_i heq
        step as ⟨n, hn⟩
        simp only [Option.isSome_some, true_iff, Option.some.injEq]
        refine ⟨⟨htl, hi1.mp (eq_len heq)⟩, ?_⟩
        intro m hm
        rw [← hm, hn, Slice.len_val]

/-- One byte written right after a written prefix of `out`. -/
theorem set_step {out o : Slice U8} {p : List U8} {i : Usize} (x : U8)
    (hv : o.val = p ++ out.val.drop p.length) (hi : i.val = p.length)
    (hl : p.length < out.length) :
    (o.set i x).val = (p ++ [x]) ++ out.val.drop (p ++ [x]).length := by
  rw [Slice.set_val_eq, hv, hi]
  exact set_after p out.val x hl

/-- A slice that is a prefix followed by the rest of `out` has `out`'s length. -/
theorem len_of_prefix {out o : Slice U8} {p : List U8} (hv : o.val = p ++ out.val.drop p.length)
    (hl : p.length ≤ out.length) : o.length = out.length := by
  show o.val.length = out.val.length
  rw [hv, List.length_append, List.length_drop]
  have : out.val.length = out.length := rfl
  omega

/-- A block written right after a written prefix of `out`. -/
theorem setSlice_step {out o : Slice U8} {p : List U8} (s : List U8)
    (hv : o.val = p ++ out.val.drop p.length) (hl : p.length + s.length ≤ out.length) :
    (o.setSlice! p.length s).val = (p ++ s) ++ out.val.drop (p ++ s).length := by
  rw [Slice.setSlice!_val, hv]
  exact setSlice_after p s out.val hl

/-- The line `ident_line` writes before its comments: "SSH-2.0-". -/
def lineHead : List U8 := [83#u8, 83#u8, 72#u8, 45#u8, 50#u8, 46#u8, 48#u8, 45#u8]

theorem octs_lineHead : octs lineHead = nm "SSH-2.0-" := by decide

/-- The line without comments, as written, is `identLine`. -/
theorem line_bytes_none {proto software : Slice U8} (hp : octs proto.val = nm "2.0") :
    octs (((lineHead ++ software.val) ++ [13#u8]) ++ [10#u8]) =
      Ssh.identLine (identArgs proto software none) := by
  simp only [identArgs, hp, identLine_two, Option.map_none, octs_append, octs_lineHead,
    List.append_nil, List.append_assoc]
  rfl

/-- The line with comments, as written, is `identLine`. -/
theorem line_bytes_some {proto software text : Slice U8} (hp : octs proto.val = nm "2.0") :
    octs (((((lineHead ++ software.val) ++ [32#u8]) ++ text.val) ++ [13#u8]) ++ [10#u8]) =
      Ssh.identLine (identArgs proto software (some text)) := by
  simp only [identArgs, hp, identLine_two, Option.map_some, octs_append, octs_lineHead,
    List.append_assoc]
  rfl

/-- The line written at the front of `out`, as `ident_line` returns it. -/
theorem line_some {proto software : Slice U8} {comments : Option (Slice U8)} {out o : Slice U8}
    {total : Usize} (P : List U8) (hv : o.val = P ++ out.val.drop P.length)
    (hP : P.length = total.val) (hroom : total.val ≤ out.length)
    (hvalid : (identArgs proto software comments).SendValid)
    (hline : octs P = Ssh.identLine (identArgs proto software comments)) :
    LinePost proto software comments out (some total) o := by
  have hlo : out.val.length = out.length := rfl
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · show o.val.length = out.length
    rw [hv, List.length_append, List.length_drop]
    omega
  · intro n hn
    simp only [Option.some.injEq] at hn
    refine ⟨hvalid, ?_⟩
    rw [← hn, hv, octs_append, ← hP, List.take_left' (octs_length P), hline]

/-- The bytes the comments add to a line, space included. -/
def tailLen : Option (Slice U8) → Nat
  | none => 0
  | some t => t.length + 1

/-- `identLineSound` and `identLineComplete` for `ident_line`, with
`LinePost`: a line it writes follows the sender rules and is exactly
`identLine` at the front of `out`, and every identification that follows
them is written when `out` has room for a line of 255 bytes. -/
theorem ident_line_spec (proto software : Slice U8) (comments : Option (Slice U8))
    (out : Slice U8) :
    ident.ident_line proto software comments out ⦃ r out' =>
      LinePost proto software comments out r out' ⦄ := by
  have hmax : ident.MAX_LINE.val = 255 := by simp [ident.MAX_LINE]
  have hlenI : (identLine (identArgs proto software comments)).length =
      7 + proto.length + software.length +
        tailLen comments := by
    rw [identLine_length]
    cases comments <;> simp [identArgs, tailLen]
  unfold ident.ident_line
  step with is_two_spec proto 0#usize (Slice.len proto) (by simp) (by simp) as ⟨b, hb⟩
  have hsl : proto.val.slice 0 (Slice.len proto).val = proto.val := by
    simp only [Slice.len_val, List.slice, List.drop_zero, Nat.sub_zero]
    exact List.take_of_length_le (by simp [Slice.length])
  rw [hsl] at hb
  have hpro : b = true ↔ octs proto.val = nm "2.0" := by
    rw [hb]; simp [serverAccepts]
  split
  · rename_i hbt
    have hp : octs proto.val = nm "2.0" := hpro.mp hbt
    have hplen : proto.length = 3 := by
      have := congrArg List.length hp
      simpa [octs_length, nm] using this
    split
    · rename_i hge
      have : software.length ≥ 255 := by scalar_tac
      apply line_none
      intro ⟨_, _, _, hl⟩
      rw [hlenI] at hl
      omega
    · rename_i hlt
      have hswl : software.length < 255 := by scalar_tac
      step with run_all ident.VersionChar.Insts.Fictionet_codecAsciiClass
        (fun b => versionChar (oct b)) version_has software as ⟨i2, hi2⟩
      have hvall : (octs software.val).all versionChar = software.val.all
          (fun b => versionChar (oct b)) := by
        simp only [octs, List.all_map]; rfl
      split
      · rename_i hne
        apply line_none
        intro ⟨_, hv, _, _⟩
        exact ne_len hne (hi2.mpr (by rw [← hvall]; exact hv))
      · rename_i heq
        have hswv : (octs software.val).all versionChar = true := by
          rw [hvall]; exact hi2.mp (eq_len heq)
        step with comments_len_spec comments as ⟨o, ho⟩
        rcases o with _ | tail
        · apply line_none
          intro ⟨_, _, hc, hl⟩
          cases comments with
          | none => simp at ho
          | some t =>
            simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at ho
            apply ho.1
            refine ⟨?_, hc (octs t.val) (by simp [identArgs])⟩
            rw [hlenI] at hl
            simp only [tailLen] at hl
            omega
        · dsimp only
          have htail : tail.val = tailLen comments := by
            cases comments with
            | none => simp only [Option.some.injEq] at ho; rw [ho]; rfl
            | some t => rw [ho.2 tail rfl]; rfl
          have hcomm : ∀ c, (identArgs proto software comments).comments = some c →
              ¬ c.contains 0 ∧ ¬ c.contains 10 := by
            intro c hc
            cases comments with
            | none => simp [identArgs] at hc
            | some t =>
              simp only [identArgs, Option.map_some, Option.some.injEq] at hc
              rw [← hc]
              exact (ho.1.mp (by simp)).2
          have htl : tail.val ≤ 255 := by
            cases comments with
            | none => rw [htail]; simp only [tailLen]; omega
            | some t =>
              have := (ho.1.mp (by simp)).1
              rw [htail]; simp only [tailLen]; omega
          step as ⟨i5, hi5⟩
          step as ⟨total, htot⟩
          have hlineLen : (identLine (identArgs proto software comments)).length = total.val := by
            rw [hlenI, hplen, htot, hi5, Slice.len_val, htail]
          have hvalid : total.val ≤ 255 → (identArgs proto software comments).SendValid := by
            intro h
            exact ⟨by simpa [identArgs] using hp, by simpa [identArgs] using hswv, hcomm,
              by rw [hlineLen]; exact h⟩
          split
          · rename_i hgt
            have : total.val > 255 := by scalar_tac
            apply line_none
            intro ⟨_, _, _, hl⟩
            omega
          · rename_i hle
            have htot255 : total.val ≤ 255 := by scalar_tac
            split
            · rename_i hsmall
              have : out.length < total.val := by scalar_tac
              exact line_short (by omega)
            · rename_i hroom
              have hroom' : total.val ≤ out.length := by scalar_tac
              have hlo : out.val.length = out.length := rfl
              have h10 : 10 ≤ total.val := by omega
              have e0 : out.val = ([] : List U8) ++ out.val.drop ([] : List U8).length := by simp
              step as ⟨out1, h1⟩
              have e1 := set_step 83#u8 e0 (i := 0#usize) (by simp) (by simp; omega)
              rw [← h1] at e1
              step as ⟨out2, h2⟩
              have e2 := set_step 83#u8 e1 (i := 1#usize) (by simp) (by simp; omega)
              rw [← h2] at e2
              step as ⟨out3, h3⟩
              have e3 := set_step 72#u8 e2 (i := 2#usize) (by simp) (by simp; omega)
              rw [← h3] at e3
              step as ⟨out4, h4⟩
              have e4 := set_step 45#u8 e3 (i := 3#usize) (by simp) (by simp; omega)
              rw [← h4] at e4
              step as ⟨out5, h5⟩
              have e5 := set_step 50#u8 e4 (i := 4#usize) (by simp) (by simp; omega)
              rw [← h5] at e5
              step as ⟨out6, h6⟩
              have e6 := set_step 46#u8 e5 (i := 5#usize) (by simp) (by simp; omega)
              rw [← h6] at e6
              step as ⟨out7, h7⟩
              have e7 := set_step 48#u8 e6 (i := 6#usize) (by simp) (by simp; omega)
              rw [← h7] at e7
              step as ⟨out8, h8⟩
              have e8 := set_step 45#u8 e7 (i := 7#usize) (by simp) (by simp; omega)
              rw [← h8] at e8
              have e8' : out8.val = lineHead ++ out.val.drop lineHead.length := e8
              have hl8 : out8.length = out.length := by
                show out8.val.length = out.val.length
                rw [e8', List.length_append, List.length_drop]
                simp only [lineHead, List.length_cons, List.length_nil]
                omega
              have hswl' : software.val.length = software.length := rfl
              step as ⟨swe, hswe⟩
              step as ⟨s, back, hs, hsl', hback⟩
              have hcopy : s.length = software.length := by rw [hsl', hswe, Slice.len_val]; omega
              step as ⟨s1, hs1⟩
              subst s1
              have e9 := setSlice_step software.val e8' (by
                simp only [lineHead, List.length_cons, List.length_nil]; omega)
              have hb9 : back software = out8.setSlice! lineHead.length software.val := by
                rw [hback]; rfl
              rw [← hb9] at e9
              rcases comments with _ | text
              · have htv : tail.val = 0 := by rw [htail]; rfl
                step as ⟨i8, hi8⟩
                have e10 := set_step 13#u8 e9 (i := i8)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out10, h10'⟩
                rw [← h10'] at e10
                step as ⟨i9, hi9⟩
                have e11 := set_step 10#u8 e10 (i := i9)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                have hl10n := len_of_prefix e10 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out11, h11⟩
                rw [← h11] at e11
                exact line_some _ e11
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  hroom' (hvalid htot255) (line_bytes_none hp)
              · have htv : tail.val = text.length + 1 := by rw [htail]; rfl
                have htxl : text.val.length = text.length := rfl
                step as ⟨out10, h10'⟩
                have e10 := set_step 32#u8 e9 (i := swe)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                rw [← h10'] at e10
                step as ⟨i8, hi8⟩
                step as ⟨i10, hi10⟩
                have hl10 : out10.length = out.length := len_of_prefix e10 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨p2, hs2, hsl2, hback1⟩
                rcases p2 with ⟨s2, back1⟩
                dsimp only at hs2 hsl2 hback1 ⊢
                have hcopy2 : s2.length = text.length := by
                  rw [hsl2, hi10, hi8, Slice.len_val]; omega
                step as ⟨s3, hs3⟩
                subst s3
                have e11 := setSlice_step text.val e10 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                have hb11 : back1 text = out10.setSlice!
                    (((lineHead ++ software.val) ++ [32#u8])).length text.val := by
                  rw [hback1]
                  congr 1
                  simp only [lineHead, List.length_append, List.length_cons, List.length_nil]
                  omega
                rw [← hb11] at e11
                step as ⟨i11, hi11⟩
                have e12 := set_step 13#u8 e11 (i := i11)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out12, h12⟩
                rw [← h12] at e12
                step as ⟨i12, hi12⟩
                have e13 := set_step 10#u8 e12 (i := i12)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                have hl12 := len_of_prefix e12 (by
                  simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                step as ⟨out13, h13⟩
                rw [← h13] at e13
                exact line_some _ e13
                  (by simp only [lineHead, List.length_append, List.length_cons,
                    List.length_nil]; omega)
                  hroom' (hvalid htot255) (line_bytes_some hp)
  · rename_i hbf
    apply line_none
    intro ⟨hp, _⟩
    exact hbf (hpro.mpr (by simpa [identArgs] using hp))

#print axioms find_lf_spec
#print axioms recv_client_ident_spec
#print axioms recv_server_line_spec
#print axioms recv_server_ident_loop_spec
#print axioms recv_server_ident_spec
#print axioms comments_len_spec
#print axioms ident_line_spec

end SshIdent
