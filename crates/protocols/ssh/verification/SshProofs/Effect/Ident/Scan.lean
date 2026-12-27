import Proofs
import SshProofs.Lemmas.Packet
import SshProofs.Lemmas.IdentFacts

/-! # The identification exchange over the translation

`crates/protocols/ssh/src/ident.rs` against RFC 4253 sections 4.2 and 5.1, for the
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

/-- Three bytes at the front of a list of at least three. -/
structure Head3 where
  x0 : U8
  x1 : U8
  x2 : U8
  rest : List U8

def splitHead3 (l : List U8) (h : 3 ≤ l.length) :
    { f : Head3 // l = f.x0 :: f.x1 :: f.x2 :: f.rest } :=
  match hb : l with
  | x0 :: x1 :: x2 :: rest => ⟨{ x0, x1, x2, rest }, rfl⟩
  | [] | [_] | [_, _] => False.elim (by simp at h)

/-- Four bytes at the front of a list of at least four. -/
structure Head4 where
  x0 : U8
  x1 : U8
  x2 : U8
  x3 : U8
  rest : List U8

def splitHead4 (l : List U8) (h : 4 ≤ l.length) :
    { f : Head4 // l = f.x0 :: f.x1 :: f.x2 :: f.x3 :: f.rest } :=
  match hb : l with
  | x0 :: x1 :: x2 :: x3 :: rest => ⟨{ x0, x1, x2, x3, rest }, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] => False.elim (by simp at h)

theorem starts_ssh_spec (bytes : Slice U8) (e : Usize) (he : e.val ≤ bytes.length) :
    ident.starts_ssh bytes 0#usize e ⦃ b => b = startsWithSSH ((octs bytes.val).take e.val) ⦄ := by
  have hs := startsWithSSH_take (octs bytes.val) e.val
  unfold ident.starts_ssh
  rw [hs, ← octs_take, nm_ssh, octs_beq]
  by_cases h4 : 4 ≤ e.val
  · obtain ⟨f, hl⟩ := splitHead4 bytes.val (by simp [Slice.length] at he; omega)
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
  · obtain ⟨f, hl⟩ := splitHead3 (bytes.val.drop a.val) (by simp [Slice.length] at he ⊢; omega)
    have hsl : bytes.val.slice a.val e.val = [f.x0, f.x1, f.x2] := by
      simp only [List.slice, hl, h3, List.take_succ_cons, List.take_zero]
    have hlen : a.val + 3 ≤ bytes.val.length := by simp [Slice.length] at he; omega
    have g : ∀ k (hk : a.val + k < bytes.val.length) x,
        (bytes.val.drop a.val)[k]? = some x → bytes.val[a.val + k] = x := by
      intro k hk x h
      rw [List.getElem?_drop, List.getElem?_eq_getElem hk] at h
      simpa using h
    have g0 : bytes.val[a.val]'(by omega) = f.x0 := g 0 (by omega) f.x0 (by rw [hl]; rfl)
    have g1 : bytes.val[a.val + 1]'(by omega) = f.x1 := g 1 (by omega) f.x1 (by rw [hl]; rfl)
    have g2 : bytes.val[a.val + 2]'(by omega) = f.x2 := g 2 (by omega) f.x2 (by rw [hl]; rfl)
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
  · obtain ⟨f, hl⟩ := splitHead4 (bytes.val.drop a.val) (by simp [Slice.length] at he ⊢; omega)
    have hsl : bytes.val.slice a.val e.val = [f.x0, f.x1, f.x2, f.x3] := by
      simp only [List.slice, hl, h4, List.take_succ_cons, List.take_zero]
    have hlen : a.val + 4 ≤ bytes.val.length := by simp [Slice.length] at he; omega
    have g : ∀ k (hk : a.val + k < bytes.val.length) x,
        (bytes.val.drop a.val)[k]? = some x → bytes.val[a.val + k] = x := by
      intro k hk x h
      rw [List.getElem?_drop, List.getElem?_eq_getElem hk] at h
      simpa using h
    have g0 : bytes.val[a.val]'(by omega) = f.x0 := g 0 (by omega) f.x0 (by rw [hl]; rfl)
    have g1 : bytes.val[a.val + 1]'(by omega) = f.x1 := g 1 (by omega) f.x1 (by rw [hl]; rfl)
    have g2 : bytes.val[a.val + 2]'(by omega) = f.x2 := g 2 (by omega) f.x2 (by rw [hl]; rfl)
    have g3 : bytes.val[a.val + 3]'(by omega) = f.x3 := g 3 (by omega) f.x3 (by rw [hl]; rfl)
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

end SshIdent
