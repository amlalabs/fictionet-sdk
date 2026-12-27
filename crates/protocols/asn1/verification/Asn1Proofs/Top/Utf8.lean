import Asn1Proofs.Effect.Prim
import Asn1Proofs.Effect.Utf8
import Asn1Proofs.Effect.Check
import Asn1Proofs.Lemmas.Time
import CharsetsProofs.Top.Repertoire

/-!
# The translated UTF8String check meets X.690 8.23.10

UTF8String contents through the same `Check` as `Asn1Prim`, against
`Asn1Spec.StringContent .utf8`: UTF-8 in the fewest octets
(`Asn1Spec.utf8Encode`) of characters of ISO/IEC 10646:2003
(`Charsets.IsUcs`) with no escape sequence (`Asn1Spec.NoEscapeSequence`).
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Utf8

open Classical Asn1Prim Asn1Time

abbrev text_finish_eq := @text_finish_effect

noncomputable section

abbrev UState := Asn1Proofs.Effect.UState

/-- One octet as `Check::utf8` reads it; `none` is its error. -/
def ustep (st : UState) (b : Nat) : Option UState :=
  ustepWith Charsets.isUcs st b

/-- Octets one after another through `ustep`. -/
def urun : UState → List Nat → Option UState
  | st, [] => some st
  | st, b :: bs => match ustep st b with
    | none => none
    | some st' => urun st' bs

theorem urun_append : ∀ (st : UState) (A B : List Nat),
    urun st (A ++ B) = (urun st A).bind (fun s => urun s B)
  | st, [], B => rfl
  | st, a :: A, B => by
    simp only [List.cons_append, urun]
    cases ustep st a with
    | none => rfl
    | some s => exact urun_append s A B

theorem urun_snoc (st : UState) (A : List Nat) (b : Nat) :
    urun st (A ++ [b]) = (urun st A).bind (fun s => ustep s b) := by
  rw [urun_append]
  cases urun st A with
  | none => rfl
  | some s =>
    simp only [Option.bind_some, urun]
    cases ustep s b <;> rfl

/-! ## The characters as the spec writes them run through -/

theorem enc1 (e : Bool) (c0 m0 ch : Nat) (h : ch < 0x80) (hf : ¬ (e = true ∧ Final ch)) :
    urun ⟨e, 0, c0, m0⟩ (Asn1Spec.utf8Encode ch) = some ⟨escStep e ch, 0, c0, m0⟩ := by
  have : Asn1Spec.utf8Encode ch = [ch] := by simp [Asn1Spec.utf8Encode, h]
  rw [this]
  have hf' : ¬ (e = true ∧ 0x30 ≤ ch ∧ ch ≤ 0x7E) := hf
  simp only [urun, ustep, ustepWith, ↓reduceIte, show ch < 128 by omega, hf']

theorem enc2 (e : Bool) (c0 m0 ch : Nat) (h1 : 0x80 ≤ ch) (h2 : ch < 0x800)
    (hu : Charsets.IsUcs ch) :
    urun ⟨e, 0, c0, m0⟩ (Asn1Spec.utf8Encode ch) = some ⟨escStep e ch, 0, ch, 128⟩ := by
  have : Asn1Spec.utf8Encode ch = [0xC0 + ch / 64, 0x80 + ch % 64] := by
    simp [Asn1Spec.utf8Encode, show ¬ ch < 0x80 by omega, h2]
  rw [this]
  have hc : (0xC0 + ch / 64) % 32 * 64 + (0x80 + ch % 64) % 64 = ch := by omega
  have hu' : Charsets.isUcs ch = true := (Charsets.isUcs_iff ch).2 hu
  have hf : ¬ (0x30 ≤ ch ∧ ch ≤ 0x7E) := by omega
  simp only [urun, ustep, ustepWith, ↓reduceIte, show ¬ (0xC0 + ch / 64 < 128) by omega,
    show 194 ≤ 0xC0 + ch / 64 ∧ 0xC0 + ch / 64 ≤ 223 from ⟨by omega, by omega⟩,
    show (0x80 + ch % 64) / 64 = 2 by omega, hc, show ¬ ch < 128 by omega, hu', hf,
    one_ne_zero, ne_eq, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false,
    Bool.true_eq_false, and_self, true_and, and_true, ↓reduceIte]

theorem enc3 (e : Bool) (c0 m0 ch : Nat) (h1 : 0x800 ≤ ch) (h2 : ch < 0x10000)
    (hu : Charsets.IsUcs ch) :
    urun ⟨e, 0, c0, m0⟩ (Asn1Spec.utf8Encode ch) = some ⟨escStep e ch, 0, ch, 2048⟩ := by
  have : Asn1Spec.utf8Encode ch = [0xE0 + ch / 4096, 0x80 + ch / 64 % 64, 0x80 + ch % 64] := by
    simp [Asn1Spec.utf8Encode, show ¬ ch < 0x80 by omega, show ¬ ch < 0x800 by omega, h2]
  rw [this]
  have hc : ((0xE0 + ch / 4096) % 16 * 64 + (0x80 + ch / 64 % 64) % 64) * 64 +
      (0x80 + ch % 64) % 64 = ch := by omega
  have hu' : Charsets.isUcs ch = true := (Charsets.isUcs_iff ch).2 hu
  have hf : ¬ (0x30 ≤ ch ∧ ch ≤ 0x7E) := by omega
  simp only [urun, ustep, ustepWith, ↓reduceIte, show ¬ (0xE0 + ch / 4096 < 128) by omega,
    show ¬ (194 ≤ 0xE0 + ch / 4096 ∧ 0xE0 + ch / 4096 ≤ 223) by omega,
    show 224 ≤ 0xE0 + ch / 4096 ∧ 0xE0 + ch / 4096 ≤ 239 from ⟨by omega, by omega⟩,
    show (0x80 + ch / 64 % 64) / 64 = 2 by omega, show (0x80 + ch % 64) / 64 = 2 by omega,
    hc, show ¬ ch < 2048 by omega, hu', hf, show (2 : Nat) - 1 = 1 by rfl, one_ne_zero,
    show (2 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false, not_false_eq_true, false_or,
    or_false, and_false, Bool.true_eq_false, OfNat.ofNat_ne_zero, and_self, true_and, and_true,
    ↓reduceIte]

theorem enc4 (e : Bool) (c0 m0 ch : Nat) (h1 : 0x10000 ≤ ch) (hu : Charsets.IsUcs ch) :
    urun ⟨e, 0, c0, m0⟩ (Asn1Spec.utf8Encode ch) = some ⟨escStep e ch, 0, ch, 65536⟩ := by
  have hb := Asn1Spec.ucs_bound hu
  have : Asn1Spec.utf8Encode ch = [0xF0 + ch / 262144, 0x80 + ch / 4096 % 64,
      0x80 + ch / 64 % 64, 0x80 + ch % 64] := by
    simp [Asn1Spec.utf8Encode, show ¬ ch < 0x80 by omega, show ¬ ch < 0x800 by omega,
      show ¬ ch < 0x10000 by omega]
  rw [this]
  have hc : (((0xF0 + ch / 262144) % 8 * 64 + (0x80 + ch / 4096 % 64) % 64) * 64 +
      (0x80 + ch / 64 % 64) % 64) * 64 + (0x80 + ch % 64) % 64 = ch := by omega
  have hu' : Charsets.isUcs ch = true := (Charsets.isUcs_iff ch).2 hu
  have hf : ¬ (0x30 ≤ ch ∧ ch ≤ 0x7E) := by omega
  simp only [urun, ustep, ustepWith, ↓reduceIte, show ¬ (0xF0 + ch / 262144 < 128) by omega,
    show ¬ (194 ≤ 0xF0 + ch / 262144 ∧ 0xF0 + ch / 262144 ≤ 223) by omega,
    show ¬ (224 ≤ 0xF0 + ch / 262144 ∧ 0xF0 + ch / 262144 ≤ 239) by omega,
    show 240 ≤ 0xF0 + ch / 262144 ∧ 0xF0 + ch / 262144 ≤ 244 from ⟨by omega, by omega⟩,
    show (0x80 + ch / 4096 % 64) / 64 = 2 by omega, show (0x80 + ch / 64 % 64) / 64 = 2 by omega,
    show (0x80 + ch % 64) / 64 = 2 by omega, hc, show ¬ ch < 65536 by omega, hu', hf, one_ne_zero,
    show (3 : Nat) - 1 = 2 by rfl, show (2 : Nat) - 1 = 1 by rfl,
    show (3 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false,
    not_false_eq_true, false_or, or_false, and_false, Bool.true_eq_false, OfNat.ofNat_ne_zero,
    and_self, true_and, and_true, ↓reduceIte]

theorem enc_char (e : Bool) (c0 m0 ch : Nat) (hu : Charsets.IsUcs ch)
    (hf : ¬ (e = true ∧ Final ch)) :
    ∃ c m, urun ⟨e, 0, c0, m0⟩ (Asn1Spec.utf8Encode ch) = some ⟨escStep e ch, 0, c, m⟩ := by
  by_cases h1 : ch < 0x80
  · exact ⟨_, _, enc1 e c0 m0 ch h1 hf⟩
  by_cases h2 : ch < 0x800
  · exact ⟨_, _, enc2 e c0 m0 ch (by omega) h2 hu⟩
  by_cases h3 : ch < 0x10000
  · exact ⟨_, _, enc3 e c0 m0 ch (by omega) h3 hu⟩
  · exact ⟨_, _, enc4 e c0 m0 ch (by omega) hu⟩

theorem urun_encode : ∀ (chars : List Nat) (e : Bool) (c0 m0 : Nat),
    (∀ ch, ch ∈ chars → Charsets.IsUcs ch) →
    (∀ q x r, chars = q ++ x :: r → ¬ (q.foldl escStep e = true ∧ Final x)) →
    ∃ c m, urun ⟨e, 0, c0, m0⟩ (chars.flatMap Asn1Spec.utf8Encode) =
      some ⟨chars.foldl escStep e, 0, c, m⟩
  | [], e, c0, m0, _, _ => ⟨c0, m0, rfl⟩
  | ch :: rest, e, c0, m0, hu, hesc => by
    obtain ⟨c, m, h⟩ := enc_char e c0 m0 ch (hu ch (by simp)) (hesc [] ch rest rfl)
    obtain ⟨c', m', h'⟩ := urun_encode rest (escStep e ch) c m
      (fun x hx => hu x (by simp [hx]))
      (fun q x r hq => by simpa using hesc (ch :: q) x r (by simp [hq]))
    refine ⟨c', m', ?_⟩
    rw [List.flatMap_cons, urun_append, h, Option.bind_some, h']
    rfl

/-! ## The octets run through, as the spec writes them -/

/-- Outcome of a successful lead byte in `ustep`. -/
inductive LeadStep (e : Bool) (c0 m0 b : Nat) (st1 : UState) : Prop where
  | ascii : b < 128 → ¬ (e = true ∧ Final b) → st1 = ⟨escStep e b, 0, c0, m0⟩ →
      LeadStep e c0 m0 b st1
  | two : 194 ≤ b → b ≤ 223 → st1 = ⟨e, 1, b % 32, 128⟩ → LeadStep e c0 m0 b st1
  | three : 224 ≤ b → b ≤ 239 → st1 = ⟨e, 2, b % 16, 2048⟩ → LeadStep e c0 m0 b st1
  | four : 240 ≤ b → b ≤ 244 → st1 = ⟨e, 3, b % 8, 65536⟩ → LeadStep e c0 m0 b st1

theorem lead_inv (e : Bool) (c0 m0 b : Nat) (st1 : UState)
    (h : ustep ⟨e, 0, c0, m0⟩ b = some st1) :
    LeadStep e c0 m0 b st1 := by
  simp only [ustep, ustepWith, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try cases h)
  · exact .ascii h1 h2 rfl
  · exact .two h3.1 h3.2 rfl
  · exact .three h4.1 h4.2 rfl
  · exact .four h5.1 h5.2 rfl

theorem cont_inv (e : Bool) (n c m b : Nat) (st1 : UState)
    (h : ustep ⟨e, n + 2, c, m⟩ b = some st1) :
    b / 64 = 2 ∧ st1 = ⟨e, n + 1, c * 64 + b % 64, m⟩ := by
  simp only [ustep, ustepWith, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ↓reduceIte] at h
  split_ifs at h with h1 <;> (try cases h)
  exact ⟨by omega, rfl⟩

/-- Facts learned when the final continuation byte of a UTF-8 character succeeds. -/
structure LastInv (e : Bool) (c m b : Nat) (st1 : UState) : Prop where
  contByte : b / 64 = 2
  notOverlong : ¬ (c * 64 + b % 64 < m)
  isUcs : Charsets.IsUcs (c * 64 + b % 64)
  notFinal : ¬ (e = true ∧ Final (c * 64 + b % 64))
  nextState : st1 = ⟨escStep e (c * 64 + b % 64), 0, c * 64 + b % 64, m⟩

theorem last_inv (e : Bool) (c m b : Nat) (st1 : UState)
    (h : ustep ⟨e, 1, c, m⟩ b = some st1) : LastInv e c m b st1 := by
  simp only [ustep, ustepWith, one_ne_zero, ↓reduceIte] at h
  split_ifs at h with h1 h2 <;> (try cases h)
  simp only [not_or, Bool.eq_false_iff, not_not] at h2
  exact {
    contByte := by omega
    notOverlong := h2.1
    isUcs := (Charsets.isUcs_iff _).1 h2.2.1
    notFinal := h2.2.2
    nextState := rfl
  }

theorem urun_cons (st st' : UState) (b : Nat) (bs : List Nat) (h : urun st (b :: bs) = some st') :
    ∃ s1, ustep st b = some s1 ∧ urun s1 bs = some st' := by
  simp only [urun] at h
  split at h
  · cases h
  · rename_i s1 hs; exact ⟨s1, hs, h⟩

theorem ascii_ucs (c : Nat) (h : c < 128) : Charsets.IsUcs c := by
  unfold Charsets.IsUcs Charsets.Ranges.Mem
  exact ⟨(0, 0x236), by unfold Charsets.Data.assigned40; exact List.Mem.head _, by simp,
    by simp; omega⟩

/-- Decoded character sequence produced by `urun_decode`. -/
structure UrunDecodeOut (B : List Nat) (e : Bool) (st : UState) where
  chars : List Nat
  encEq : B = chars.flatMap Asn1Spec.utf8Encode
  allUcs : ∀ ch, ch ∈ chars → Charsets.IsUcs ch
  noEsc : ∀ q x r, chars = q ++ x :: r → ¬ (q.foldl escStep e = true ∧ Final x)
  escEq : st.esc = chars.foldl escStep e

theorem urun_decode : ∀ (n : Nat) (B : List Nat), B.length = n → ∀ (e : Bool) (c0 m0 : Nat)
    (st : UState), urun ⟨e, 0, c0, m0⟩ B = some st → st.need = 0 →
    Nonempty (UrunDecodeOut B e st) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB e c0 m0 st hrun hneed
  match B, hB, hrun with
  | [], _, hrun =>
    simp only [urun, Option.some.injEq] at hrun
    subst hrun
    exact ⟨{
      chars := [], encEq := rfl, allUcs := by simp
      noEsc := fun q x r h => by simp at h, escEq := rfl
    }⟩
  | b0 :: B1, hB, hrun =>
    obtain ⟨s1, h1, hr1⟩ := urun_cons _ _ _ _ hrun
    have hesc_cons : ∀ (ch : Nat) (chars : List Nat) (e' : Bool), e' = escStep e ch →
        ¬ (e = true ∧ Final ch) →
        (∀ q x r, chars = q ++ x :: r → ¬ (q.foldl escStep e' = true ∧ Final x)) →
        ∀ q x r, ch :: chars = q ++ x :: r → ¬ (q.foldl escStep e = true ∧ Final x) := by
      intro ch chars e' he' hf hrest q x r hq
      cases q with
      | nil => simp only [List.nil_append, List.cons.injEq] at hq; obtain ⟨rfl, _⟩ := hq; simpa using hf
      | cons y q =>
        simp only [List.cons_append, List.cons.injEq] at hq
        obtain ⟨rfl, hq⟩ := hq
        simpa [List.foldl_cons, ← he'] using hrest q x r hq
    cases lead_inv e c0 m0 b0 s1 h1 with
    | ascii hb hf hst1 =>
      subst hst1
      obtain ⟨dec1⟩ := ih B1.length (by simp at hB; omega) B1 rfl _ _ _ st hr1 hneed
      exact ⟨{
        chars := b0 :: dec1.chars
        encEq := by rw [List.flatMap_cons, ← dec1.encEq]; simp [Asn1Spec.utf8Encode, show b0 < 0x80 by omega]
        allUcs := fun ch hch => by
          simp only [List.mem_cons] at hch
          rcases hch with rfl | hch
          · exact ascii_ucs ch hb
          · exact dec1.allUcs ch hch
        noEsc := hesc_cons b0 dec1.chars _ rfl hf dec1.noEsc
        escEq := by simpa using dec1.escEq
      }⟩
    | two hl1 hl2 hst1 =>
      subst hst1
      match B1, hr1 with
      | [], hr1 => simp only [urun, Option.some.injEq] at hr1; subst hr1; simp at hneed
      | b1 :: B2, hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        have hli := last_inv e _ _ _ _ h2
        have hc1 := hli.contByte; have hmin := hli.notOverlong
        rw [hli.nextState] at hr2
        obtain ⟨dec2⟩ := ih B2.length (by simp at hB; omega) B2 rfl _ _ _ st hr2 hneed
        exact ⟨{
          chars := (b0 % 32 * 64 + b1 % 64) :: dec2.chars
          encEq := by
            rw [List.flatMap_cons, ← dec2.encEq]
            have : Asn1Spec.utf8Encode (b0 % 32 * 64 + b1 % 64) = [b0, b1] := by
              simp only [Asn1Spec.utf8Encode, show ¬ (b0 % 32 * 64 + b1 % 64 < 0x80) by omega,
                show b0 % 32 * 64 + b1 % 64 < 0x800 by omega, ↓reduceIte, List.cons.injEq, and_true]
              omega
            rw [this]; rfl
          allUcs := fun ch hch => by
            simp only [List.mem_cons] at hch
            rcases hch with rfl | hch
            · exact hli.isUcs
            · exact dec2.allUcs ch hch
          noEsc := hesc_cons _ dec2.chars _ rfl hli.notFinal dec2.noEsc
          escEq := by simpa using dec2.escEq
        }⟩
    | three hl1 hl2 hst1 =>
      subst hst1
      match B1, hr1 with
      | [], hr1 => simp only [urun, Option.some.injEq] at hr1; subst hr1; simp at hneed
      | [b1], hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨_, rfl⟩ := cont_inv e 0 _ _ _ _ h2
        simp only [urun, Option.some.injEq] at hr2; subst hr2; simp at hneed
      | b1 :: b2 :: B3, hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨hc1, rfl⟩ := cont_inv e 0 _ _ _ _ h2
        obtain ⟨s3, h3, hr3⟩ := urun_cons _ _ _ _ hr2
        have hli := last_inv e _ _ _ _ h3
        have hc2 := hli.contByte; have hmin := hli.notOverlong
        rw [hli.nextState] at hr3
        obtain ⟨dec3⟩ := ih B3.length (by simp at hB; omega) B3 rfl _ _ _ st hr3 hneed
        exact ⟨{
          chars := ((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64) :: dec3.chars
          encEq := by
            rw [List.flatMap_cons, ← dec3.encEq]
            have : Asn1Spec.utf8Encode ((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64) = [b0, b1, b2] := by
              simp only [Asn1Spec.utf8Encode,
                show ¬ ((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64 < 0x80) by omega,
                show ¬ ((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64 < 0x800) by omega,
                show (b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64 < 0x10000 by omega, ↓reduceIte,
                List.cons.injEq, and_true]
              omega
            rw [this]; rfl
          allUcs := fun ch hch => by
            simp only [List.mem_cons] at hch
            rcases hch with rfl | hch
            · exact hli.isUcs
            · exact dec3.allUcs ch hch
          noEsc := hesc_cons _ dec3.chars _ rfl hli.notFinal dec3.noEsc
          escEq := by simpa using dec3.escEq
        }⟩
    | four hl1 hl2 hst1 =>
      subst hst1
      match B1, hr1 with
      | [], hr1 => simp only [urun, Option.some.injEq] at hr1; subst hr1; simp at hneed
      | [b1], hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨_, rfl⟩ := cont_inv e 1 _ _ _ _ h2
        simp only [urun, Option.some.injEq] at hr2; subst hr2; simp at hneed
      | [b1, b2], hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨_, rfl⟩ := cont_inv e 1 _ _ _ _ h2
        obtain ⟨s3, h3, hr3⟩ := urun_cons _ _ _ _ hr2
        obtain ⟨_, rfl⟩ := cont_inv e 0 _ _ _ _ h3
        simp only [urun, Option.some.injEq] at hr3; subst hr3; simp at hneed
      | b1 :: b2 :: b3 :: B4, hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨hc1, rfl⟩ := cont_inv e 1 _ _ _ _ h2
        obtain ⟨s3, h3, hr3⟩ := urun_cons _ _ _ _ hr2
        obtain ⟨hc2, rfl⟩ := cont_inv e 0 _ _ _ _ h3
        obtain ⟨s4, h4, hr4⟩ := urun_cons _ _ _ _ hr3
        have hli := last_inv e _ _ _ _ h4
        have hc3 := hli.contByte; have hmin := hli.notOverlong
        rw [hli.nextState] at hr4
        obtain ⟨dec4⟩ := ih B4.length (by simp at hB; omega) B4 rfl _ _ _ st hr4 hneed
        have hbound := Asn1Spec.ucs_bound hli.isUcs
        exact ⟨{
          chars := (((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) :: dec4.chars
          encEq := by
            rw [List.flatMap_cons, ← dec4.encEq]
            have : Asn1Spec.utf8Encode (((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) =
                [b0, b1, b2, b3] := by
              simp only [Asn1Spec.utf8Encode,
                show ¬ ((((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) < 0x80) by omega,
                show ¬ ((((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) < 0x800) by omega,
                show ¬ ((((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) < 0x10000) by omega,
                ↓reduceIte, List.cons.injEq, and_true]
              omega
            rw [this]; rfl
          allUcs := fun ch hch => by
            simp only [List.mem_cons] at hch
            rcases hch with rfl | hch
            · exact hli.isUcs
            · exact dec4.allUcs ch hch
          noEsc := hesc_cons _ dec4.chars _ rfl hli.notFinal dec4.noEsc
          escEq := by simpa using dec4.escEq
        }⟩

/-! ## The translated check, one octet at a time -/

abbrev abs := absUtf8

theorem ustep_bound (st st' : UState) (b : Nat) (hb : (st.code + 1) * 64 ^ st.need ≤ 2 ^ 21)
    (hn : st.need ≤ 3) (h : ustep st b = some st') :
    (st'.code + 1) * 64 ^ st'.need ≤ 2 ^ 21 ∧ st'.need ≤ 3 := by
  obtain ⟨e, n, c, m⟩ := st
  simp only at hb hn
  cases n with
  | zero =>
    cases lead_inv e c m b st' h with
    | ascii _ _ hst | two _ _ hst | three _ _ hst | four _ _ hst =>
      subst hst
      simp only [pow_zero, pow_one] at hb ⊢
      omega
  | succ n =>
    cases n with
    | zero =>
      have hli := last_inv e c m b st' h
      rw [hli.nextState]
      simp only [pow_zero, pow_one, zero_add] at hb ⊢
      constructor <;> omega
    | succ n =>
      obtain ⟨hb64, rfl⟩ := cont_inv e n c m b st' h
      have hn' : n = 0 ∨ n = 1 := by omega
      dsimp only
      rcases hn' with rfl | rfl <;> simp only [pow_one, Nat.reducePow, zero_add] at hb ⊢ <;> omega

/-- Outcome of `stepF` preserving `abs`. -/
structure AbsStepOut (t : asn1.Tag) (p : List U8) (s s1 : asn1.Check) (b : U8) where
  s' : asn1.Check
  stepEq : stepF s b = ok s'
  resOk : s'.result = .Ok ()
  base : Base t (p ++ [b]) s'
  absEq : abs s' = abs s1

/-- A step that keeps what `abs` reads of the state `content_byte` leaves. -/
theorem step_abs (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1))
    (htag : s1.tag = s.tag) (hcount : s1.count = s.count) (hfirst : s1.first = s.first)
    (hlast : s1.last = s.last) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → Nonempty (AbsStepOut t p s s1 b)) := by
  have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
  rw [stepF_univ s b hr hcls' r s1 hc]
  constructor
  · intro e he; subst he; exact ⟨_, rfl, rfl⟩
  · intro hr'; subst hr'
    have hb1 : Base t p s1 :=
      ⟨by rw [htag, hb.tag], by rw [hcount, hb.count], fun x hx => by rw [hfirst]; exact hb.first x hx,
        fun x hx => by rw [hlast]; exact hb.last x hx⟩
    obtain ⟨n, hn, hfb⟩ := finish_byte_effect s1 b
    exact ⟨{
      s' := { { s1 with count := n, first := if s1.count.val = 0 then b else s1.first, last := b } with result := .Ok () }
      stepEq := by rw [stepF_univ s b hr hcls' (.Ok ()) s1 hc]; simp only [hfb, bind_tc_ok, bind_ok]
      resOk := rfl
      base := by refine base_snoc t p s1 b n hb1 hn _ ?_ ?_ ?_ ?_ <;> rfl
      absEq := rfl
    }⟩

/-- The start of the UTF-8 reading `Check::new` makes. -/
def u0 : UState := ⟨false, 0, 0, 0⟩

/-- A UTF8String contents octet is refused when the reading so far has no
error and `ustep` refuses it. -/
def ubad (p : List U8) (b : U8) : Prop := ∃ st, urun u0 (p.map (·.val)) = some st ∧ ustep st b.val = none

/-- What `finish` asks: the last character is complete. -/
def UEnd (c : List U8) : Prop := ∃ st, urun u0 (c.map (·.val)) = some st ∧ st.need = 0

/-- Loop invariant for `utf8_run`. -/
structure Utf8Inv (t : asn1.Tag) (p : List U8) (s : asn1.Check) : Prop where
  base : Base t p s
  urunEq : urun u0 (p.map (·.val)) = some (abs s)
  codeBound : (s.code.val + 1) * 64 ^ s.digits.val ≤ 2 ^ 21
  digLe : s.digits.val ≤ 3

theorem utf8_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 12#u32)
    (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood ubad [] c then (if UEnd c then .Ok () else .Err .Charset)
        else .Err .Charset) := by
  obtain ⟨cn⟩ := check_new_effect t
  refine run_eq t c cn.s0 cn.call (Utf8Inv t) ubad .Charset ?_
    { base := base_init t cn.s0 cn.tagEq cn.countEq
      urunEq := by simp [cn.escapeEq, cn.digitsEq, cn.codeEq, cn.minimumEq, abs, absUtf8, u0, urun]
      codeBound := by simp [cn.digitsEq, cn.codeEq]
      digLe := by simp [cn.digitsEq] } cn.resultEq _ ?_
  · intro p s b hinv hr
    have hc' := content_utf8_effect s b (by rw [hinv.base.tag]; exact hn)
    obtain ⟨uo⟩ := utf8_effect Charsets.isUcs CharsetsRepertoire.is_ucs_eq s b hinv.codeBound hinv.digLe
    rw [uo.call] at hc'
    have hst := step_abs t p s b hinv.base hr hcls uo.r uo.s1 hc' uo.tagEq uo.countEq uo.firstEq uo.lastEq
    constructor
    · rintro ⟨st, hst', hbad⟩
      rw [hinv.urunEq] at hst'; cases hst'
      exact hst.1 .Charset (uo.onNone hbad)
    · intro hgood
      cases hus : ustep (abs s) b.val with
      | none => exact absurd ⟨abs s, hinv.urunEq, hus⟩ hgood
      | some st' =>
        obtain ⟨hrok, habs⟩ := uo.onSome st' hus
        obtain ⟨ast⟩ := hst.2 hrok
        have hbd' := ustep_bound (abs s) st' b.val hinv.codeBound hinv.digLe hus
        have habs' : abs ast.s' = st' := by rw [ast.absEq]; exact habs
        refine ⟨ast.s', ast.stepEq, ast.resOk, {
          base := ast.base
          urunEq := by
            rw [List.map_append, List.map_singleton, urun_snoc, hinv.urunEq,
              Option.bind_some, hus, habs']
          codeBound := by rw [← habs'] at hbd'; exact hbd'.1
          digLe := by rw [← habs'] at hbd'; exact hbd'.2
        }⟩
  · intro _ s hinv _
    have hcls' : s.tag.class = .Universal := by rw [hinv.base.tag]; exact hcls
    have hn' : s.tag.number = 12#u32 := by rw [hinv.base.tag]; exact hn
    rw [finish_utf8_effect s hcls' hn', text_finish_effect]
    have hiff : decide (s.digits = 0#u8) = true ↔ UEnd c := by
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact ⟨abs s, hinv.urunEq, by simp [abs, absUtf8, h]⟩
      · rintro ⟨st, hst, h0⟩
        rw [hinv.urunEq] at hst; cases hst
        exact UScalar.eq_of_val_eq (by simpa [abs, absUtf8] using h0)
    by_cases h : UEnd c
    · rw [ite_true_of _ _ (hiff.2 h), ite_true_of _ _ h]
    · rw [ite_false_of _ _ (fun h' => h (hiff.1 h')), ite_false_of _ _ h]

theorem allGood_of_urun (c : List U8) (st : UState) (h : urun u0 (c.map (·.val)) = some st) :
    AllGood ubad [] c := by
  intro q b r hq ⟨st0, h0, hbad⟩
  rw [hq] at h
  simp only [List.nil_append, List.map_append, List.map_cons] at h h0
  rw [urun_append, h0, Option.bind_some] at h
  simp [urun, hbad] at h

theorem utf8_spec (c : List U8) :
    (AllGood ubad [] c ∧ UEnd c) ↔
      ∃ v, Asn1Spec.PrimDecodes (.string .utf8) (c.map fun b => UInt8.ofNat b.val) v := by
  have hpd : ∀ (c : Asn1Spec.Bytes) v, Asn1Spec.PrimDecodes (.string .utf8) c v ↔
      ∃ chars, Asn1Spec.StringContent .utf8 c chars ∧ v = .string .utf8 chars :=
    fun _ _ => Iff.rfl
  simp only [hpd, Asn1Spec.StringContent]
  rw [map_toNat]
  constructor
  · rintro ⟨_, st, hst, h0⟩
    obtain ⟨dec⟩ := urun_decode _ _ rfl false 0 0 st hst h0
    exact ⟨_, dec.chars, ⟨dec.encEq, dec.allUcs, (noEscape_iff dec.chars).2 dec.noEsc⟩, rfl⟩
  · rintro ⟨v, chars, ⟨hc, hu, hne⟩, _⟩
    have he := (noEscape_iff chars).1 hne
    obtain ⟨c', m', h⟩ := urun_encode chars false 0 0 hu (fun q x r hq => he q x r hq)
    rw [← hc] at h
    exact ⟨allGood_of_urun c _ h, _, h, rfl⟩

/-- X.690 8.23.10 and X.680 41, receiver side, for UTF8String contents of a
primitive DER encoding of any length. The translated
contents check, run as `Check::step` runs it and closed with `finish`,
accepts exactly the contents `Asn1Spec.PrimDecodes` gives a value (UTF-8 in
the fewest octets of characters ISO/IEC 10646:2003 allocates, with no
escape sequence), and when it refuses them its error names the rule
`Asn1Spec.PrimError` says they break. -/
theorem utf8_decode_rfc (k : Asn1Spec.PrimKind) (hk : k = .string .utf8)
    (t : asn1.Tag) (hcls : t.class = .Universal) (hnum : t.number.val = k.tagNumber)
    (c : List U8) :
    ∃ r, (do let s ← asn1.Check.new t
             let s ← c.foldlM (fun (s : asn1.Check) (b : U8) => match s.result with
               | .Ok () => do
                 let (r, s') ← asn1.Check.advance_byte s b .Der
                 ok { s' with result := r }
               | .Err _ => ok s) s
             match s.result with
             | .Ok () => asn1.Check.finish s .Der
             | .Err e => ok (.Err e)) = ok r ∧
      (r = .Ok () ↔ ∃ v, Asn1Spec.PrimDecodes k (c.map fun b => UInt8.ofNat b.val) v) ∧
      ∀ e, r = .Err e → ∃ e', Asn1Spec.PrimError k (c.map fun b => UInt8.ofNat b.val) e' ∧
        (match e with
         | .Boolean => e' = .invalidBoolean
         | .Integer => e' = .integerEmpty ∨ e' = .integerNotMinimal
         | .Null => e' = .nullNotEmpty
         | .Bits => e' = .bitStringEmpty ∨ e' = .bitStringUnusedTooLarge ∨
             e' = .bitStringUnusedInEmpty ∨ e' = .bitStringPaddingNotZero ∨
             e' = .bitStringTrailingZero
         | .Oid => e' = .oidEmpty ∨ e' = .oidTruncated ∨ e' = .oidSubidentifierNotMinimal
         | .Charset => e' = .invalidString
         | .Time => e' = .invalidTime
         | _ => False) := by
  subst hk
  exact kind_result _ c _ _ .Charset _ (utf8_spec c) (fun e' he' => he') _
    (utf8_run t hcls (UScalar.eq_of_val_eq hnum) c)

end

#print axioms utf8_decode_rfc

end Asn1Utf8
