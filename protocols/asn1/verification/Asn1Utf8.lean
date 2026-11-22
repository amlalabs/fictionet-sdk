import Asn1Time
import Asn1Ucs

/-!
# The translated UTF8String check meets X.690 8.23.10

UTF8String contents through the same `Check` as `Asn1Prim`, against
`Asn1Spec.StringContent .utf8`: UTF-8 in the fewest octets
(`Asn1Spec.utf8Encode`) of characters of ISO/IEC 10646:2003
(`Charsets.IsUcs`) with no escape sequence (`Asn1Spec.NoEscapeSequence`).

`ustep` reads one octet the way `Check::utf8` does; the proof runs the
translated check against it, then it against the spec.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Utf8

open Classical Asn1Prim Asn1Time

noncomputable section

/-- What `Check::utf8` keeps: the escape-sequence state, the continuation
octets still to come, the code point so far and the smallest code point the
lead octet allows. -/
structure UState where
  esc : Bool
  need : Nat
  code : Nat
  min : Nat

/-- One octet as `Check::utf8` reads it; `none` is its error. -/
def ustep (st : UState) (b : Nat) : Option UState :=
  if st.need = 0 then
    if b < 128 then
      (if st.esc = true ∧ Final b then none else some ⟨escStep st.esc b, 0, st.code, st.min⟩)
    else if 194 ≤ b ∧ b ≤ 223 then some ⟨st.esc, 1, b % 32, 128⟩
    else if 224 ≤ b ∧ b ≤ 239 then some ⟨st.esc, 2, b % 16, 2048⟩
    else if 240 ≤ b ∧ b ≤ 244 then some ⟨st.esc, 3, b % 8, 65536⟩
    else none
  else if b / 64 ≠ 2 then none
  else if st.need = 1 then
    (if st.code * 64 + b % 64 < st.min ∨ ¬ Charsets.IsUcs (st.code * 64 + b % 64) ∨
        (st.esc = true ∧ Final (st.code * 64 + b % 64)) then none
      else some ⟨escStep st.esc (st.code * 64 + b % 64), 0, st.code * 64 + b % 64, st.min⟩)
  else some ⟨st.esc, st.need - 1, st.code * 64 + b % 64, st.min⟩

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
  simp only [urun, ustep, ↓reduceIte, show ch < 128 by omega, hf]

theorem enc2 (e : Bool) (c0 m0 ch : Nat) (h1 : 0x80 ≤ ch) (h2 : ch < 0x800)
    (hu : Charsets.IsUcs ch) :
    urun ⟨e, 0, c0, m0⟩ (Asn1Spec.utf8Encode ch) = some ⟨escStep e ch, 0, ch, 128⟩ := by
  have : Asn1Spec.utf8Encode ch = [0xC0 + ch / 64, 0x80 + ch % 64] := by
    simp [Asn1Spec.utf8Encode, show ¬ ch < 0x80 by omega, h2]
  rw [this]
  have hc : (0xC0 + ch / 64) % 32 * 64 + (0x80 + ch % 64) % 64 = ch := by omega
  have hf : ¬ Final ch := by unfold Final; omega
  simp only [urun, ustep, ↓reduceIte, show ¬ (0xC0 + ch / 64 < 128) by omega,
    show 194 ≤ 0xC0 + ch / 64 ∧ 0xC0 + ch / 64 ≤ 223 from ⟨by omega, by omega⟩,
    show (0x80 + ch % 64) / 64 = 2 by omega, hc, show ¬ ch < 128 by omega, hu, hf,
    one_ne_zero, ne_eq, not_true_eq_false, not_false_eq_true, false_or, or_false, and_false, and_self, true_and, and_true, ↓reduceIte]

theorem enc3 (e : Bool) (c0 m0 ch : Nat) (h1 : 0x800 ≤ ch) (h2 : ch < 0x10000)
    (hu : Charsets.IsUcs ch) :
    urun ⟨e, 0, c0, m0⟩ (Asn1Spec.utf8Encode ch) = some ⟨escStep e ch, 0, ch, 2048⟩ := by
  have : Asn1Spec.utf8Encode ch = [0xE0 + ch / 4096, 0x80 + ch / 64 % 64, 0x80 + ch % 64] := by
    simp [Asn1Spec.utf8Encode, show ¬ ch < 0x80 by omega, show ¬ ch < 0x800 by omega, h2]
  rw [this]
  have hc : ((0xE0 + ch / 4096) % 16 * 64 + (0x80 + ch / 64 % 64) % 64) * 64 +
      (0x80 + ch % 64) % 64 = ch := by omega
  have hf : ¬ Final ch := by unfold Final; omega
  simp only [urun, ustep, ↓reduceIte, show ¬ (0xE0 + ch / 4096 < 128) by omega,
    show ¬ (194 ≤ 0xE0 + ch / 4096 ∧ 0xE0 + ch / 4096 ≤ 223) by omega,
    show 224 ≤ 0xE0 + ch / 4096 ∧ 0xE0 + ch / 4096 ≤ 239 from ⟨by omega, by omega⟩,
    show (0x80 + ch / 64 % 64) / 64 = 2 by omega, show (0x80 + ch % 64) / 64 = 2 by omega,
    hc, show ¬ ch < 2048 by omega, hu, hf, show (2 : Nat) - 1 = 1 by rfl, one_ne_zero,
    show (2 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false, not_false_eq_true, false_or,
    or_false, and_false, OfNat.ofNat_ne_zero, and_self, true_and, and_true, ↓reduceIte]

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
  have hf : ¬ Final ch := by unfold Final; omega
  simp only [urun, ustep, ↓reduceIte, show ¬ (0xF0 + ch / 262144 < 128) by omega,
    show ¬ (194 ≤ 0xF0 + ch / 262144 ∧ 0xF0 + ch / 262144 ≤ 223) by omega,
    show ¬ (224 ≤ 0xF0 + ch / 262144 ∧ 0xF0 + ch / 262144 ≤ 239) by omega,
    show 240 ≤ 0xF0 + ch / 262144 ∧ 0xF0 + ch / 262144 ≤ 244 from ⟨by omega, by omega⟩,
    show (0x80 + ch / 4096 % 64) / 64 = 2 by omega, show (0x80 + ch / 64 % 64) / 64 = 2 by omega,
    show (0x80 + ch % 64) / 64 = 2 by omega, hc, show ¬ ch < 65536 by omega, hu, hf, one_ne_zero,
    show (3 : Nat) - 1 = 2 by rfl, show (2 : Nat) - 1 = 1 by rfl,
    show (3 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false,
    not_false_eq_true, false_or, or_false, and_false, OfNat.ofNat_ne_zero, and_self, true_and, and_true, ↓reduceIte]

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

theorem lead_inv (e : Bool) (c0 m0 b : Nat) (st1 : UState)
    (h : ustep ⟨e, 0, c0, m0⟩ b = some st1) :
    (b < 128 ∧ ¬ (e = true ∧ Final b) ∧ st1 = ⟨escStep e b, 0, c0, m0⟩) ∨
    (194 ≤ b ∧ b ≤ 223 ∧ st1 = ⟨e, 1, b % 32, 128⟩) ∨
    (224 ≤ b ∧ b ≤ 239 ∧ st1 = ⟨e, 2, b % 16, 2048⟩) ∨
    (240 ≤ b ∧ b ≤ 244 ∧ st1 = ⟨e, 3, b % 8, 65536⟩) := by
  simp only [ustep, ↓reduceIte] at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try cases h)
  · exact Or.inl ⟨h1, h2, rfl⟩
  · exact Or.inr (Or.inl ⟨h3.1, h3.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h5.1, h5.2, rfl⟩))

theorem cont_inv (e : Bool) (n c m b : Nat) (st1 : UState)
    (h : ustep ⟨e, n + 2, c, m⟩ b = some st1) :
    b / 64 = 2 ∧ st1 = ⟨e, n + 1, c * 64 + b % 64, m⟩ := by
  simp only [ustep, show n + 2 ≠ 0 by omega, show n + 2 ≠ 1 by omega, ↓reduceIte] at h
  split_ifs at h with h1 <;> (try cases h)
  exact ⟨by omega, rfl⟩

theorem last_inv (e : Bool) (c m b : Nat) (st1 : UState)
    (h : ustep ⟨e, 1, c, m⟩ b = some st1) :
    b / 64 = 2 ∧ ¬ (c * 64 + b % 64 < m) ∧ Charsets.IsUcs (c * 64 + b % 64) ∧
      ¬ (e = true ∧ Final (c * 64 + b % 64)) ∧
      st1 = ⟨escStep e (c * 64 + b % 64), 0, c * 64 + b % 64, m⟩ := by
  simp only [ustep, one_ne_zero, ↓reduceIte] at h
  split_ifs at h with h1 h2 <;> (try cases h)
  simp only [not_or, not_not] at h2
  exact ⟨by omega, h2.1, h2.2.1, h2.2.2, rfl⟩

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

theorem urun_decode : ∀ (n : Nat) (B : List Nat), B.length = n → ∀ (e : Bool) (c0 m0 : Nat)
    (st : UState), urun ⟨e, 0, c0, m0⟩ B = some st → st.need = 0 →
    ∃ chars, B = chars.flatMap Asn1Spec.utf8Encode ∧ (∀ ch, ch ∈ chars → Charsets.IsUcs ch) ∧
      (∀ q x r, chars = q ++ x :: r → ¬ (q.foldl escStep e = true ∧ Final x)) ∧
      st.esc = chars.foldl escStep e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB e c0 m0 st hrun hneed
  match B, hB, hrun with
  | [], _, hrun =>
    simp only [urun, Option.some.injEq] at hrun
    subst hrun
    exact ⟨[], rfl, by simp, fun q x r h => by simp at h, rfl⟩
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
    rcases lead_inv e c0 m0 b0 s1 h1 with ⟨hb, hf, rfl⟩ | ⟨hl1, hl2, rfl⟩ | ⟨hl1, hl2, rfl⟩ |
      ⟨hl1, hl2, rfl⟩
    · obtain ⟨chars, hc, hu, he, hst⟩ :=
        ih B1.length (by simp at hB; omega) B1 rfl _ _ _ st hr1 hneed
      refine ⟨b0 :: chars, ?_, ?_, hesc_cons b0 chars _ rfl hf he, by simpa using hst⟩
      · rw [List.flatMap_cons, ← hc]; simp [Asn1Spec.utf8Encode, show b0 < 0x80 by omega]
      · intro ch hch; simp only [List.mem_cons] at hch
        rcases hch with rfl | hch
        · exact ascii_ucs ch hb
        · exact hu ch hch
    · match B1, hr1 with
      | [], hr1 =>
        simp only [urun, Option.some.injEq] at hr1; subst hr1; simp at hneed
      | b1 :: B2, hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨hc1, hmin, hu1, hf1, rfl⟩ := last_inv e _ _ _ _ h2
        obtain ⟨chars, hc, hu, he, hst⟩ :=
          ih B2.length (by simp at hB; omega) B2 rfl _ _ _ st hr2 hneed
        refine ⟨(b0 % 32 * 64 + b1 % 64) :: chars, ?_, ?_, hesc_cons _ chars _ rfl hf1 he,
          by simpa using hst⟩
        · rw [List.flatMap_cons, ← hc]
          have : Asn1Spec.utf8Encode (b0 % 32 * 64 + b1 % 64) = [b0, b1] := by
            simp only [Asn1Spec.utf8Encode, show ¬ (b0 % 32 * 64 + b1 % 64 < 0x80) by omega,
              show b0 % 32 * 64 + b1 % 64 < 0x800 by omega, ↓reduceIte, List.cons.injEq, and_true]
            omega
          rw [this]; rfl
        · intro ch hch; simp only [List.mem_cons] at hch
          rcases hch with rfl | hch
          · exact hu1
          · exact hu ch hch
    · match B1, hr1 with
      | [], hr1 =>
        simp only [urun, Option.some.injEq] at hr1; subst hr1; simp at hneed
      | [b1], hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨_, rfl⟩ := cont_inv e 0 _ _ _ _ h2
        simp only [urun, Option.some.injEq] at hr2; subst hr2; simp at hneed
      | b1 :: b2 :: B3, hr1 =>
        obtain ⟨s2, h2, hr2⟩ := urun_cons _ _ _ _ hr1
        obtain ⟨hc1, rfl⟩ := cont_inv e 0 _ _ _ _ h2
        obtain ⟨s3, h3, hr3⟩ := urun_cons _ _ _ _ hr2
        obtain ⟨hc2, hmin, hu1, hf1, rfl⟩ := last_inv e _ _ _ _ h3
        obtain ⟨chars, hc, hu, he, hst⟩ :=
          ih B3.length (by simp at hB; omega) B3 rfl _ _ _ st hr3 hneed
        refine ⟨((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64) :: chars, ?_, ?_,
          hesc_cons _ chars _ rfl hf1 he, by simpa using hst⟩
        · rw [List.flatMap_cons, ← hc]
          have : Asn1Spec.utf8Encode ((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64) = [b0, b1, b2] := by
            simp only [Asn1Spec.utf8Encode,
              show ¬ ((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64 < 0x80) by omega,
              show ¬ ((b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64 < 0x800) by omega,
              show (b0 % 16 * 64 + b1 % 64) * 64 + b2 % 64 < 0x10000 by omega, ↓reduceIte,
              List.cons.injEq, and_true]
            omega
          rw [this]; rfl
        · intro ch hch; simp only [List.mem_cons] at hch
          rcases hch with rfl | hch
          · exact hu1
          · exact hu ch hch
    · match B1, hr1 with
      | [], hr1 =>
        simp only [urun, Option.some.injEq] at hr1; subst hr1; simp at hneed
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
        obtain ⟨hc3, hmin, hu1, hf1, rfl⟩ := last_inv e _ _ _ _ h4
        obtain ⟨chars, hc, hu, he, hst⟩ :=
          ih B4.length (by simp at hB; omega) B4 rfl _ _ _ st hr4 hneed
        have hbound := Asn1Spec.ucs_bound hu1
        refine ⟨(((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) :: chars, ?_, ?_,
          hesc_cons _ chars _ rfl hf1 he, by simpa using hst⟩
        · rw [List.flatMap_cons, ← hc]
          have : Asn1Spec.utf8Encode (((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) =
              [b0, b1, b2, b3] := by
            simp only [Asn1Spec.utf8Encode,
              show ¬ ((((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) < 0x80) by omega,
              show ¬ ((((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) < 0x800) by omega,
              show ¬ ((((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 64 + b3 % 64) < 0x10000) by omega,
              ↓reduceIte, List.cons.injEq, and_true]
            omega
          rw [this]; rfl
        · intro ch hch; simp only [List.mem_cons] at hch
          rcases hch with rfl | hch
          · exact hu1
          · exact hu ch hch

/-! ## The translated check, one octet at a time -/

/-- What `Check` holds for UTF-8. -/
def abs (s : asn1.Check) : UState := ⟨s.escape, s.digits.val, s.code.val, s.minimum.val⟩

theorem cast_small (x : U8) : (UScalar.cast .U32 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (by have := x.bv.isLt; simp at this ⊢; omega)

theorem utf8_lead_eq (b : U8) :
    (194 ≤ b.val ∧ b.val ≤ 223 → ∃ c : U32, c.val = b.val % 32 ∧
      asn1.utf8_lead b = ok (some (1#u8, c, 128#u32))) ∧
    (224 ≤ b.val ∧ b.val ≤ 239 → ∃ c : U32, c.val = b.val % 16 ∧
      asn1.utf8_lead b = ok (some (2#u8, c, 2048#u32))) ∧
    (240 ≤ b.val ∧ b.val ≤ 244 → ∃ c : U32, c.val = b.val % 8 ∧
      asn1.utf8_lead b = ok (some (3#u8, c, 65536#u32))) ∧
    (¬ (194 ≤ b.val ∧ b.val ≤ 223) → ¬ (224 ≤ b.val ∧ b.val ≤ 239) →
      ¬ (240 ≤ b.val ∧ b.val ≤ 244) → asn1.utf8_lead b = ok none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h1 h2 h3 => ?_⟩
  · refine ⟨_, by rw [cast_small, and_mask b 31#u8 5 rfl]; rfl, ?_⟩
    have : ((b >= 194#u8) && (b <= 223#u8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, this, ↓reduceIte, lift, bind_tc_ok, bind_ok]
  · refine ⟨_, by rw [cast_small, and_mask b 15#u8 4 rfl]; rfl, ?_⟩
    have h1 : ((b >= 194#u8) && (b <= 223#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; scalar_tac
    have : ((b >= 224#u8) && (b <= 239#u8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, h1, this, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok, bind_ok]
  · refine ⟨_, by rw [cast_small, and_mask b 7#u8 3 rfl]; rfl, ?_⟩
    have h1 : ((b >= 194#u8) && (b <= 223#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; scalar_tac
    have h2 : ((b >= 224#u8) && (b <= 239#u8)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; scalar_tac
    have : ((b >= 240#u8) && (b <= 244#u8)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, h1, h2, this, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok,
      bind_ok]
  · have e1 : ((b >= 194#u8) && (b <= 223#u8)) = false := by
      rw [Bool.eq_false_iff]; intro h; apply h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; constructor <;> scalar_tac
    have e2 : ((b >= 224#u8) && (b <= 239#u8)) = false := by
      rw [Bool.eq_false_iff]; intro h; apply h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; constructor <;> scalar_tac
    have e3 : ((b >= 240#u8) && (b <= 244#u8)) = false := by
      rw [Bool.eq_false_iff]; intro h; apply h3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; constructor <;> scalar_tac
    simp only [asn1.utf8_lead, e1, e2, e3, Bool.false_eq_true, ↓reduceIte]

theorem and192 (b : U8) : (b &&& 192#u8) = 128#u8 ↔ b.val / 64 = 2 := by
  rw [Asn1Time.eq_iff_val, UScalar.val_and]
  have hb := b.bv.isLt
  have key : ∀ n, n < 256 → ((n &&& 192 = 128) ↔ n / 64 = 2) := by decide +kernel
  exact key b.val (by simpa using hb)

theorem utf8_eq (s : asn1.Check) (b : U8) (hb : (s.code.val + 1) * 64 ^ s.digits.val ≤ 2 ^ 21)
    (hd : s.digits.val ≤ 3) :
    ∃ r s1, asn1.Check.utf8 s b = ok (r, s1) ∧ s1.tag = s.tag ∧ s1.count = s.count ∧
      s1.first = s.first ∧ s1.last = s.last ∧
      (ustep (abs s) b.val = none → r = .Err .Charset) ∧
      (∀ st', ustep (abs s) b.val = some st' → r = .Ok () ∧ abs s1 = st') := by
  by_cases hd0 : s.digits.val = 0
  · have hz : s.digits = 0#u8 := UScalar.eq_of_val_eq (by rw [hd0]; rfl)
    unfold asn1.Check.utf8
    simp only [hz, ↓reduceIte]
    by_cases hlt : b.val < 128
    · have : b < 128#u8 := by scalar_tac
      simp only [this, ↓reduceIte, lift, bind_tc_ok, bind_ok, escape_char_eq,
        core.convert.num.FromU32U8.from_val_eq]
      by_cases hf : s.escape = true ∧ Final b.val
      · have hc : s.escape = true ∧ 48 ≤ b.val ∧ b.val ≤ 126 := by unfold Final at hf; exact hf
        rw [ite_true_of _ _ hc]
        refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun st' h => ?_⟩
        simp [ustep, abs, hd0, hlt, hf] at h
      · have hc : ¬ (s.escape = true ∧ 48 ≤ b.val ∧ b.val ≤ 126) := by unfold Final at hf; exact hf
        rw [ite_false_of _ _ hc]
        refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun st' h => ?_⟩
        · simp [ustep, abs, hd0, hlt, hf] at h
        · simp only [ustep, abs, hd0, hlt, hf, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨rfl, by simp [abs, hd0]⟩
    · have : ¬ b < 128#u8 := by scalar_tac
      simp only [this, ↓reduceIte, bind_tc_ok, bind_ok]
      obtain ⟨l2, l3, l4, l0⟩ := utf8_lead_eq b
      by_cases h2 : 194 ≤ b.val ∧ b.val ≤ 223
      · obtain ⟨c, hcv, hl⟩ := l2 h2
        rw [hl]
        simp only [bind_tc_ok, bind_ok]
        refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun st' h => ?_⟩
        · simp [ustep, abs, hd0, hlt, h2] at h
        · simp only [ustep, abs, hd0, hlt, h2, ↓reduceIte, Option.some.injEq,
            and_self, ite_true, ite_false, true_and, and_true] at h
          subst h
          exact ⟨rfl, by simp [abs, hcv]⟩
      by_cases h3 : 224 ≤ b.val ∧ b.val ≤ 239
      · obtain ⟨c, hcv, hl⟩ := l3 h3
        rw [hl]
        simp only [bind_tc_ok, bind_ok]
        refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun st' h => ?_⟩
        · simp [ustep, abs, hd0, hlt, h2, h3] at h
        · simp only [ustep, abs, hd0, hlt, h2, h3, ↓reduceIte, Option.some.injEq,
            and_self, ite_true, ite_false, true_and, and_true] at h
          subst h
          exact ⟨rfl, by simp [abs, hcv]⟩
      by_cases h4 : 240 ≤ b.val ∧ b.val ≤ 244
      · obtain ⟨c, hcv, hl⟩ := l4 h4
        rw [hl]
        simp only [bind_tc_ok, bind_ok]
        refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun st' h => ?_⟩
        · simp [ustep, abs, hd0, hlt, h2, h3, h4] at h
        · simp only [ustep, abs, hd0, hlt, h2, h3, h4, ↓reduceIte, Option.some.injEq,
            and_self, ite_true, ite_false, true_and, and_true] at h
          subst h
          exact ⟨rfl, by simp [abs, hcv]⟩
      · rw [l0 h2 h3 h4]
        simp only [bind_tc_ok, bind_ok]
        refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun st' h => ?_⟩
        simp [ustep, abs, hd0, hlt, h2, h3, h4] at h
  · have hz : ¬ s.digits = 0#u8 := fun h => hd0 (by rw [h]; rfl)
    have hmax : U32.max = 4294967295 := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    have hcode : s.code.val * 64 + 63 < 2 ^ 21 := by
      have : 64 ≤ 64 ^ s.digits.val := Nat.le_self_pow hd0 64
      have := Nat.mul_le_mul_left (s.code.val + 1) this
      omega
    unfold asn1.Check.utf8
    simp only [hz, ↓reduceIte, lift, bind_tc_ok, bind_ok]
    by_cases hc : b.val / 64 = 2
    · have hne : ¬ ((b &&& 192#u8) != 128#u8) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]; exact (and192 b).2 hc
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hmul := U32.checked_mul_bv_spec s.code 64#u32
      obtain ⟨m, hm, hmv⟩ : ∃ m : U32, U32.checked_mul s.code 64#u32 = some m ∧
          m.val = s.code.val * 64 := by
        split at hmul
        · rename_i z hz; exact ⟨z, hz, by simpa using hmul.2.1⟩
        · simp at hmul; omega
      have hadd := U32.checked_add_bv_spec m (core.convert.num.FromU32U8.from (b &&& 63#u8))
      obtain ⟨a, ha, hav⟩ : ∃ a : U32,
          U32.checked_add m (core.convert.num.FromU32U8.from (b &&& 63#u8)) = some a ∧
          a.val = s.code.val * 64 + b.val % 64 := by
        split at hadd
        · rename_i z hz
          refine ⟨z, hz, ?_⟩
          rw [hadd.2.1, hmv, core.convert.num.FromU32U8.from_val_eq, and_mask b 63#u8 6 rfl]
          rfl
        · simp only [core.convert.num.FromU32U8.from_val_eq, and_mask b 63#u8 6 rfl] at hadd
          omega
      have hsub := U8.checked_sub_bv_spec s.digits 1#u8
      obtain ⟨d, hdd, hdv⟩ : ∃ d : U8, U8.checked_sub s.digits 1#u8 = some d ∧
          d.val = s.digits.val - 1 := by
        split at hsub
        · rename_i z hz; exact ⟨z, hz, by simpa using hsub.2.1⟩
        · simp at hsub; omega
      simp only [hm, ha, hdd, core.option.Option.ok_or, Library.result_branch_ok, bind_tc_ok,
        bind_ok]
      by_cases h1 : s.digits.val = 1
      · have hd0' : ¬ (d != 0#u8) = true := by
          simp only [bne_iff_ne, ne_eq, not_not]; exact UScalar.eq_of_val_eq (by rw [hdv, h1]; rfl)
        simp only [hd0', Bool.false_eq_true, ↓reduceIte]
        have hmin : (a < s.minimum) ↔ s.code.val * 64 + b.val % 64 < s.minimum.val := by
          rw [← hav]; exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
        by_cases hlt : s.code.val * 64 + b.val % 64 < s.minimum.val
        · rw [ite_true_of _ _ (hmin.2 hlt)]
          refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun st' h => ?_⟩
          simp [ustep, abs, h1, hc, hlt] at h
        · rw [ite_false_of _ _ (fun h => hlt (hmin.1 h)), Asn1Ucs.is_ucs_eq]
          simp only [bind_tc_ok, bind_ok]
          by_cases hu : Charsets.IsUcs (s.code.val * 64 + b.val % 64)
          · have hu' : Charsets.isUcs a.val = true := by rw [hav]; exact (Charsets.isUcs_iff _).2 hu
            simp only [hu', ↓reduceIte, escape_char_eq]
            by_cases hf : s.escape = true ∧ Final (s.code.val * 64 + b.val % 64)
            · have hcnd : ({ s with code := a, digits := d } : asn1.Check).escape = true ∧
                  48 ≤ a.val ∧ a.val ≤ 126 := by rw [hav]; unfold Final at hf; exact hf
              rw [ite_true_of _ _ hcnd]
              refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun st' h => ?_⟩
              simp [ustep, abs, h1, hc, hlt, hu, hf] at h
            · have hcnd : ¬ (({ s with code := a, digits := d } : asn1.Check).escape = true ∧
                  48 ≤ a.val ∧ a.val ≤ 126) := by rw [hav]; unfold Final at hf; exact hf
              rw [ite_false_of _ _ hcnd]
              refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun st' h => ?_⟩
              · simp [ustep, abs, h1, hc, hlt, hu, hf] at h
              · simp only [ustep, abs, h1, hc, hlt, hu, hf, one_ne_zero, ↓reduceIte, ne_eq,
                  not_true_eq_false, not_false_eq_true, false_or, or_false, Option.some.injEq] at h
                subst h
                exact ⟨rfl, by simp [abs, hav, hdv, h1]⟩
          · have hu' : Charsets.isUcs a.val = false := by
              rw [hav, Bool.eq_false_iff]; intro h; exact hu ((Charsets.isUcs_iff _).1 h)
            simp only [hu', Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun st' h => ?_⟩
            simp [ustep, abs, h1, hc, hlt, hu] at h
      · have hd0' : (d != 0#u8) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg UScalar.val h
          rw [hdv] at this; simp at this; omega
        simp only [hd0', ↓reduceIte]
        refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun h => ?_, fun st' h => ?_⟩
        · simp [ustep, abs, hd0, h1, hc] at h
        · simp only [ustep, abs, hd0, h1, hc, ↓reduceIte, ne_eq, not_true_eq_false,
            not_false_eq_true, Option.some.injEq] at h
          subst h
          exact ⟨rfl, by simp [abs, hav, hdv]⟩
    · have hne : ((b &&& 192#u8) != 128#u8) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact hc ((and192 b).1 h)
      simp only [hne, ↓reduceIte]
      refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun st' h => ?_⟩
      simp [ustep, abs, hd0, hc] at h

theorem ustep_bound (st st' : UState) (b : Nat) (hb : (st.code + 1) * 64 ^ st.need ≤ 2 ^ 21)
    (hn : st.need ≤ 3) (h : ustep st b = some st') :
    (st'.code + 1) * 64 ^ st'.need ≤ 2 ^ 21 ∧ st'.need ≤ 3 := by
  obtain ⟨e, n, c, m⟩ := st
  simp only at hb hn
  cases n with
  | zero =>
    rcases lead_inv e c m b st' h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp only [pow_zero, pow_one] at hb ⊢ <;> omega
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨_, _, _, _, rfl⟩ := last_inv e c m b st' h
      simp only [pow_zero, pow_one, zero_add] at hb ⊢
      constructor <;> omega
    | succ n =>
      obtain ⟨hb64, rfl⟩ := cont_inv e n c m b st' h
      have hn' : n = 0 ∨ n = 1 := by omega
      dsimp only
      rcases hn' with rfl | rfl <;> simp only [pow_one, Nat.reducePow, zero_add] at hb ⊢ <;> omega

theorem content_utf8 (s : asn1.Check) (b : U8) (hn : s.tag.number = 12#u32) :
    asn1.Check.content_byte s b .Der = asn1.Check.utf8 s b := by
  unfold asn1.Check.content_byte; rw [hn]; rfl

theorem text_finish_eq (a : Bool) :
    asn1.text_finish a = ok (if a then .Ok () else .Err .Charset) := by
  cases a <;> rfl

/-- A step that keeps what `abs` reads of the state `content_byte` leaves. -/
theorem step_abs (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (hlen : p.length < 1048576) (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1))
    (htag : s1.tag = s.tag) (hcount : s1.count = s.count) (hfirst : s1.first = s.first)
    (hlast : s1.last = s.last) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧ Base t (p ++ [b]) s' ∧
        abs s' = abs s1) := by
  have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
  rw [stepF_univ s b hr hcls' r s1 hc]
  constructor
  · intro e he
    subst he
    exact ⟨_, rfl, rfl⟩
  · intro hr'
    subst hr'
    have hb1 : Base t p s1 :=
      ⟨by rw [htag, hb.tag], by rw [hcount, hb.count], fun x hx => by rw [hfirst]; exact hb.first x hx,
        fun x hx => by rw [hlast]; exact hb.last x hx⟩
    obtain ⟨n, hn, hfb⟩ := finish_byte_ok s1 b (by rw [hb1.count]; exact hlen)
    simp only [hfb, bind_tc_ok, bind_ok]
    exact ⟨_, rfl, rfl, by refine base_snoc t p s1 b n hb1 hn _ ?_ ?_ ?_ ?_ <;> rfl, rfl⟩

/-- The start of the UTF-8 reading `Check::new` makes. -/
def u0 : UState := ⟨false, 0, 0, 0⟩

/-- A UTF8String contents octet is refused when the reading so far has no
error and `ustep` refuses it. -/
def ubad (p : List U8) (b : U8) : Prop := ∃ st, urun u0 (p.map (·.val)) = some st ∧ ustep st b.val = none

/-- What `finish` asks: the last character is complete. -/
def UEnd (c : List U8) : Prop := ∃ st, urun u0 (c.map (·.val)) = some st ∧ st.need = 0

theorem utf8_run (t : asn1.Tag) (hcls : t.class = .Universal) (hn : t.number = 12#u32)
    (c : List U8) (hc : c.length ≤ 1048576) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood ubad [] c then (if UEnd c then .Ok () else .Err .Charset)
        else .Err .Charset) := by
  refine run_eq 1048576 t c hc _ rfl
    (fun p s => Base t p s ∧ urun u0 (p.map (·.val)) = some (abs s) ∧
      (s.code.val + 1) * 64 ^ s.digits.val ≤ 2 ^ 21 ∧ s.digits.val ≤ 3) ubad .Charset ?_
    ⟨base_init t _ rfl rfl, rfl, by simp, by simp⟩ rfl _ ?_
  · intro p s b hp ⟨hb, hu, hbd, hd⟩ hr
    have hc' := content_utf8 s b (by rw [hb.tag]; exact hn)
    obtain ⟨r, s1, he, h1, h2, h3, h4, hnone, hsome⟩ := utf8_eq s b hbd hd
    rw [he] at hc'
    have hst := step_abs t p s b hb hr hcls hp r s1 hc' h1 h2 h3 h4
    constructor
    · rintro ⟨st, hst', hbad⟩
      rw [hu] at hst'
      cases hst'
      exact hst.1 .Charset (hnone hbad)
    · intro hgood
      cases hus : ustep (abs s) b.val with
      | none => exact absurd ⟨abs s, hu, hus⟩ hgood
      | some st' =>
        obtain ⟨hrok, habs⟩ := hsome st' hus
        obtain ⟨s', hs1, hs2, hs3, hs4⟩ := hst.2 hrok
        have hbd' := ustep_bound (abs s) st' b.val hbd hd hus
        refine ⟨s', hs1, hs2, hs3, ?_, ?_, ?_⟩
        · rw [List.map_append, List.map_singleton, urun_snoc, hu, Option.bind_some, hus, hs4, habs]
        · have : abs s' = st' := by rw [hs4, habs]
          rw [← this] at hbd'; exact hbd'.1
        · have : abs s' = st' := by rw [hs4, habs]
          rw [← this] at hbd'; exact hbd'.2
  · intro _ s ⟨hb, hu, _, _⟩ _
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    have hn' : s.tag.number = 12#u32 := by rw [hb.tag]; exact hn
    rw [finish_number s hcls', hn']
    change asn1.text_finish (decide (s.digits = 0#u8)) = _
    rw [text_finish_eq]
    have hiff : decide (s.digits = 0#u8) = true ↔ UEnd c := by
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact ⟨abs s, hu, by simp [abs, h]⟩
      · rintro ⟨st, hst, h0⟩
        rw [hu] at hst; cases hst
        exact UScalar.eq_of_val_eq (by simpa [abs] using h0)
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
    obtain ⟨chars, hc, hu, he, _⟩ := urun_decode _ _ rfl false 0 0 st hst h0
    exact ⟨_, chars, ⟨hc, hu, (noEscape_iff chars).2 (fun q x r hq => he q x r hq)⟩, rfl⟩
  · rintro ⟨v, chars, ⟨hc, hu, hne⟩, _⟩
    have he := (noEscape_iff chars).1 hne
    obtain ⟨c', m', h⟩ := urun_encode chars false 0 0 hu (fun q x r hq => he q x r hq)
    rw [← hc] at h
    exact ⟨allGood_of_urun c _ h, _, h, rfl⟩

/-- X.690 8.23.10 and X.680 41, receiver side, for UTF8String contents of a
primitive DER encoding of up to `MAX_INPUT` (1 MiB) octets. The translated
contents check, run as `Check::step` runs it and closed with `finish`,
accepts exactly the contents `Asn1Spec.PrimDecodes` gives a value (UTF-8 in
the fewest octets of characters ISO/IEC 10646:2003 allocates, with no
escape sequence), and when it refuses them its error names the rule
`Asn1Spec.PrimError` says they break. -/
theorem utf8_decode_rfc (k : Asn1Spec.PrimKind) (hk : k = .string .utf8)
    (t : asn1.Tag) (hcls : t.class = .Universal) (hnum : t.number.val = k.tagNumber)
    (c : List U8) (hc : c.length ≤ 1048576) :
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
    (utf8_run t hcls (UScalar.eq_of_val_eq hnum) c hc)

end

#print axioms utf8_decode_rfc

end Asn1Utf8
