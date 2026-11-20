import Charsets.Prep

/-!
# Facts about string preparation

What the other specifications rely on: the tables of RFC 3454 agree with each
other and with the Unicode 3.2 data; preparation fails exactly on prohibited
code points; matching is symmetric and transitive, and reflexive on the
values that prepare; and the examples RFC 4518 gives.

Preparation is not idempotent in general. `prepare_twice_differs` gives two
cases: a string that starts with a combining mark (2.6.1 adds a SPACE before
it, and "a space is ... the SPACE (U+0020) code point followed by no
combining marks", so the added SPACE is not a space on the next pass), and
numericString handling that removes the space between two Hangul jamo, which
then compose.
-/

namespace Charsets

open Data

/-! ## The tables -/

/-- Table B.2 is in order, so `find?` finds exactly its entries. -/
theorem tableB2_ordered : tableB2.ordered = true := by decide +kernel

/-- The case folding lookup agrees with Table B.2. -/
theorem tableB2_find? (k : Nat) (v : List Nat) :
    tableB2.find? k = some v ↔ (k, v) ∈ tableB2.entries :=
  Paged.find?_eq_some_iff tableB2_ordered k v

/-- No code point is mapped twice in step 2: the list mapped to nothing, the
list mapped to SPACE and the keys of Table B.2 are disjoint. -/
theorem map_tables_disjoint (c : Nat) :
    ¬ (mappedToNothing.Mem c ∧ mappedToSpace.Mem c) ∧
    (∀ v, tableB2.find? c = some v → ¬ mappedToNothing.Mem c ∧ ¬ mappedToSpace.Mem c) := by
  refine ⟨Ranges.disjoint_sound (by decide +kernel) c, ?_⟩
  intro v hv
  have hall : tableB2.entries.all (fun e =>
      !mappedToNothing.contains e.1 && !mappedToSpace.contains e.1) = true := by decide +kernel
  have h := Paged.of_all hall hv
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  constructor
  · intro hm
    rw [(Ranges.contains_iff _ _).2 hm] at h
    exact absurd h.1 (by simp)
  · intro hm
    rw [(Ranges.contains_iff _ _).2 hm] at h
    exact absurd h.2 (by simp)

/-- Every code point up to 10FFFF is in exactly one of: Table A.1
(unassigned), the Unicode 3.2.0 database (assigned), Table C.4
(non-characters), Table C.5 (surrogates). Table A.1 of RFC 3454 is the
complement of the data file the normalization tables come from. -/
theorem unassigned_iff (c : Nat) (h : c ≤ 0x10FFFF) :
    tableA1.Mem c ↔ ¬ assigned32.Mem c ∧ ¬ tableC4.Mem c ∧ ¬ tableC5.Mem c := by
  have hcover : Ranges.covers (tableA1 ++ (assigned32 ++ (tableC4 ++ tableC5))) 2000 0 0x10FFFF
      = true := by decide +kernel
  have hdisjoint : Ranges.disjoint tableA1 (assigned32 ++ (tableC4 ++ tableC5)) = true := by
    decide +kernel
  have hc := Ranges.covers_sound hcover c (Nat.zero_le c) h
  have hd := Ranges.disjoint_sound hdisjoint c
  simp only [Ranges.mem_append] at hc hd
  constructor
  · intro ha
    exact ⟨fun h1 => hd ⟨ha, .inl h1⟩, fun h1 => hd ⟨ha, .inr (.inl h1)⟩,
      fun h1 => hd ⟨ha, .inr (.inr h1)⟩⟩
  · rintro ⟨h1, h2, h3⟩
    rcases hc with hc | hc | hc | hc
    · exact hc
    · exact absurd hc h1
    · exact absurd hc h2
    · exact absurd hc h3

/-- The assigned code points, the non-characters and the surrogates do not
overlap. -/
theorem assigned32_disjoint (c : Nat) :
    ¬ (assigned32.Mem c ∧ (tableC4.Mem c ∨ tableC5.Mem c)) := by
  have hd := Ranges.disjoint_sound (s := assigned32) (t := tableC4 ++ tableC5)
    (by decide +kernel) c
  simpa only [Ranges.mem_append] using hd

/-- Step 4 in one line: a code point is prohibited exactly when Unicode 3.2
does not assign it, or it is private use (C.3), in Table C.8, or REPLACEMENT
CHARACTER. -/
theorem prohibited_iff (c : Nat) (h : c ≤ 0x10FFFF) :
    IsProhibited c ↔ ¬ assigned32.Mem c ∨ tableC3.Mem c ∨ tableC8.Mem c ∨ c = 0xFFFD := by
  have hu := unassigned_iff c h
  have hd := assigned32_disjoint c
  unfold IsProhibited
  constructor
  · rintro (h1 | h1 | h1 | h1 | h1 | h1 | h1)
    · exact .inl (hu.1 h1).1
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inl h1)
    · exact .inl fun ha => hd ⟨ha, .inl h1⟩
    · exact .inl fun ha => hd ⟨ha, .inr h1⟩
    · exact .inr (.inr (.inr h1))
    · omega
  · rintro (h1 | h1 | h1 | h1)
    · by_cases h4 : tableC4.Mem c
      · exact .inr (.inr (.inr (.inl h4)))
      · by_cases h5 : tableC5.Mem c
        · exact .inr (.inr (.inr (.inr (.inl h5))))
        · exact .inl (hu.2 ⟨h1, h4, h5⟩)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inr (.inr (.inr (.inl h1)))))

/-! ## Preparation and matching -/

/-- Preparation fails exactly when the mapped, normalized string holds a
prohibited code point. Every other input prepares. -/
theorem prepare_eq_none_iff (p : Profile) (s : List Nat) :
    prepare p s = none ↔ ∃ c ∈ nfkc (map p.fold s), IsProhibited c := by
  unfold prepare
  split
  · next h =>
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    simp [h]
  · next h =>
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    simp [h]

/-- A value that prepares gives the handled, normalized, mapped string. -/
theorem prepare_eq_some_iff (p : Profile) (s t : List Nat) :
    prepare p s = some t ↔
      (∀ c ∈ nfkc (map p.fold s), ¬ IsProhibited c) ∧
      t = insignificant p.handling (nfkc (map p.fold s)) := by
  unfold prepare
  split
  · next h =>
    simp only [List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨c, hc, hp⟩ := h
    simp only [reduceCtorEq, false_iff, not_and]
    exact fun hall => absurd hp (hall c hc)
  · next h =>
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and] at h
    simp only [Option.some.injEq]
    exact ⟨fun ht => ⟨h, ht.symm⟩, fun ht => ht.2.symm⟩

theorem Match.symm {p : Profile} {a b : List Nat} (h : Match p a b) : Match p b a :=
  let ⟨x, ha, hb⟩ := h
  ⟨x, hb, ha⟩

theorem Match.trans {p : Profile} {a b c : List Nat} (hab : Match p a b) (hbc : Match p b c) :
    Match p a c := by
  obtain ⟨x, ha, hb⟩ := hab
  obtain ⟨y, hb', hc⟩ := hbc
  rw [hb] at hb'
  cases hb'
  exact ⟨x, ha, hc⟩

/-- A value matches itself exactly when it prepares. A value that does not
prepare matches nothing: the assertion is Undefined. -/
theorem match_self_iff (p : Profile) (a : List Nat) : Match p a a ↔ prepare p a ≠ none := by
  unfold Match
  constructor
  · rintro ⟨x, ha, _⟩ hn
    rw [ha] at hn
    cases hn
  · intro h
    cases ha : prepare p a with
    | none => exact absurd ha h
    | some x => exact ⟨x, rfl, rfl⟩

/-- Matching is equality of the prepared strings, where they exist. -/
theorem match_iff (p : Profile) (a b : List Nat) :
    Match p a b ↔ prepare p a = prepare p b ∧ prepare p a ≠ none := by
  unfold Match
  constructor
  · rintro ⟨x, ha, hb⟩
    rw [ha, hb]
    exact ⟨rfl, fun h => by cases h⟩
  · rintro ⟨heq, hne⟩
    cases ha : prepare p a with
    | none => exact absurd ha hne
    | some x => exact ⟨x, rfl, by rw [← heq, ha]⟩

instance (p : Profile) (a b : List Nat) : Decidable (Match p a b) :=
  decidable_of_iff _ (match_iff p a b).symm

/-- On the values that prepare, matching is an equivalence relation. -/
theorem match_equivalence (p : Profile) :
    Equivalence fun a b : { s : List Nat // prepare p s ≠ none } => Match p a.1 b.1 where
  refl a := (match_self_iff p a.1).2 a.2
  symm h := h.symm
  trans h1 h2 := h1.trans h2

/-- The assertion is TRUE exactly when the values match. -/
theorem evaluate_isTrue_iff (p : Profile) (a b : List Nat) :
    evaluate p a b = .isTrue ↔ Match p a b := by
  unfold evaluate Match
  cases prepare p a with
  | none => simp
  | some x =>
    cases prepare p b with
    | none => simp
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        simp
      · constructor
        · intro h
          simp [hxy] at h
        · rintro ⟨z, hx, hy⟩
          cases hx
          cases hy
          exact absurd rfl hxy

/-- The assertion is Undefined exactly when a value fails to prepare. -/
theorem evaluate_undefined_iff (p : Profile) (a b : List Nat) :
    evaluate p a b = .undefined ↔ prepare p a = none ∨ prepare p b = none := by
  unfold evaluate
  cases prepare p a with
  | none => simp
  | some x =>
    cases prepare p b with
    | none => simp
    | some y => by_cases hxy : x = y <;> simp [hxy]

/-! ## The examples of RFC 4518 -/

/-- 2.6.1: "the input strings `foo<SPACE>bar<SPACE><SPACE>`, result in the
output `<SPACE>foo<SPACE><SPACE>bar<SPACE>`"; and a string with no non-space
character gives exactly two SPACEs. -/
theorem space_handling_examples :
    spaceHandling [0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72, 0x20, 0x20] =
      [0x20, 0x66, 0x6F, 0x6F, 0x20, 0x20, 0x62, 0x61, 0x72, 0x20] ∧
    spaceHandling [] = [0x20, 0x20] ∧
    spaceHandling [0x20, 0x20, 0x20] = [0x20, 0x20] := by
  decide +kernel

/-- 2.6.1, substring assertion values: "As an any or final substring, the
same input would result in `foo<SPACE>bar<SPACE>`"; an initial substring
starts with exactly one SPACE and keeps one of its ending spaces; a string
with no non-space character gives exactly one SPACE. -/
theorem substring_handling_examples :
    substringSpaceHandling .any [0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72, 0x20, 0x20] =
      [0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72, 0x20] ∧
    substringSpaceHandling .final [0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72, 0x20, 0x20] =
      [0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72, 0x20] ∧
    substringSpaceHandling .initial [0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72, 0x20, 0x20] =
      [0x20, 0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72, 0x20] ∧
    substringSpaceHandling .final [0x20, 0x20, 0x66] = [0x20, 0x66, 0x20] ∧
    substringSpaceHandling .any [0x66] = [0x66] ∧
    substringSpaceHandling .any [0x20, 0x20] = [0x20] ∧
    substringSpaceHandling .initial [] = [0x20] := by
  decide +kernel

/-- 2.6.2: "removal of spaces from the Form KC string
`<SPACE><SPACE>123<SPACE><SPACE>456<SPACE><SPACE>` would result in the
output string `123456`", and `<SPACE><SPACE><SPACE>` gives the empty string. -/
theorem numeric_handling_examples :
    insignificant .numeric
        [0x20, 0x20, 0x31, 0x32, 0x33, 0x20, 0x20, 0x34, 0x35, 0x36, 0x20, 0x20] =
      [0x31, 0x32, 0x33, 0x34, 0x35, 0x36] ∧
    insignificant .numeric [0x20, 0x20, 0x20] = [] := by
  decide +kernel

/-- 2.6.3: "removal of hyphens and spaces from the Form KC string
`<SPACE><HYPHEN>123<SPACE><SPACE>456<SPACE><HYPHEN>` would result in the
output string `123456`", and `<HYPHEN><HYPHEN><HYPHEN>` gives the empty
string. -/
theorem telephone_handling_examples :
    insignificant .telephone
        [0x20, 0x2D, 0x31, 0x32, 0x33, 0x20, 0x20, 0x34, 0x35, 0x36, 0x20, 0x2D] =
      [0x31, 0x32, 0x33, 0x34, 0x35, 0x36] ∧
    insignificant .telephone [0x2D, 0x2D, 0x2D] = [] := by
  decide +kernel

/-- Case ignore matching on whole values: `Foo  BAR ` and `foo bar` match;
A WITH RING ABOVE, ANGSTROM SIGN and `A` followed by COMBINING RING ABOVE
match (and fold to the small letter); a SOFT HYPHEN and a NO-BREAK SPACE do
not tell values apart; `ab` and `a b` differ. -/
theorem caseIgnore_examples :
    Match .caseIgnore [0x46, 0x6F, 0x6F, 0x20, 0x20, 0x42, 0x41, 0x52, 0x20]
      [0x66, 0x6F, 0x6F, 0x20, 0x62, 0x61, 0x72] ∧
    prepare .caseIgnore [0xC5] = some [0x20, 0xE5, 0x20] ∧
    Match .caseIgnore [0xC5] [0x212B] ∧ Match .caseIgnore [0xC5] [0x41, 0x30A] ∧
    Match .caseIgnore [0x61, 0xAD, 0x62, 0xA0, 0x63] [0x61, 0x62, 0x20, 0x63] ∧
    evaluate .caseIgnore [0x61, 0x62] [0x61, 0x20, 0x62] = .isFalse ∧
    evaluate .caseExact [0x41] [0x61] = .isFalse := by
  decide +kernel

/-- A value holding a private use code point, REPLACEMENT CHARACTER or an
unassigned code point does not prepare, and an assertion on it is Undefined,
even against itself. -/
theorem undefined_examples :
    prepare .caseIgnore [0x61, 0xE000] = none ∧ prepare .caseIgnore [0xFFFD] = none ∧
    prepare .caseIgnore [0x0221] = none ∧
    evaluate .caseIgnore [0xE000] [0xE000] = .undefined := by
  decide +kernel

/-- Preparing a prepared string can change it. A value that starts with a
combining mark gains a SPACE on every pass until the second; numericString
handling lets two Hangul jamo meet and compose. -/
theorem prepare_twice_differs :
    prepare .caseIgnore [0x301, 0x61] = some [0x20, 0x301, 0x61, 0x20] ∧
    prepare .caseIgnore [0x20, 0x301, 0x61, 0x20] = some [0x20, 0x20, 0x301, 0x61, 0x20] ∧
    prepare .numeric [0x1100, 0x20, 0x1161] = some [0x1100, 0x1161] ∧
    prepare .numeric [0x1100, 0x1161] = some [0xAC00] := by
  decide +kernel

/-- Appendix A is "definitive" and is not the Unicode 3.2 data: it lists
094E and 094F, which Unicode 3.2 does not assign (Table A.1), and leaves out
HEBREW POINT METEG 05BD, which has combining class 22. So a SPACE before
05BD counts as a space. -/
theorem combiningMarks_examples :
    combiningMarks.Mem 0x94E ∧ tableA1.Mem 0x94E ∧
    ¬ combiningMarks.Mem 0x5BD ∧ combiningClass 0x5BD = 22 := by
  decide +kernel

end Charsets
