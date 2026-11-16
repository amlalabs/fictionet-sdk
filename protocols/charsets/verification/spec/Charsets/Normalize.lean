import Charsets.Table
import Charsets.Data.Normalization

/-!
# Normalization Form KC of Unicode 3.2

RFC 4518 2.3: "The input string is to be normalized to Unicode Form KC
(compatibility composed) as described in [UAX15]", where [UAX15] is Unicode
Standard Annex #15, Unicode Normalization Forms, Version 3.2.0 (revision 22),
and RFC 4518 2: "The character repertoire of this process is Unicode 3.2."

This file states that form: `nfkc`. References "UAX #15" are to revision 22;
its rule R2 defines Form KC as the compatibility decomposition followed by
canonical composition. The data are the fields of the Unicode Character
Database 3.2.0 in `Charsets.Data.Normalization`.

## One definition is read with its correction

UAX #15 D2 as printed in revision 22 says a character C is blocked from a
starter S when some character B between them is a starter or "has the same
combining class as C". Unicode Corrigendum #5 (Normalization Idempotency,
applicable to versions 3.0.0 to 4.0.1) says the printed text "is not
logically self-consistent" and changes the words to "the same or higher
combining class". The annex's own sample code composes only when the
preceding character has a lower class, which is the corrected wording. The
two wordings differ only on text that is not in canonical order after the
last starter, which the decomposition step never produces; they differ on
`0B47 0300 0B3E`, where the printed wording composes across the accent.
`blocked` uses the corrected wording, and `blocked_example` records the case.
-/

namespace Charsets

open Data

/-! ## Combining classes and decomposition -/

/-- The canonical combining class of a code point (Unicode Character Database
field 3); zero when the database gives none. -/
def combiningClass (c : Nat) : Nat := (combiningClasses.find? c).getD 0

/-- A starter: a character of combining class zero (UAX #15 D1). -/
def isStarter (c : Nat) : Bool := combiningClass c == 0

/-! Hangul syllables decompose by arithmetic (UAX #15 Annex 10; The Unicode
Standard 3.0, 3.11). -/

def hangulSBase : Nat := 0xAC00
def hangulLBase : Nat := 0x1100
def hangulVBase : Nat := 0x1161
def hangulTBase : Nat := 0x11A7
def hangulLCount : Nat := 19
def hangulVCount : Nat := 21
def hangulTCount : Nat := 28
/-- `hangulLCount * hangulVCount * hangulTCount`. -/
def hangulSCount : Nat := 11172

/-- A precomposed Hangul syllable. -/
def isHangulSyllable (c : Nat) : Bool := hangulSBase ≤ c && c < hangulSBase + hangulSCount

/-- The jamo of a Hangul syllable: leading consonant, vowel, and the trailing
consonant when it has one. -/
def hangulDecompose (c : Nat) : List Nat :=
  let i := c - hangulSBase
  let l := hangulLBase + i / (hangulVCount * hangulTCount)
  let v := hangulVBase + i % (hangulVCount * hangulTCount) / hangulTCount
  let t := hangulTBase + i % hangulTCount
  if t = hangulTBase then [l, v] else [l, v, t]

/-- One step of compatibility decomposition: the decomposition mapping of the
character, canonical or compatibility, or the character itself when it has
none. -/
def decomposeStep (c : Nat) : List Nat :=
  if isHangulSyllable c then hangulDecompose c
  else match decompositions.find? c with
    | some (_, mapping) => mapping
    | none => [c]

/-- The compatibility decomposition of a string, before reordering: the
mappings applied until none applies. Mappings of Unicode 3.2 nest three deep,
so three passes reach the end (`decompose_complete`). -/
def decompose (s : List Nat) : List Nat :=
  ((s.flatMap decomposeStep).flatMap decomposeStep).flatMap decomposeStep

/-! ## Canonical ordering (The Unicode Standard 3.0, 3.10; UAX #15 R2) -/

/-- Place `c` at the end of a string held last character first: behind every
trailing character of a higher nonzero class. A starter stays last, and
characters of equal class keep their order. -/
def insertOrdered (c : Nat) : List Nat → List Nat
  | [] => [c]
  | a :: rest =>
    if combiningClass c ≠ 0 ∧ combiningClass c < combiningClass a then a :: insertOrdered c rest
    else c :: a :: rest

/-- Canonical order: each run of non-starters sorted by combining class,
keeping the order of characters of the same class. -/
def reorder (s : List Nat) : List Nat :=
  (s.foldl (fun reversed c => insertOrdered c reversed) []).reverse

/-! ## Canonical composition (UAX #15 D2 to D4, R2) -/

/-- The Hangul syllable two characters compose to: leading consonant and
vowel, or a syllable without trailing consonant and a trailing consonant
(UAX #15 Annex 10). -/
def hangulCompose (a b : Nat) : Option Nat :=
  if hangulLBase ≤ a ∧ a < hangulLBase + hangulLCount ∧
      hangulVBase ≤ b ∧ b < hangulVBase + hangulVCount then
    some (hangulSBase + ((a - hangulLBase) * hangulVCount + (b - hangulVBase)) * hangulTCount)
  else if isHangulSyllable a ∧ (a - hangulSBase) % hangulTCount = 0 ∧
      hangulTBase < b ∧ b < hangulTBase + hangulTCount then
    some (a + (b - hangulTBase))
  else none

/-- The lookup of a pair in `compositionPairs`. -/
def tablePair (a b : Nat) : Option Nat :=
  match compositionPairs.find? a with
  | some seconds => seconds.lookup b
  | none => none

/-- The primary composite of the pair `a`, `b`, if it has one (UAX #15 D3,
D4): a Hangul syllable, or the character whose canonical mapping is the
pair. `tablePair_iff` shows the table holds exactly the canonical
two-character mappings that the Composition Exclusion Table leaves in. -/
def composePair (a b : Nat) : Option Nat :=
  match hangulCompose a b with
  | some p => some p
  | none => tablePair a b

/-- UAX #15 D2, with Corrigendum #5: `c` is blocked from the last starter
when some character between them is a starter or has the same or a higher
combining class. `between` holds the characters between the two. -/
def blocked (between : List Nat) (c : Nat) : Bool :=
  between.any fun b => combiningClass b == 0 || combiningClass c ≤ combiningClass b

/-- The string while it is composed: the characters before the last starter
(last first), the last starter if there is one yet, and the characters after
it (last first). -/
structure Composing where
  before : List Nat
  starter : Option Nat
  after : List Nat

/-- UAX #15 R2, one character `c`: "If C is not blocked from the last starter
L, and it can be primary combined with L, then replace L by the composite
L-C, and remove C." A starter that stays becomes the last starter. -/
def composeStep (st : Composing) (c : Nat) : Composing :=
  let combined := match st.starter with
    | some l => if blocked st.after c then none else composePair l c
    | none => none
  match combined with
  | some p => { st with starter := some p }
  | none =>
    if isStarter c then
      { before := st.after ++ st.starter.toList ++ st.before, starter := some c, after := [] }
    else { st with after := c :: st.after }

/-- Canonical composition of a decomposed, ordered string. -/
def compose (s : List Nat) : List Nat :=
  let st := s.foldl composeStep { before := [], starter := none, after := [] }
  (st.after ++ st.starter.toList ++ st.before).reverse

/-- Normalization Form KC (UAX #15 R2). -/
def nfkc (s : List Nat) : List Nat := compose (reorder (decompose s))

/-! ## The tables agree -/

/-- The decomposition table is in order, so `find?` finds exactly its
entries (`Paged.find?_eq_some_iff`). -/
theorem decompositions_ordered : decompositions.ordered = true := by decide +kernel

theorem compositionPairs_ordered : compositionPairs.ordered = true := by decide +kernel

/-- The Composition Exclusion Table of UAX #15 clause 6 leaves a canonical
mapping in when the character is not listed (script-specifics and characters
added after the composition version, from `CompositionExclusions.txt`), the
mapping has two characters (no singleton) and it starts with a starter. -/
def IsPrimaryComposite (p a b : Nat) : Prop :=
  decompositions.find? p = some (false, [a, b]) ∧ p ∉ listedExclusions ∧ combiningClass a = 0

private theorem lookup_mem {b p : Nat} : ∀ {l : List (Nat × Nat)}, l.lookup b = some p → (b, p) ∈ l
  | [], h => by simp at h
  | (k, v) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · next hk =>
      simp only [beq_iff_eq] at hk
      cases h
      subst hk
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- `compositionPairs` agrees with the decomposition mappings, the listed
exclusions and the combining classes: it gives `p` for the pair `a`, `b`
exactly when `p` is their primary composite. -/
theorem tablePair_iff (a b p : Nat) : tablePair a b = some p ↔ IsPrimaryComposite p a b := by
  constructor
  · intro h
    have hall : compositionPairs.entries.all (fun e => e.2.all fun bp =>
        decompositions.find? bp.2 == some (false, [e.1, bp.1]) &&
        !listedExclusions.contains bp.2 && combiningClass e.1 == 0) = true := by decide +kernel
    unfold tablePair at h
    split at h
    · next seconds hs =>
      have h1 := Paged.of_all hall hs
      have h2 := List.all_eq_true.1 h1 (b, p) (lookup_mem h)
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at h2
      exact ⟨h2.1.1, h2.1.2, h2.2⟩
    · simp at h
  · rintro ⟨hd, hx, hc⟩
    have hall : decompositions.entries.all (fun e =>
        match e.2 with
        | (false, [a, b]) =>
          listedExclusions.contains e.1 || combiningClass a != 0 || tablePair a b == some e.1
        | _ => true) = true := by decide +kernel
    have h1 := Paged.of_all hall hd
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd h1 hx
    · exact absurd hc h1
    · exact h1

/-- The combining class lookup agrees with its table. -/
theorem combiningClasses_ordered : combiningClasses.ordered = true := by decide +kernel

/-- A conjoining jamo that a Hangul syllable decomposes to: a leading
consonant, a vowel or a trailing consonant. -/
def IsJamo (j : Nat) : Prop :=
  (0x1100 ≤ j ∧ j ≤ 0x1112) ∨ (0x1161 ≤ j ∧ j ≤ 0x1175) ∨ (0x11A8 ≤ j ∧ j ≤ 0x11C2)

/-- A jamo has no mapping and is a starter. -/
theorem IsJamo.fixed {j : Nat} (h : IsJamo j) : decomposeStep j = [j] ∧ combiningClass j = 0 := by
  have hall : ((List.range 0xC3).all fun i =>
      decomposeStep (0x1100 + i) == [0x1100 + i] && combiningClass (0x1100 + i) == 0) = true := by
    decide +kernel
  unfold IsJamo at h
  have := List.all_eq_true.1 hall (j - 0x1100) (List.mem_range.2 (by omega))
  rw [show 0x1100 + (j - 0x1100) = j by omega] at this
  simpa using this

/-- The bounds of a Hangul syllable. -/
theorem hangul_bounds {c : Nat} (hs : isHangulSyllable c = true) :
    0xAC00 ≤ c ∧ c < 0xAC00 + 11172 := by
  have hb := Bool.and_eq_true_iff.1 hs
  exact ⟨of_decide_eq_true hb.1, of_decide_eq_true hb.2⟩

/-- A Hangul syllable decomposes to jamo. -/
theorem hangulDecompose_jamo {c : Nat} (hs : isHangulSyllable c = true) :
    ∀ j ∈ hangulDecompose c, IsJamo j := by
  have hc := hangul_bounds hs
  intro j hj
  unfold IsJamo
  simp only [hangulDecompose] at hj
  by_cases ht : hangulTBase + (c - hangulSBase) % hangulTCount = hangulTBase
  · simp only [ht, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hj
    simp only [hangulSBase, hangulLBase, hangulVBase, hangulVCount, hangulTCount] at hj
    omega
  · simp only [ht, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hj
    simp only [hangulSBase, hangulLBase, hangulVBase, hangulTBase, hangulVCount,
      hangulTCount] at hj ht
    omega

/-- A decomposition pass leaves a string of unmapped characters as it is. -/
theorem flatMap_decomposeStep_fixed :
    ∀ l : List Nat, (∀ j ∈ l, decomposeStep j = [j]) → l.flatMap decomposeStep = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hl
    rw [List.flatMap_cons, hl a List.mem_cons_self,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
    rfl

/-- The decomposition of a Hangul syllable is its jamo. -/
theorem decompose_hangul {c : Nat} (hs : isHangulSyllable c = true) :
    decompose [c] = hangulDecompose c := by
  have hstep : ∀ j ∈ hangulDecompose c, decomposeStep j = [j] :=
    fun j hj => (hangulDecompose_jamo hs j hj).fixed.1
  have h1 : decomposeStep c = hangulDecompose c := by simp only [decomposeStep, hs, ↓reduceIte]
  simp only [decompose, List.flatMap_cons, List.flatMap_nil, List.append_nil, h1]
  rw [flatMap_decomposeStep_fixed _ hstep, flatMap_decomposeStep_fixed _ hstep]

/-- A character of a mapping applied three deep has no mapping left: the
decomposition is complete. -/
theorem decompose_complete (c d : Nat) (h : d ∈ decompose [c]) : decomposeStep d = [d] := by
  have done : ∀ d, (isHangulSyllable d = false ∧ decompositions.find? d = none) →
      decomposeStep d = [d] := by
    intro d ⟨h1, h2⟩
    simp [decomposeStep, h1, h2]
  by_cases hs : isHangulSyllable c = true
  · rw [decompose_hangul hs] at h
    exact (hangulDecompose_jamo hs d h).fixed.1
  · simp only [decompose, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
    cases hf : decompositions.find? c with
    | none =>
      have hc : decomposeStep c = [c] := done c ⟨by simpa using hs, hf⟩
      simp only [hc, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at h
      rw [h]
      exact hc
    | some v =>
      have hall : decompositions.entries.all (fun e =>
          ((e.2.2.flatMap decomposeStep).flatMap decomposeStep).all fun d =>
            !isHangulSyllable d && (decompositions.find? d).isNone) = true := by decide +kernel
      have h1 := Paged.of_all hall hf
      have hc : decomposeStep c = v.2 := by
        simp [decomposeStep, hf, show isHangulSyllable c = false by simpa using hs]
      rw [hc] at h
      have h2 := List.all_eq_true.1 h1 d h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h2
      exact done d h2

/-- UAX #15 D2 as corrected: an accent between the starter and a following
starter blocks it, so `0B47 0300 0B3E` stays as it is. The wording printed
in revision 22 would compose `0B47` and `0B3E` to `0B4B`. -/
theorem blocked_example : nfkc [0x0B47, 0x0300, 0x0B3E] = [0x0B47, 0x0300, 0x0B3E] ∧
    nfkc [0x0B47, 0x0B3E, 0x0300] = [0x0B4B, 0x0300] := by
  decide +kernel

end Charsets
