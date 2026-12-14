import Charsets.Normalize.Part1

namespace Charsets

open Data

/- RFC text (verbatim):
UAX #15 rev. 22 Annex 4:
    A string is put into canonical order by repeatedly replacing any
    exchangeable pair by the pair in reversed order. When there are no remaining
    exchangeable pairs, then the string is in canonical order. Note that the
    replacements can be done in any order.

    A sequence of two adjacent characters in a string is an exchangeable
    pair if the combining class (from the Unicode Character Database) for the
    first character is greater than the combining class for the second, and the
    second is not a starter; that is, if combiningClass(first) >
    combiningClass(second) > 0.
-/
/-- Canonical ordering with sparse class buckets. At most 255 buckets are
visited for one character; flushing copies only the current combining run. -/
def reorder (s : List Nat) : List Nat :=
  (s.foldl OrderingBuckets.step {}).view.reverse

theorem reorder_eq_reference (s : List Nat) : reorder s = reorderReference s := by
  have same := OrderingBuckets.fold_agrees s {} ⟨.nil _, by intro a rest h; cases h⟩
  simpa only [reorder, reorderReference, OrderingBuckets.State.view,
    OrderingBuckets.view, List.flatMap_nil, List.nil_append] using congrArg List.reverse same

/-! ## Canonical composition (UAX #15 D2 to D4, R2) -/

/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Hangul Composition

    Notice an important feature of Hangul composition: whenever the source
    string is not in Normalization Form D, you can not just detect character
    sequences of the form <L, V> and <L, V, T>. You
    also must catch the sequences of the form <LV, T>. To guarantee
    uniqueness, these sequences must also be composed. This is illustrated in Step
    2 below.

        public static String composeHangul(String source) {
          int len = source.length();
          if (len == 0) return "";
          StringBuffer result = new StringBuffer();
          char last = source.charAt(0);            // copy first char
          result.append(last);

          for (int i = 1; i < len; ++i) {
              char ch = source.charAt(i);

              // 1. check to see if two current characters are L and V

              int LIndex = last - LBase;
              if (0 <= LIndex && LIndex < LCount) {
                  int VIndex = ch - VBase;
                  if (0 <= VIndex && VIndex < VCount) {

                      // make syllable of form LV

                      last = (char)(SBase + (LIndex * VCount + VIndex) * TCount);
                      result.setCharAt(result.length()-1, last); // reset last
                      continue; // discard ch
                  }
              }

              // 2. check to see if two current characters are LV and T

              int SIndex = last - SBase;
              if (0 <= SIndex && SIndex < SCount && (SIndex % TCount) == 0) {
                  int TIndex = ch - TBase;
                  if (0 <= TIndex && TIndex <= TCount) {

                      // make syllable of form LVT

                      last += TIndex;
                      result.setCharAt(result.length()-1, last); // reset last
                      continue; // discard ch
                  }
              }

UAX #15 rev. 22 5 D3:
    D3. A primary composite is a character that
    has a canonical decomposition mapping in the Unicode Character Database (or
    has a canonical Hangul decomposition) but is not in the §6
    Composition Exclusion Table.

      Note: Hangul syllable decomposition is considered a canonical
      decomposition. See The
      Unicode Standard, Version 3.0. Also see Annex 10:
      Hangul.
-/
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

/- RFC text (verbatim):
UAX #15 rev. 22 5 D3, D4:
    D3. A primary composite is a character that
    has a canonical decomposition mapping in the Unicode Character Database (or
    has a canonical Hangul decomposition) but is not in the §6
    Composition Exclusion Table.

      Note: Hangul syllable decomposition is considered a canonical
      decomposition. See The
      Unicode Standard, Version 3.0. Also see Annex 10:
      Hangul.

    D4. A character X can be primary combined
    with a character Y if and only if there is a primary composite Z which is
    canonically equivalent to the sequence <X, Y>.

UAX #15 rev. 22 6:
    6 Composition Exclusion Table

    There are four classes of characters that are excluded from composition.

      Script-specifics: precomposed characters that are generally not
        the preferred form for particular scripts.

          These cannot be computed from information in the Unicode
            Character Database.

      Post Composition Version: precomposed characters that are added
        after Unicode 3.0. This set will be updated with each subsequent version
        of Unicode. For more information, see §3
        Versioning and Stability.

          These cannot be computed from information in the Unicode
            Character Database.

      Singletons: characters having decompositions that consist of
        single characters (as described below).

          These are computed from information in the Unicode Character
-/
/-- The lookup of a pair in `compositionPairs`. -/
def tablePair (a b : Nat) : Option Nat :=
  match compositionPairs.find? a with
  | some seconds => seconds.lookup b
  | none => none

/- RFC text (verbatim):
UAX #15 rev. 22 5 D3, D4:
    D3. A primary composite is a character that
    has a canonical decomposition mapping in the Unicode Character Database (or
    has a canonical Hangul decomposition) but is not in the §6
    Composition Exclusion Table.

      Note: Hangul syllable decomposition is considered a canonical
      decomposition. See The
      Unicode Standard, Version 3.0. Also see Annex 10:
      Hangul.

    D4. A character X can be primary combined
    with a character Y if and only if there is a primary composite Z which is
    canonically equivalent to the sequence <X, Y>.
-/
/-- The primary composite of the pair `a`, `b`, if it has one (UAX #15 D3,
D4): a Hangul syllable, or the character whose canonical mapping is the
pair. `tablePair_iff` shows the table holds exactly the canonical
two-character mappings that the Composition Exclusion Table leaves in. -/
def composePair (a b : Nat) : Option Nat :=
  match hangulCompose a b with
  | some p => some p
  | none => tablePair a b

/- RFC text (verbatim):
UAX #15 rev. 22 5 D2:
    D2. In any character sequence beginning with a
    starter S, a character C is blocked from S if and only if there is some
    character B between S and C, and either B is a starter or it has the same
    combining class as C.

      Note: When B blocks C, changing the order of B and C would result
      in a character sequence that is not canonically equivalent to the
      original. See Section 3.9 Canonical Ordering Behavior in the Unicode
      Standard.

      Note: If a combining character sequence is in canonical order,
      then testing whether a character is blocked only requires looking at the
      immediately preceding character.

Unicode Corrigendum #5:
     Whenever this corrigendum is applied to a version of Unicode from
     Unicode
     3.0.0 to Unicode 4.0.1, the text for definition D2 in
     UAX #15 is changed by adding two words
     (underlined here), so that it has the following wording:

     D2. In any character sequence beginning with a starter S, a character
     C is
     blocked from S if and only if there is some character B between S and
     C, and either B
     is a starter or it has the same or higher combining class as C.
-/
/-- UAX #15 D2, with Corrigendum #5: `c` is blocked from the last starter
when some character between them is a starter or has the same or a higher
combining class. `between` holds the characters between the two. -/
def blocked (between : List Nat) (c : Nat) : Bool :=
  between.any fun b => combiningClass b == 0 || combiningClass c ≤ combiningClass b

/- States no RFC rule: state of canonical composition in composeReference. -/
/-- The string while it is composed: the characters before the last starter
(last first), the last starter if there is one yet, and the characters after
it (last first). -/
structure Composing where
  before : List Nat
  starter : Option Nat
  after : List Nat

/- RFC text (verbatim):
UAX #15 rev. 22 5 R2:
    R2. Normalization Form KC

    The Normalization Form KC for a string S is obtained by applying the
    following process, or any other process that leads to the same result:

      Generate the compatibility decomposition for the source
        string S according to the decomposition mappings in the latest
        supported version of the Unicode Character Database.
      Iterate through each character C in that decomposition, from first to
        last. If C is not blocked from the last starter L, and it can be primary
        combined with L, then replace L by the composite L-C, and remove C.

    The result of this process is a new string S' which is in Normalization
    Form KC.

UAX #15 rev. 22 5:
    The process of forming a composition in Normalization Form C or KC
    involves:

      decomposing the string according to the canonical (or compatibility,
        respectively) mappings of the Unicode Character Database that corresponds
        to the latest version of Unicode supported by the implementation, then
      composing the resulting string according to the canonical
        mappings of the composition version of the Unicode Character Database by
        successively composing each unblocked character with the last starter.
-/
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

/- RFC text (verbatim):
UAX #15 rev. 22 5 R2:
    R2. Normalization Form KC

    The Normalization Form KC for a string S is obtained by applying the
    following process, or any other process that leads to the same result:

      Generate the compatibility decomposition for the source
        string S according to the decomposition mappings in the latest
        supported version of the Unicode Character Database.
      Iterate through each character C in that decomposition, from first to
        last. If C is not blocked from the last starter L, and it can be primary
        combined with L, then replace L by the composite L-C, and remove C.

    The result of this process is a new string S' which is in Normalization
    Form KC.
-/
/-- Canonical composition of a decomposed, ordered string. -/
def composeReference (s : List Nat) : List Nat :=
  let st := s.foldl composeStep { before := [], starter := none, after := [] }
  (st.after ++ st.starter.toList ++ st.before).reverse

/- States no RFC rule: cached summary for the blocked test; the test is stated by blocked. -/
/-- A cached summary of intervening characters. It keeps the UAX #15 D2
test independent of the number of intervening combining characters. -/
structure Blocking where
  zero : Bool := false
  nonempty : Bool := false
  largest : Nat := 0
  deriving DecidableEq

/- States no RFC rule: updates the cached summary for the blocked test. -/
def Blocking.add (summary : Blocking) (c : Nat) : Blocking :=
  { zero := summary.zero || combiningClass c == 0
    nonempty := true
    largest := max summary.largest (combiningClass c) }

/- States no RFC rule: the cached summary of a list of characters. -/
def Blocking.ofList : List Nat → Blocking
  | [] => {}
  | c :: rest => (Blocking.ofList rest).add c

/- States no RFC rule: the blocked test on the cached summary. -/
def Blocking.blocks (summary : Blocking) (c : Nat) : Bool :=
  summary.zero || (summary.nonempty && decide (combiningClass c ≤ summary.largest))

theorem Blocking.maximum_test (zero : Bool) (largest next tested : Nat) :
    ((zero || (next == 0)) || decide (tested ≤ max largest next)) =
      (((next == 0) || decide (tested ≤ next)) || (zero || decide (tested ≤ largest))) := by
  cases zero with
  | true => simp
  | false =>
    simp only [Bool.false_or]
    by_cases starter : next = 0
    · simp [starter]
    · simp only [show (next == 0) = false by simp [starter], Bool.false_or]
      by_cases top : largest ≤ next
      · rw [Nat.max_eq_right top]
        by_cases accepted : tested ≤ next
        · simp [accepted]
        · have absent : ¬ tested ≤ largest := by omega
          simp [accepted, absent]
      · have top' : next ≤ largest := by omega
        rw [Nat.max_eq_left top']
        by_cases accepted : tested ≤ largest
        · simp [accepted]
        · have absent : ¬ tested ≤ next := by omega
          simp [accepted, absent]

theorem Blocking.ofList_blocks (chars : List Nat) (c : Nat) :
    (Blocking.ofList chars).blocks c = blocked chars c := by
  induction chars with
  | nil => rfl
  | cons a rest ih =>
    change ((Blocking.ofList rest).add a).blocks c =
      ((combiningClass a == 0 || decide (combiningClass c ≤ combiningClass a)) || blocked rest c)
    by_cases empty : rest = []
    · subst rest
      simp [Blocking.ofList, Blocking.add, Blocking.blocks, blocked]
    · have nonempty : (Blocking.ofList rest).nonempty = true := by
        cases rest with
        | nil => contradiction
        | cons b bs => rfl
      have previous : ((Blocking.ofList rest).zero ||
          decide (combiningClass c ≤ (Blocking.ofList rest).largest)) = blocked rest c := by
        simpa only [Blocking.blocks, nonempty, Bool.true_and] using ih
      rw [← previous]
      exact Blocking.maximum_test (Blocking.ofList rest).zero (Blocking.ofList rest).largest
        (combiningClass a) (combiningClass c)

/- States no RFC rule: state of canonical composition with the cached summary. -/
/-- Composition with a cached blocking summary. The character lists have
the same ownership as the reference state; no old prefix is rescanned. -/
structure ComposingCached where
  value : Composing
  blocking : Blocking

/- States no RFC rule: one step of composition with the cached summary; equal to composeStep. -/
def composeCachedStep (st : ComposingCached) (c : Nat) : ComposingCached :=
  let combined := match st.value.starter with
    | some l => if st.blocking.blocks c then none else composePair l c
    | none => none
  match combined with
  | some p => { st with value := { st.value with starter := some p } }
  | none =>
    if isStarter c then
      { value := { before := st.value.after ++ st.value.starter.toList ++ st.value.before
                   starter := some c, after := [] }
        blocking := {} }
    else
      { value := { st.value with after := c :: st.value.after }
        blocking := st.blocking.add c }

theorem composeCachedStep_agrees (st : ComposingCached) (c : Nat)
    (summary : st.blocking = Blocking.ofList st.value.after) :
    (composeCachedStep st c).value = composeStep st.value c ∧
      (composeCachedStep st c).blocking = Blocking.ofList (composeCachedStep st c).value.after := by
  have same : st.blocking.blocks c = blocked st.value.after c := by
    rw [summary, Blocking.ofList_blocks]
  simp only [composeCachedStep, composeStep, same]
  split <;> rename_i combined
  · exact ⟨rfl, summary⟩
  · split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, by simp only [Blocking.ofList, summary]⟩

theorem composeCachedFold_agrees (chars : List Nat) (st : ComposingCached)
    (summary : st.blocking = Blocking.ofList st.value.after) :
    (chars.foldl composeCachedStep st).value = chars.foldl composeStep st.value := by
  induction chars generalizing st with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨same, valid⟩ := composeCachedStep_agrees st c summary
    simp only [List.foldl_cons]
    rw [ih _ valid, same]

/- RFC text (verbatim):
UAX #15 rev. 22 5 R2:
    R2. Normalization Form KC

    The Normalization Form KC for a string S is obtained by applying the
    following process, or any other process that leads to the same result:

      Generate the compatibility decomposition for the source
        string S according to the decomposition mappings in the latest
        supported version of the Unicode Character Database.
      Iterate through each character C in that decomposition, from first to
        last. If C is not blocked from the last starter L, and it can be primary
        combined with L, then replace L by the composite L-C, and remove C.

    The result of this process is a new string S' which is in Normalization
    Form KC.
-/
/-- Canonical composition without repeated scans of intervening characters. -/
def compose (s : List Nat) : List Nat :=
  let st := s.foldl composeCachedStep ⟨⟨[], none, []⟩, {}⟩
  (st.value.after ++ st.value.starter.toList ++ st.value.before).reverse

theorem compose_eq_reference (s : List Nat) : compose s = composeReference s := by
  have same := composeCachedFold_agrees s ⟨⟨[], none, []⟩, {}⟩ rfl
  simp only [compose, composeReference, same]

/- RFC text (verbatim):
UAX #15 rev. 22 5 R2:
    R2. Normalization Form KC

    The Normalization Form KC for a string S is obtained by applying the
    following process, or any other process that leads to the same result:

      Generate the compatibility decomposition for the source
        string S according to the decomposition mappings in the latest
        supported version of the Unicode Character Database.
      Iterate through each character C in that decomposition, from first to
        last. If C is not blocked from the last starter L, and it can be primary
        combined with L, then replace L by the composite L-C, and remove C.

    The result of this process is a new string S' which is in Normalization
    Form KC.

RFC 4518 2.3:
  2.3.  Normalize

     The input string is to be normalized to Unicode Form KC
     (compatibility composed) as described in [UAX15].  The output is the
     normalized string.
-/
/-- Normalization Form KC (UAX #15 R2). -/
def nfkc (s : List Nat) : List Nat := compose (reorder (decompose s))

/-! ## The tables agree -/

/-- The decomposition table is in order, so `find?` finds exactly its
entries (`Paged.find?_eq_some_iff`). -/
theorem decompositions_ordered : decompositions.ordered = true := by decide +kernel

theorem compositionPairs_ordered : compositionPairs.ordered = true := by decide +kernel

/- RFC text (verbatim):
UAX #15 rev. 22 5 D3, D4:
    D3. A primary composite is a character that
    has a canonical decomposition mapping in the Unicode Character Database (or
    has a canonical Hangul decomposition) but is not in the §6
    Composition Exclusion Table.

      Note: Hangul syllable decomposition is considered a canonical
      decomposition. See The
      Unicode Standard, Version 3.0. Also see Annex 10:
      Hangul.

    D4. A character X can be primary combined
    with a character Y if and only if there is a primary composite Z which is
    canonically equivalent to the sequence <X, Y>.

UAX #15 rev. 22 6:
    6 Composition Exclusion Table

    There are four classes of characters that are excluded from composition.

      Script-specifics: precomposed characters that are generally not
        the preferred form for particular scripts.

          These cannot be computed from information in the Unicode
            Character Database.

      Post Composition Version: precomposed characters that are added
        after Unicode 3.0. This set will be updated with each subsequent version
        of Unicode. For more information, see §3
        Versioning and Stability.

          These cannot be computed from information in the Unicode
            Character Database.

      Singletons: characters having decompositions that consist of
        single characters (as described below).

          These are computed from information in the Unicode Character
-/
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

/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Hangul Decomposition

        public static String decomposeHangul(char s) {
          int SIndex = s - SBase;
          if (SIndex < 0 || SIndex >= SCount) {
              return String.valueOf(s);
          }
          StringBuffer result = new StringBuffer();
          int L = LBase + SIndex / NCount;
          int V = VBase + (SIndex % NCount) / TCount;
          int T = TBase + SIndex % TCount;
          result.append((char)L);
          result.append((char)V);
          if (T != TBase) result.append((char)T);
          return result.toString();
      }
-/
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
