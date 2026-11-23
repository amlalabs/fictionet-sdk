import Charsets.Table
import Charsets.Data.Normalization

/-!
# Normalization Form KC of Unicode 3.2

RFC 4518 2.3: "The input string is to be normalized to Unicode Form KC
(compatibility composed) as described in [UAX15]", where [UAX15] is Unicode
Standard Annex #15, Unicode Normalization Forms, Version 3.2.0 (revision 22),
and RFC 4518 2: "The character repertoire of this process is Unicode 3.2
[Unicode]."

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
/-- The canonical combining class of a code point (Unicode Character Database
field 3); zero when the database gives none. -/
def combiningClass (c : Nat) : Nat := (combiningClasses.find? c).getD 0

/- RFC text (verbatim):
UAX #15 rev. 22 5 D1:
    D1. A character S is a starter if it has a
    combining class of zero in the Unicode Character Database.
-/
/-- A starter: a character of combining class zero (UAX #15 D1). -/
def isStarter (c : Nat) : Bool := combiningClass c == 0

/-! Hangul syllables decompose by arithmetic (UAX #15 Annex 10; The Unicode
Standard 3.0, 3.11). -/

/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Annex 10: Hangul

    Since the Hangul compositions and decompositions are algorithmic, memory
    storage can be significantly reduced if the corresponding operations are done
    in code rather than by simply storing the data in the general purpose tables.
    Here is sample code illustrating algorithmic Hangul canonical decomposition
    and composition done according to the specification in Section 3.11
    Combining Jamo Behavior. Although coded in Java, the same structure can be
    used in other programming languages.

    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
def hangulSBase : Nat := 0xAC00
/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
def hangulLBase : Nat := 0x1100
/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
def hangulVBase : Nat := 0x1161
/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
def hangulTBase : Nat := 0x11A7
/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
def hangulLCount : Nat := 19
/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
def hangulVCount : Nat := 21
/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
def hangulTCount : Nat := 28
/- RFC text (verbatim):
UAX #15 rev. 22 Annex 10:
    Common Constants

        static final int
          SBase = 0xAC00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11A7,
          LCount = 19, VCount = 21, TCount = 28,
          NCount = VCount * TCount,   // 588
          SCount = LCount * NCount;   // 11172
-/
/-- `hangulLCount * hangulVCount * hangulTCount`. -/
def hangulSCount : Nat := 11172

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
/-- A precomposed Hangul syllable. -/
def isHangulSyllable (c : Nat) : Bool := hangulSBase ≤ c && c < hangulSBase + hangulSCount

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
/-- The jamo of a Hangul syllable: leading consonant, vowel, and the trailing
consonant when it has one. -/
def hangulDecompose (c : Nat) : List Nat :=
  let i := c - hangulSBase
  let l := hangulLBase + i / (hangulVCount * hangulTCount)
  let v := hangulVBase + i % (hangulVCount * hangulTCount) / hangulTCount
  let t := hangulTBase + i % hangulTCount
  if t = hangulTBase then [l, v] else [l, v, t]

/- RFC text (verbatim):
UAX #15 rev. 22 Annex 4:
    Canonical decomposition is the process of taking a string,
    recursively replacing composite characters using the Unicode canonical
    decomposition mappings (including the algorithmic Hangul canonical
    decomposition mappings, see Annex 10: Hangul), and
    putting the result in canonical order.

    Compatibility decomposition is the process of taking a string,
    replacing composite characters using both the Unicode canonical
    decomposition mappings and the Unicode compatibility decomposition
    mappings, and putting the result in canonical order.

UAX #15 rev. 22 5 R2:
    R2. Normalization Form KC

    The Normalization Form KC for a string S is obtained by applying the
    following process, or any other process that leads to the same result:

      Generate the compatibility decomposition for the source
-/
/-- One step of compatibility decomposition: the decomposition mapping of the
character, canonical or compatibility, or the character itself when it has
none. -/
def decomposeStep (c : Nat) : List Nat :=
  if isHangulSyllable c then hangulDecompose c
  else match decompositions.find? c with
    | some (_, mapping) => mapping
    | none => [c]

/- RFC text (verbatim):
UAX #15 rev. 22 Annex 4:
    Canonical decomposition is the process of taking a string,
    recursively replacing composite characters using the Unicode canonical
    decomposition mappings (including the algorithmic Hangul canonical
    decomposition mappings, see Annex 10: Hangul), and
    putting the result in canonical order.

    Compatibility decomposition is the process of taking a string,
    replacing composite characters using both the Unicode canonical
    decomposition mappings and the Unicode compatibility decomposition
    mappings, and putting the result in canonical order.

UAX #15 rev. 22 5 R2:
    R2. Normalization Form KC

    The Normalization Form KC for a string S is obtained by applying the
    following process, or any other process that leads to the same result:

      Generate the compatibility decomposition for the source
-/
/-- The compatibility decomposition of a string, before reordering: the
mappings applied until none applies. Mappings of Unicode 3.2 nest three deep,
so three passes reach the end (`decompose_complete`). -/
def decompose (s : List Nat) : List Nat :=
  ((s.flatMap decomposeStep).flatMap decomposeStep).flatMap decomposeStep

/-! ## Canonical ordering (The Unicode Standard 3.0, 3.10; UAX #15 R2) -/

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
/-- Place `c` at the end of a string held last character first: behind every
trailing character of a higher nonzero class. A starter stays last, and
characters of equal class keep their order. -/
def insertOrdered (c : Nat) : List Nat → List Nat
  | [] => [c]
  | a :: rest =>
    if combiningClass c ≠ 0 ∧ combiningClass c < combiningClass a then a :: insertOrdered c rest
    else c :: a :: rest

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
/-- Canonical order: each run of non-starters sorted by combining class,
keeping the order of characters of the same class. -/
def reorderReference (s : List Nat) : List Nat :=
  (s.foldl (fun reversed c => insertOrdered c reversed) []).reverse

/-- Unicode combining classes are one octet; this fact is checked against
the published table, including the default class of unlisted code points. -/
theorem combiningClass_lt (c : Nat) : combiningClass c < 256 := by
  have table : combiningClasses.entries.all (fun row => row.2 < 256) = true := by decide +kernel
  unfold combiningClass
  cases found : combiningClasses.find? c with
  | none => decide
  | some value => exact of_decide_eq_true (Paged.of_all table found)

namespace OrderingBuckets

/- States no RFC rule: data structure of the canonical ordering in reorder; the order is stated by reorderReference. -/
/-- Nonempty classes are sparse: each bucket contains one class, and keys
strictly descend. Character lists are held last first. -/
abbrev Buckets := List (Nat × List Nat)

/- States no RFC rule: invariant of the canonical ordering buckets. -/
inductive Valid : Nat → Buckets → Prop where
  | nil (ceiling : Nat) : Valid ceiling []
  | cons {ceiling key : Nat} {chars : List Nat} {rest : Buckets} :
      0 < key → key ≤ ceiling → (∀ c ∈ chars, combiningClass c = key) →
      Valid (key - 1) rest → Valid ceiling ((key, chars) :: rest)

/- States no RFC rule: the characters held in the ordering buckets. -/
def view (buckets : Buckets) : List Nat := buckets.flatMap (·.2)

/- States no RFC rule: adds a character to the ordering buckets. -/
def put (c : Nat) : Buckets → Buckets
  | [] => [(combiningClass c, [c])]
  | (key, chars) :: rest =>
    if key < combiningClass c then (combiningClass c, [c]) :: (key, chars) :: rest
    else if key = combiningClass c then (key, c :: chars) :: rest
    else (key, chars) :: put c rest

theorem Valid.weaken {ceiling larger : Nat} {buckets : Buckets}
    (valid : Valid ceiling buckets) (le : ceiling ≤ larger) : Valid larger buckets := by
  cases valid with
  | nil => exact .nil _
  | cons positive bounded same tail => exact .cons positive (by omega) same tail

theorem Valid.length_le {ceiling : Nat} {buckets : Buckets} (valid : Valid ceiling buckets) :
    buckets.length ≤ ceiling := by
  induction valid with
  | nil => simp
  | cons positive bounded same tail ih => simp only [List.length_cons]; omega

theorem Valid.members {ceiling : Nat} {buckets : Buckets} (valid : Valid ceiling buckets)
    (c : Nat) (member : c ∈ view buckets) : combiningClass c ≤ ceiling := by
  induction valid with
  | nil => simp [view] at member
  | @cons ceiling key chars rest positive bounded same tail ih =>
    simp only [view, List.flatMap_cons, List.mem_append] at member
    rcases member with member | member
    · rw [same c member]; exact bounded
    · have := ih member; omega

theorem put_valid {ceiling : Nat} {buckets : Buckets} (valid : Valid ceiling buckets)
    (c : Nat) (positive : 0 < combiningClass c) (bounded : combiningClass c ≤ ceiling) :
    Valid ceiling (put c buckets) := by
  induction valid with
  | nil => exact .cons positive bounded (by
      intro x hx
      have equal : x = c := by simpa using hx
      exact congrArg combiningClass equal) (.nil _)
  | @cons ceiling key chars rest keyPositive keyBound same tail ih =>
    simp only [put]
    split
    · rename_i above
      exact .cons positive bounded (by
        intro x hx
        have equal : x = c := by simpa using hx
        exact congrArg combiningClass equal)
        ((Valid.cons keyPositive (Nat.le_refl key) same tail).weaken (by omega))
    · rename_i above
      split
      · rename_i equal
        exact .cons keyPositive keyBound (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact equal.symm
          · exact same x hx) tail
      · rename_i unequal
        exact .cons keyPositive keyBound same (ih (by omega))

theorem insertOrdered_above (c : Nat) (chars suffix : List Nat)
    (positive : 0 < combiningClass c)
    (higher : ∀ a ∈ chars, combiningClass c < combiningClass a) :
    insertOrdered c (chars ++ suffix) = chars ++ insertOrdered c suffix := by
  induction chars with
  | nil => rfl
  | cons a rest ih =>
    have head := higher a List.mem_cons_self
    have tail := ih (fun x hx => higher x (List.mem_cons_of_mem _ hx))
    simp only [List.cons_append, insertOrdered]
    rw [ite_eq_left ⟨by omega, head⟩, tail]

/- States no RFC rule: invariant of the canonical ordering state. -/
def FrontBound (chars : List Nat) (ceiling : Nat) : Prop :=
  ∀ c rest, chars = c :: rest → combiningClass c ≤ ceiling

theorem front_view {ceiling : Nat} {buckets : Buckets} (valid : Valid ceiling buckets)
    (suffix : List Nat) (front : FrontBound suffix ceiling) :
    FrontBound (view buckets ++ suffix) ceiling := by
  intro c rest equal
  have member : c ∈ view buckets ++ suffix := by rw [equal]; exact List.mem_cons_self
  cases hv : view buckets with
  | nil => exact front c rest (by simpa only [hv, List.nil_append] using equal)
  | cons a tail =>
    have ac : a = c := by simpa only [hv, List.cons_append, List.head?_cons,
      Option.some.injEq] using congrArg List.head? equal
    rw [← ac]
    exact valid.members a (by rw [hv]; exact List.mem_cons_self)

theorem insertOrdered_front (c : Nat) (chars : List Nat)
    (front : FrontBound chars (combiningClass c)) : insertOrdered c chars = c :: chars := by
  cases chars with
  | nil => rfl
  | cons a rest =>
    have := front a rest rfl
    simp only [insertOrdered, show ¬ (combiningClass c ≠ 0 ∧
      combiningClass c < combiningClass a) by omega, ↓reduceIte]

theorem put_view {ceiling : Nat} {buckets : Buckets} (valid : Valid ceiling buckets)
    (c : Nat) (positive : 0 < combiningClass c) (bounded : combiningClass c ≤ ceiling)
    (suffix : List Nat) (front : FrontBound suffix 0) :
    view (put c buckets) ++ suffix = insertOrdered c (view buckets ++ suffix) := by
  induction valid with
  | nil =>
    simp only [put, view, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.singleton_append]
    exact (insertOrdered_front c suffix (by intro a rest h; have := front a rest h; omega)).symm
  | @cons ceiling key chars rest keyPositive keyBound same tail ih =>
    simp only [put]
    split
    · rename_i above
      have bound : FrontBound (view ((key, chars) :: rest) ++ suffix) (combiningClass c) :=
        front_view ((Valid.cons keyPositive (Nat.le_refl key) same tail).weaken (by omega)) suffix
          (by intro a rest h; have := front a rest h; omega)
      rw [insertOrdered_front c _ bound]
      simp [view]
    · rename_i above
      split
      · rename_i equal
        have bound : FrontBound (view ((key, chars) :: rest) ++ suffix) (combiningClass c) :=
          front_view ((Valid.cons keyPositive (Nat.le_refl key) same tail).weaken (by omega)) suffix
            (by intro a rest h; have := front a rest h; omega)
        rw [insertOrdered_front c _ bound]
        simp [view]
      · rename_i unequal
        simp only [view, List.flatMap_cons, List.append_assoc]
        change chars ++ (view (put c rest) ++ suffix) =
          insertOrdered c (chars ++ (view rest ++ suffix))
        rw [insertOrdered_above c chars (view rest ++ suffix) positive
          (by intro a ha; rw [same a ha]; omega), ← ih (by omega)]

/- States no RFC rule: state of the canonical ordering in reorder. -/
structure State where
  buckets : Buckets := []
  before : List Nat := []

/- States no RFC rule: the characters held in the ordering state. -/
def State.view (st : State) : List Nat := OrderingBuckets.view st.buckets ++ st.before

/- States no RFC rule: invariant of the canonical ordering state. -/
def State.Valid (st : State) : Prop := OrderingBuckets.Valid 255 st.buckets ∧ FrontBound st.before 0

/- States no RFC rule: one character of the canonical ordering in reorder. -/
def step (st : State) (c : Nat) : State :=
  if combiningClass c = 0 then
    { buckets := [], before := c :: st.view }
  else { st with buckets := put c st.buckets }

theorem step_agrees (st : State) (valid : st.Valid) (c : Nat) :
    (step st c).view = insertOrdered c st.view ∧ (step st c).Valid := by
  by_cases starter : combiningClass c = 0
  · simp only [step, starter, ↓reduceIte]
    constructor
    · cases h : st.view <;> simp [State.view, view, insertOrdered, starter]
    · exact ⟨.nil _, by intro a rest h; cases h; omega⟩
  · have positive : 0 < combiningClass c := by omega
    have bounded : combiningClass c ≤ 255 := by have := combiningClass_lt c; omega
    simp only [step, starter, ↓reduceIte]
    exact ⟨put_view valid.1 c positive bounded st.before valid.2,
      put_valid valid.1 c positive bounded, valid.2⟩

theorem fold_agrees (chars : List Nat) (st : State) (valid : st.Valid) :
    (chars.foldl step st).view = chars.foldl (fun reversed c => insertOrdered c reversed) st.view := by
  induction chars generalizing st with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨same, next⟩ := step_agrees st valid c
    simp only [List.foldl_cons]
    rw [ih _ next, same]

end OrderingBuckets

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
