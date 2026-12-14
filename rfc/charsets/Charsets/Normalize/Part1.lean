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

end Charsets
