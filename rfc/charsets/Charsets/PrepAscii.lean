import Charsets.PrepFacts
import Charsets.Hangul

/-!
# Preparing an ISO 646 string twice gives the same string

`prepare_ascii_idempotent`: when every code point of a string is below 80
(ISO 646, the first 128 code points), the prepared string prepares to itself,
for every profile.

The restriction is needed. `prepare_twice_differs` shows that preparation is
not idempotent in general: a string that starts with a combining mark gains a
SPACE on the second pass, and numericString handling can bring two Hangul
jamo together, which then compose. Neither can happen here. An ISO 646 code
point maps only to ISO 646 code points that the Map step then leaves alone;
it has no decomposition mapping, has combining class zero and composes with
no other ISO 646 code point, so Form KC changes nothing; none is prohibited;
and none is a combining mark, so a SPACE or hyphen is always insignificant
and the handling of 2.6.1 to 2.6.3 reaches its result in one pass.
-/

namespace Charsets

open Data

/-! ## The ISO 646 code points -/

/-- An ISO 646 code point has no decomposition mapping, has combining class
zero, is not a combining mark and is not prohibited. -/
theorem iso646_plain {c : Nat} (h : c < 0x80) :
    decomposeStep c = [c] ∧ combiningClass c = 0 ∧ isCombiningMark c = false ∧
      ¬ IsProhibited c := by
  have hall : ((List.range 0x80).all fun c => decomposeStep c == [c] && combiningClass c == 0 &&
      !isCombiningMark c && !decide (IsProhibited c)) = true := by decide +kernel
  have := List.all_eq_true.1 hall c (List.mem_range.2 h)
  simpa [and_assoc] using this

/-- No two ISO 646 code points compose. -/
theorem iso646_composePair {a b : Nat} (ha : a < 0x80) (hb : b < 0x80) :
    composePair a b = none := by
  have hall : ((List.range 0x80).all fun a => (List.range 0x80).all fun b =>
      (composePair a b).isNone) = true := by decide +kernel
  have := List.all_eq_true.1 (List.all_eq_true.1 hall a (List.mem_range.2 ha)) b
    (List.mem_range.2 hb)
  simpa using this

/- RFC text (verbatim):
RFC 4518 2.2:
  2.2.  Map

     SOFT HYPHEN (U+00AD) and MONGOLIAN TODO SOFT HYPHEN (U+1806) code
     points are mapped to nothing.  COMBINING GRAPHEME JOINER (U+034F) and
     VARIATION SELECTORs (U+180B-180D, FF00-FE0F) code points are also
     mapped to nothing.  The OBJECT REPLACEMENT CHARACTER (U+FFFC) is
     mapped to nothing.

     CHARACTER TABULATION (U+0009), LINE FEED (LF) (U+000A), LINE
     TABULATION (U+000B), FORM FEED (FF) (U+000C), CARRIAGE RETURN (CR)
     (U+000D), and NEXT LINE (NEL) (U+0085) are mapped to SPACE (U+0020).

     All other control code (e.g., Cc) points or code points with a
     control function (e.g., Cf) are mapped to nothing.  The following is
     a complete list of these code points: U+0000-0008, 000E-001F, 007F-
     0084, 0086-009F, 06DD, 070F, 180E, 200C-200F, 202A-202E, 2060-2063,
     206A-206F, FEFF, FFF9-FFFB, 1D173-1D17A, E0001, E0020-E007F.

     ZERO WIDTH SPACE (U+200B) is mapped to nothing.  All other code
     points with Separator (space, line, or paragraph) property (e.g., Zs,
     Zl, or Zp) are mapped to SPACE (U+0020).  The following is a complete
     list of these code points: U+0020, 00A0, 1680, 2000-200A, 2028-2029,
     202F, 205F, 3000.

     For case ignore, numeric, and stored prefix string matching rules,
     characters are case folded per B.2 of [RFC3454].

     The output is the mapped string.
-/
/-- An ISO 646 code point that the Map step leaves as it is. -/
def MapFixed (fold : Bool) (c : Nat) : Prop := c < 0x80 ∧ mapChar fold c = [c]

/-- The Map step sends an ISO 646 code point to ISO 646 code points that it
leaves alone. -/
theorem mapChar_iso646 (fold : Bool) {c : Nat} (h : c < 0x80) :
    ∀ d ∈ mapChar fold c, MapFixed fold d := by
  have hall : ∀ fold : Bool, ((List.range 0x80).all fun c => (mapChar fold c).all fun d =>
      decide (d < 0x80) && mapChar fold d == [d]) = true := by decide +kernel
  intro d hd
  have := List.all_eq_true.1 (List.all_eq_true.1 (hall fold) c (List.mem_range.2 h)) d hd
  simpa [MapFixed] using this

/-- SPACE is left alone by the Map step. -/
theorem mapFixed_space (fold : Bool) : MapFixed fold 0x20 := by
  cases fold <;> exact ⟨by decide, by decide +kernel⟩

/-! ## Steps 2 to 4 -/

/-- The Map step gives code points it leaves alone. -/
theorem map_iso646 (fold : Bool) (s : List Nat) (hs : ∀ c ∈ s, c < 0x80) :
    ∀ d ∈ map fold s, MapFixed fold d := by
  intro d hd
  obtain ⟨c, hc, hdc⟩ := List.mem_flatMap.1 hd
  exact mapChar_iso646 fold (hs c hc) d hdc

/-- The Map step leaves a string of such code points as it is. -/
theorem map_mapFixed (fold : Bool) :
    ∀ s : List Nat, (∀ c ∈ s, MapFixed fold c) → map fold s = s := by
  intro s
  induction s with
  | nil => intro _; rfl
  | cons a s ih =>
    intro hs
    have hrest := ih fun c hc => hs c (List.mem_cons_of_mem _ hc)
    unfold map at hrest ⊢
    rw [List.flatMap_cons, (hs a List.mem_cons_self).2, hrest]
    rfl

/-- Composition, one ISO 646 character after an ISO 646 starter with nothing
in between: the character becomes the last starter. -/
theorem composeStep_iso646 (before : List Nat) (starter : Option Nat) (c : Nat)
    (hs : ∀ l, starter = some l → l < 0x80) (hc : c < 0x80) :
    composeStep { before := before, starter := starter, after := [] } c =
      { before := starter.toList ++ before, starter := some c, after := [] } := by
  have hstart : isStarter c = true := by simp [isStarter, (iso646_plain hc).2.1]
  cases starter with
  | none => simp [composeStep, hstart]
  | some l => simp [composeStep, blocked, iso646_composePair (hs l rfl) hc, hstart]

/-- Composition keeps every character of an ISO 646 string. -/
theorem foldl_composeStep_iso646 : ∀ (l before : List Nat) (starter : Option Nat),
    (∀ x, starter = some x → x < 0x80) → (∀ c ∈ l, c < 0x80) →
    (l.foldl composeStep { before := before, starter := starter, after := [] }).after ++
        (l.foldl composeStep { before := before, starter := starter, after := [] }).starter.toList
        ++ (l.foldl composeStep { before := before, starter := starter, after := [] }).before =
      l.reverse ++ (starter.toList ++ before) := by
  intro l
  induction l with
  | nil => intro before starter _ _; rfl
  | cons a l ih =>
    intro before starter hs hl
    have ha := hl a List.mem_cons_self
    rw [List.foldl_cons, composeStep_iso646 before starter a hs ha,
      ih (starter.toList ++ before) (some a) (fun x hx => by cases hx; exact ha)
        fun c hc => hl c (List.mem_cons_of_mem _ hc)]
    simp

/-- Canonical composition leaves an ISO 646 string as it is. -/
theorem compose_iso646 (l : List Nat) (h : ∀ c ∈ l, c < 0x80) : compose l = l := by
  rw [compose_eq_reference]
  unfold composeReference
  simp only
  rw [foldl_composeStep_iso646 l [] none (fun x hx => by cases hx) h]
  simp

/-- An ISO 646 string is its own Normalization Form KC. -/
theorem nfkc_iso646 (s : List Nat) (h : ∀ c ∈ s, c < 0x80) : nfkc s = s := by
  have hstep : s.flatMap decomposeStep = s :=
    flatMap_decomposeStep_fixed s fun c hc => (iso646_plain (h c hc)).1
  unfold nfkc decompose
  rw [hstep, hstep, hstep, reorder_starters s fun c hc => (iso646_plain (h c hc)).2.1,
    compose_iso646 s h]

/-! ## Step 6 on a string without combining marks -/

/-- Without combining marks, a character is insignificant exactly when it is
of the kind `p`. -/
theorem flagged_no_marks (p : Nat → Bool) :
    ∀ s : List Nat, (∀ c ∈ s, isCombiningMark c = false) → flagged p s = s.map fun c => (c, p c)
  | [], _ => rfl
  | [c], _ => by simp [flagged]
  | c :: d :: rest, h => by
    have hd : isCombiningMark d = false := h d (by simp)
    rw [flagged, flagged_no_marks p (d :: rest) fun c hc => h c (List.mem_cons_of_mem _ hc)]
    simp [hd]

/-- Removing the characters of the kind `p`. -/
theorem unflagged_map (p : Nat → Bool) (s : List Nat) :
    unflagged (s.map fun c => (c, p c)) = s.filter fun c => !p c := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    unfold unflagged at ih ⊢
    cases hp : p a <;> simp [hp, ih]

/-- 2.6.2 and 2.6.3 on a string without combining marks: the characters of
the kind `p` are removed. -/
theorem unflagged_flagged (p : Nat → Bool) (s : List Nat)
    (h : ∀ c ∈ s, isCombiningMark c = false) :
    unflagged (flagged p s) = s.filter fun c => !p c := by
  rw [flagged_no_marks p s h, unflagged_map]

/- States no RFC rule: proof helper: runs between SPACEs of an ASCII string. -/
/-- The runs between SPACEs of a string without combining marks. -/
def spaceRuns (s : List Nat) : List (List Nat) := runs (s.map fun c => (c, c == 0x20))

/- States no RFC rule: proof helper: words of an ASCII string. -/
/-- Its words: the runs that are not empty. -/
def spaceWords (s : List Nat) : List (List Nat) :=
  (spaceRuns s).filter fun run => !run.isEmpty

theorem words_no_marks (s : List Nat) (h : ∀ c ∈ s, isCombiningMark c = false) :
    words s = spaceWords s := by
  unfold words spaceWords spaceRuns
  rw [flagged_no_marks _ s h]

theorem spaceRuns_space (s : List Nat) : spaceRuns (0x20 :: s) = [] :: spaceRuns s := by
  simp [spaceRuns, runs]

/-- A run of characters other than SPACE, then a SPACE: the run is the first
run. -/
theorem spaceRuns_append (s : List Nat) :
    ∀ w : List Nat, (∀ c ∈ w, c ≠ 0x20) → spaceRuns (w ++ 0x20 :: s) = w :: spaceRuns s
  | [], _ => spaceRuns_space s
  | c :: w, h => by
    have hc : (c == 0x20) = false := by simpa using h c List.mem_cons_self
    have ih := spaceRuns_append s w fun d hd => h d (List.mem_cons_of_mem _ hd)
    unfold spaceRuns at ih ⊢
    simp only [List.cons_append, List.map_cons, runs, hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih]

/-- A run holds characters of the string, none of them SPACE. -/
theorem spaceRuns_mem : ∀ (s : List Nat), ∀ run ∈ spaceRuns s, ∀ c ∈ run, c ≠ 0x20 ∧ c ∈ s
  | [], run, hrun, c, hc => by
    have : run = [] := by simpa [spaceRuns, runs] using hrun
    subst this
    cases hc
  | a :: s, run, hrun, c, hc => by
    have ih := spaceRuns_mem s
    by_cases ha : a = 0x20
    · subst ha
      rw [spaceRuns_space] at hrun
      rcases List.mem_cons.1 hrun with rfl | hrun
      · cases hc
      · exact ⟨(ih run hrun c hc).1, List.mem_cons_of_mem _ (ih run hrun c hc).2⟩
    · have hflag : (a == 0x20) = false := by simpa using ha
      unfold spaceRuns at hrun ih
      simp only [List.map_cons, runs, hflag, Bool.false_eq_true, ↓reduceIte] at hrun
      split at hrun
      · next first more hruns =>
        rw [hruns] at ih
        rcases List.mem_cons.1 hrun with rfl | hrun
        · rcases List.mem_cons.1 hc with rfl | hc
          · exact ⟨ha, List.mem_cons_self⟩
          · have := ih first List.mem_cons_self c hc
            exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩
        · have := ih run (List.mem_cons_of_mem _ hrun) c hc
          exact ⟨this.1, List.mem_cons_of_mem _ this.2⟩
      · rcases List.mem_singleton.1 hrun with rfl
        rcases List.mem_singleton.1 hc with rfl
        exact ⟨ha, List.mem_cons_self⟩

theorem spaceWords_space (s : List Nat) : spaceWords (0x20 :: s) = spaceWords s := by
  simp [spaceWords, spaceRuns_space]

/-- A word, then a SPACE: the word is the first word. -/
theorem spaceWords_append (s w : List Nat) (hw : w ≠ []) (h : ∀ c ∈ w, c ≠ 0x20) :
    spaceWords (w ++ 0x20 :: s) = w :: spaceWords s := by
  unfold spaceWords
  rw [spaceRuns_append s w h, List.filter_cons]
  simp [hw]

/-- Words joined by two SPACEs and ended by one are read back as they were. -/
theorem spaceWords_intercalate :
    ∀ ws : List (List Nat), ws ≠ [] → (∀ w ∈ ws, w ≠ [] ∧ ∀ c ∈ w, c ≠ 0x20) →
      spaceWords ([0x20, 0x20].intercalate ws ++ [0x20]) = ws
  | [], h, _ => absurd rfl h
  | [w], _, h => by
    have hw := h w List.mem_cons_self
    have : [0x20, 0x20].intercalate [w] ++ [0x20] = w ++ 0x20 :: [] := by
      simp [List.intercalate, List.intersperse]
    rw [this, spaceWords_append [] w hw.1 hw.2]
    rfl
  | w :: v :: rest, _, h => by
    have hw := h w List.mem_cons_self
    have ih := spaceWords_intercalate (v :: rest) (List.cons_ne_nil _ _)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have : [0x20, 0x20].intercalate (w :: v :: rest) ++ [0x20] =
        w ++ 0x20 :: 0x20 :: ([0x20, 0x20].intercalate (v :: rest) ++ [0x20]) := by
      simp [List.intercalate, List.intersperse]
    rw [this, spaceWords_append _ w hw.1 hw.2, spaceWords_space, ih]

/-- A character of words joined by a separator is in the separator or in a
word. -/
theorem mem_intercalate (sep : List Nat) (c : Nat) :
    ∀ ws : List (List Nat), c ∈ sep.intercalate ws → c ∈ sep ∨ ∃ w ∈ ws, c ∈ w
  | [], h => by simp [List.intercalate, List.intersperse] at h
  | [w], h => by
    have : c ∈ w := by simpa [List.intercalate, List.intersperse] using h
    exact .inr ⟨w, List.mem_cons_self, this⟩
  | w :: v :: rest, h => by
    have hsplit : sep.intercalate (w :: v :: rest) = w ++ sep ++ sep.intercalate (v :: rest) := by
      simp [List.intercalate, List.intersperse]
    rw [hsplit] at h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact .inr ⟨w, List.mem_cons_self, h⟩
      · exact .inl h
    · rcases mem_intercalate sep c (v :: rest) h with h | ⟨x, hx, hcx⟩
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hcx⟩

/-- 2.6.1 on a string without combining marks: two SPACEs, or the words of
the string between single SPACEs and joined by two. -/
theorem spaceHandling_no_marks (s : List Nat) (h : ∀ c ∈ s, isCombiningMark c = false) :
    spaceHandling s = [0x20, 0x20] ∨
    ∃ ws : List (List Nat), ws ≠ [] ∧ (∀ w ∈ ws, w ≠ [] ∧ ∀ c ∈ w, c ≠ 0x20 ∧ c ∈ s) ∧
      spaceHandling s = 0x20 :: ([0x20, 0x20].intercalate ws ++ [0x20]) := by
  unfold spaceHandling
  rw [words_no_marks s h]
  cases hws : spaceWords s with
  | nil => exact .inl rfl
  | cons w rest =>
    refine .inr ⟨w :: rest, List.cons_ne_nil _ _, ?_, rfl⟩
    intro x hx
    rw [← hws] at hx
    unfold spaceWords at hx
    have hx := List.mem_filter.1 hx
    exact ⟨by simpa using hx.2, spaceRuns_mem s x hx.1⟩

/-- SPACE is not a combining mark. -/
theorem space_not_mark : isCombiningMark 0x20 = false := by decide +kernel

/-- Step 6 adds nothing but SPACEs to a string without combining marks. -/
theorem insignificant_mem (k : Handling) (s : List Nat)
    (h : ∀ c ∈ s, isCombiningMark c = false) :
    ∀ c ∈ insignificant k s, c = 0x20 ∨ c ∈ s := by
  intro c hc
  cases k with
  | space =>
    simp only [insignificant] at hc
    rcases spaceHandling_no_marks s h with he | ⟨ws, _, hws, he⟩
    · rw [he] at hc
      exact .inl (by simpa using hc)
    · rw [he] at hc
      rcases List.mem_cons.1 hc with hc | hc
      · exact .inl hc
      · rcases List.mem_append.1 hc with hc | hc
        · rcases mem_intercalate _ c ws hc with hc | ⟨w, hw, hcw⟩
          · exact .inl (by simpa using hc)
          · exact .inr ((hws w hw).2 c hcw).2
        · exact .inl (by simpa using hc)
  | numeric =>
    simp only [insignificant, unflagged_flagged _ s h] at hc
    exact .inr (List.mem_filter.1 hc).1
  | telephone =>
    simp only [insignificant, unflagged_flagged _ s h] at hc
    exact .inr (List.mem_filter.1 hc).1

/-- Step 6 is idempotent on a string without combining marks. -/
theorem insignificant_idempotent (k : Handling) (s : List Nat)
    (h : ∀ c ∈ s, isCombiningMark c = false) :
    insignificant k (insignificant k s) = insignificant k s := by
  have hout : ∀ c ∈ insignificant k s, isCombiningMark c = false := by
    intro c hc
    rcases insignificant_mem k s h c hc with rfl | hc
    · exact space_not_mark
    · exact h c hc
  cases k with
  | space =>
    simp only [insignificant] at hout ⊢
    rcases spaceHandling_no_marks s h with he | ⟨ws, hne, hws, he⟩
    · rw [he]
      decide +kernel
    · rw [he] at hout ⊢
      have hwords : words (0x20 :: ([0x20, 0x20].intercalate ws ++ [0x20])) = ws := by
        rw [words_no_marks _ hout, spaceWords_space]
        exact spaceWords_intercalate ws hne fun w hw =>
          ⟨(hws w hw).1, fun c hc => ((hws w hw).2 c hc).1⟩
      unfold spaceHandling
      rw [hwords]
      cases ws with
      | nil => exact absurd rfl hne
      | cons w rest => rfl
  | numeric =>
    simp only [insignificant] at hout ⊢
    rw [unflagged_flagged _ _ hout, unflagged_flagged _ s h, List.filter_filter]
    simp
  | telephone =>
    simp only [insignificant] at hout ⊢
    rw [unflagged_flagged _ _ hout, unflagged_flagged _ s h, List.filter_filter]
    simp

/-! ## The whole preparation -/

/-- Preparing a prepared ISO 646 string gives it back. -/
theorem prepare_ascii_idempotent (p : Profile) (s t : List Nat)
    (hs : ∀ c ∈ s, c < 0x80) (h : prepare p s = some t) :
    prepare p t = some t := by
  have hmapped := map_iso646 p.fold s hs
  have hnfkc : nfkc (map p.fold s) = map p.fold s :=
    nfkc_iso646 _ fun c hc => (hmapped c hc).1
  have hmarks : ∀ c ∈ map p.fold s, isCombiningMark c = false :=
    fun c hc => (iso646_plain (hmapped c hc).1).2.2.1
  have ht := ((prepare_eq_some_iff p s t).1 h).2
  rw [hnfkc] at ht
  have hfixed : ∀ c ∈ t, MapFixed p.fold c := by
    intro c hc
    rw [ht] at hc
    rcases insignificant_mem p.handling _ hmarks c hc with rfl | hc
    · exact mapFixed_space p.fold
    · exact hmapped c hc
  have hsame : nfkc (map p.fold t) = t := by
    rw [map_mapFixed p.fold t hfixed]
    exact nfkc_iso646 t fun c hc => (hfixed c hc).1
  refine (prepare_eq_some_iff p t t).2 ⟨?_, ?_⟩
  · rw [hsame]
    exact fun c hc => (iso646_plain (hfixed c hc).1).2.2.2
  · rw [hsame, ht, insignificant_idempotent p.handling _ hmarks]

end Charsets
