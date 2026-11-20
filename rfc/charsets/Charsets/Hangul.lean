import Charsets.Normalize

/-!
# Hangul syllables are in Normalization Form KC

Every precomposed Hangul syllable decomposes to its jamo and composes back
to itself (UAX #15 Annex 10), so `nfkc [s] = [s]` for each of the 11,172
syllables. Proved by arithmetic, not by running them.
-/

namespace Charsets

/-- A starter goes last in canonical order. -/
theorem insertOrdered_starter (c : Nat) (reversed : List Nat) (h : combiningClass c = 0) :
    insertOrdered c reversed = c :: reversed := by
  cases reversed <;> simp [insertOrdered, h]

/-- Canonical ordering leaves a string of starters as it is. -/
theorem reorder_starters (l : List Nat) (h : ∀ c ∈ l, combiningClass c = 0) : reorder l = l := by
  have key : ∀ (l acc : List Nat), (∀ c ∈ l, combiningClass c = 0) →
      l.foldl (fun reversed c => insertOrdered c reversed) acc = l.reverse ++ acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons a l ih =>
      intro acc hl
      rw [List.foldl_cons, insertOrdered_starter a acc (hl a List.mem_cons_self),
        ih (a :: acc) fun c hc => hl c (List.mem_cons_of_mem _ hc), List.reverse_cons,
        List.append_assoc]
      rfl
  rw [reorder_eq_reference]
  unfold reorderReference
  rw [key l [] h, List.append_nil, List.reverse_reverse]

/-- A leading consonant and a vowel compose to their syllable. -/
theorem composePair_lv (i : Nat) (hi : i < 11172) :
    composePair (0x1100 + i / 588) (0x1161 + i % 588 / 28) = some (0xAC00 + (i - i % 28)) := by
  have h1 : hangulLBase ≤ 0x1100 + i / 588 ∧ 0x1100 + i / 588 < hangulLBase + hangulLCount ∧
      hangulVBase ≤ 0x1161 + i % 588 / 28 ∧
      0x1161 + i % 588 / 28 < hangulVBase + hangulVCount := by
    unfold hangulLBase hangulLCount hangulVBase hangulVCount
    omega
  simp only [composePair, hangulCompose, h1, and_self, ↓reduceIte]
  simp only [hangulSBase, hangulLBase, hangulVBase, hangulVCount, hangulTCount, Option.some.injEq]
  omega

/-- A syllable without trailing consonant and a trailing consonant compose
to their syllable. -/
theorem composePair_lvt (i : Nat) (hi : i < 11172) (ht : i % 28 ≠ 0) :
    composePair (0xAC00 + (i - i % 28)) (0x11A7 + i % 28) = some (0xAC00 + i) := by
  have h1 : ¬ (hangulLBase ≤ 0xAC00 + (i - i % 28) ∧
      0xAC00 + (i - i % 28) < hangulLBase + hangulLCount ∧
      hangulVBase ≤ 0x11A7 + i % 28 ∧ 0x11A7 + i % 28 < hangulVBase + hangulVCount) := by
    unfold hangulLBase hangulLCount hangulVBase hangulVCount
    omega
  have h2 : isHangulSyllable (0xAC00 + (i - i % 28)) = true ∧
      (0xAC00 + (i - i % 28) - hangulSBase) % hangulTCount = 0 ∧
      hangulTBase < 0x11A7 + i % 28 ∧ 0x11A7 + i % 28 < hangulTBase + hangulTCount := by
    refine ⟨?_, ?_⟩
    · unfold isHangulSyllable hangulSBase hangulSCount
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    · unfold hangulSBase hangulTCount hangulTBase
      omega
  simp only [composePair, hangulCompose, h1, h2, and_self, ↓reduceIte]
  simp only [hangulTBase, Option.some.injEq]
  omega

/-- A Hangul syllable is its own Normalization Form KC. -/
theorem nfkc_hangul {s : Nat} (hs : isHangulSyllable s = true) : nfkc [s] = [s] := by
  have hb := hangul_bounds hs
  have hj := hangulDecompose_jamo hs
  have hclass : ∀ c ∈ hangulDecompose s, combiningClass c = 0 := fun c hc => (hj c hc).fixed.2
  unfold nfkc
  rw [decompose_hangul hs, reorder_starters _ hclass]
  rw [compose_eq_reference]
  -- Write the syllable as its index.
  obtain ⟨i, rfl⟩ : ∃ i, s = 0xAC00 + i := ⟨s - 0xAC00, by omega⟩
  have hi : i < 11172 := by omega
  have hl : combiningClass (0x1100 + i / 588) = 0 :=
    (IsJamo.fixed (j := 0x1100 + i / 588) (by unfold IsJamo; omega)).2
  have hlv := composePair_lv i hi
  have hd : hangulDecompose (0xAC00 + i) =
      if i % 28 = 0 then [0x1100 + i / 588, 0x1161 + i % 588 / 28]
      else [0x1100 + i / 588, 0x1161 + i % 588 / 28, 0x11A7 + i % 28] := by
    unfold hangulDecompose hangulSBase hangulLBase hangulVBase hangulTBase hangulVCount
      hangulTCount
    by_cases ht : i % 28 = 0
    · simp [ht]
    · simp [ht]
  rw [hd]
  by_cases ht : i % 28 = 0
  · simp only [ht, ↓reduceIte, composeReference, List.foldl_cons, List.foldl_nil, composeStep, blocked,
      isStarter, hl, hlv, List.any_nil, beq_self_eq_true, List.append_nil, List.nil_append,
      Option.toList_some, Option.toList_none, List.reverse_cons, List.reverse_nil,
      Bool.false_eq_true]
    rw [show i - 0 = i by omega]
  · have hlvt := composePair_lvt i hi ht
    simp only [ht, ↓reduceIte, composeReference, List.foldl_cons, List.foldl_nil, composeStep, blocked,
      isStarter, hl, hlv, hlvt, List.any_nil, beq_self_eq_true, List.append_nil, List.nil_append,
      Option.toList_some, Option.toList_none, List.reverse_cons, List.reverse_nil,
      Bool.false_eq_true]

end Charsets
