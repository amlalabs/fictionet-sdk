import Batteries.Data.String.Lemmas

/-! # `String.splitOn` as a list split

The spec's `originKey` (RFC 3986 sections 3.2 and 6.2.3) splits strings
with Lean's `String.splitOn`, which works on UTF-8 byte positions
(`String.splitOnAux`). This file proves that it is the leftmost,
non-overlapping split of the character list (`splitL`), for every nonempty
separator: `splitOn_eq`. No translation is imported.
-/

namespace Http2EngineSplit

open String

/-- The leftmost, non-overlapping split of a list at `sep`: the parts
between the occurrences, in order. -/
def splitL {α : Type} [BEq α] (sep : List α) : List α → List (List α)
  | [] => [[]]
  | c :: cs =>
    if sep ≠ [] ∧ sep.isPrefixOf (c :: cs) = true then
      [] :: splitL sep ((c :: cs).drop sep.length)
    else (splitL sep cs).modifyHead (c :: ·)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  · have : sep.length ≠ 0 := by simpa using ‹_ ∧ _›.1
    omega

theorem splitL_nil {α : Type} [BEq α] (sep : List α) : splitL sep [] = [[]] := by
  rw [splitL]

theorem splitL_cons {α : Type} [BEq α] (sep : List α) (c : α) (cs : List α) :
    splitL sep (c :: cs) =
      if sep ≠ [] ∧ sep.isPrefixOf (c :: cs) = true then
        [] :: splitL sep ((c :: cs).drop sep.length)
      else (splitL sep cs).modifyHead (c :: ·) := by
  rw [splitL]

theorem modifyHead_modifyHead {α : Type} (l : List α) (f g : α → α) :
    (l.modifyHead f).modifyHead g = l.modifyHead (g ∘ f) := by
  cases l <;> rfl

theorem modifyHead_id {α : Type} (l : List α) : l.modifyHead (fun x => x) = l := by
  cases l <;> rfl

theorem isPrefixOf_append {α : Type} [BEq α] [LawfulBEq α] (p q : List α) :
    p.isPrefixOf (p ++ q) = true := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

/-- A list no longer than a proper prefix of the separator is one part. -/
theorem splitL_short {α : Type} [BEq α] [LawfulBEq α] (sep : List α) :
    ∀ (l : List α), l.length < sep.length → splitL sep l = [l]
  | [], _ => splitL_nil sep
  | c :: cs, h => by
    rw [splitL_cons]
    have hn : sep.isPrefixOf (c :: cs) = false := by
      cases hp : sep.isPrefixOf (c :: cs)
      · rfl
      · have := (List.isPrefixOf_iff_prefix.1 hp).length_le
        omega
    simp only [hn, Bool.false_eq_true, and_false, ↓reduceIte]
    rw [splitL_short sep cs (by simp at h; omega)]
    rfl

/-- One more element in the list costs at least the factor `k`. -/
theorem mul_step (x y k : Nat) (h : x < y) : x * k + k ≤ y * k := by
  have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
  simpa [Nat.succ_mul] using this

/-- A separator whose next element differs from `c` is not a prefix. -/
theorem not_prefix {α : Type} [BEq α] [LawfulBEq α] (m sr rest : List α) (c d : α)
    (hsr : sr.head? = some d) (hne : (c == d) = false) :
    (m ++ sr).isPrefixOf (m ++ c :: rest) = false := by
  induction m with
  | nil =>
    cases sr with
    | nil => simp at hsr
    | cons d' sr =>
      simp at hsr; subst hsr
      simp [List.isPrefixOf]
      intro h; subst h; simp at hne
  | cons a m ih => simp [ih]

/-- The invariant of `String.splitOnAux`: `b` starts the current part, the
part so far is `cur`, and the first `matched` characters of `sep` have just
been matched. -/
theorem splitOnAux_eq (s sep : String) (hsep : sep.toList ≠ []) :
    ∀ (n : Nat) (pre cur matched rest sr : List Char) (r : List String) (b i j : Pos.Raw),
      (matched ++ rest).length * (sep.toList.length + 1) + sr.length < n →
      s.toList = pre ++ cur ++ matched ++ rest →
      sep.toList = matched ++ sr → sr ≠ [] →
      b = ⟨utf8Len pre⟩ → i = ⟨utf8Len pre + utf8Len cur + utf8Len matched⟩ →
      j = ⟨utf8Len matched⟩ →
      splitOnAux s sep b i j r =
        r.reverse ++ ((splitL sep.toList (matched ++ rest)).modifyHead (cur ++ ·)).map ofList := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
  intro pre cur matched rest sr r b i j hn hs hsr hsr0 hb hi hj
  subst hb hi hj
  have hS : s = ofList (pre ++ cur ++ matched ++ rest) := by
    rw [← hs, String.ofList_toList]
  have hP : sep = ofList (matched ++ sr) := by
    rw [← hsr, String.ofList_toList]
  rw [splitOnAux]
  cases rest with
  | nil =>
    have hend : Pos.Raw.atEnd s ⟨utf8Len pre + utf8Len cur + utf8Len matched⟩ = true := by
      rw [hS, show utf8Len pre + utf8Len cur + utf8Len matched = utf8Len (pre ++ cur ++ matched) by
        simp [utf8Len_append, Nat.add_assoc]]
      exact (atEnd_of_valid (pre ++ cur ++ matched) []).2 rfl
    simp only [hend, ↓reduceIte]
    have hext : Pos.Raw.extract s ⟨utf8Len pre⟩ ⟨utf8Len pre + utf8Len cur + utf8Len matched⟩ =
        ofList (cur ++ matched) := by
      rw [hS, show utf8Len pre + utf8Len cur + utf8Len matched =
        utf8Len pre + utf8Len (cur ++ matched) by simp [utf8Len_append]; omega]
      simpa using extract_of_valid pre (cur ++ matched) []
    rw [hext]
    have hlen : (matched ++ []).length < sep.toList.length := by
      rw [hsr]; simp; cases sr <;> simp_all
    rw [splitL_short _ _ hlen]
    simp
  | cons c rest =>
    have hend : Pos.Raw.atEnd s ⟨utf8Len pre + utf8Len cur + utf8Len matched⟩ = false := by
      rw [hS, show utf8Len pre + utf8Len cur + utf8Len matched = utf8Len (pre ++ cur ++ matched) by
        simp [utf8Len_append, Nat.add_assoc]]
      have := (atEnd_of_valid (pre ++ cur ++ matched) (c :: rest))
      simp only [List.append_assoc] at this ⊢
      cases h : Pos.Raw.atEnd (ofList (pre ++ (cur ++ (matched ++ c :: rest))))
        ⟨utf8Len (pre ++ cur ++ matched)⟩ <;> simp_all
    simp only [hend, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨d, sr', rfl⟩ := List.exists_cons_of_ne_nil hsr0
    have hget : Pos.Raw.get s ⟨utf8Len pre + utf8Len cur + utf8Len matched⟩ = c := by
      rw [hS, show utf8Len pre + utf8Len cur + utf8Len matched = utf8Len (pre ++ cur ++ matched) by
        simp [utf8Len_append, Nat.add_assoc]]
      simpa using get_of_valid (pre ++ cur ++ matched) (c :: rest)
    have hgetp : Pos.Raw.get sep ⟨utf8Len matched⟩ = d := by
      rw [hP]; simpa using get_of_valid matched (d :: sr')
    rw [hget, hgetp]
    by_cases hcd : (c == d) = true
    · have hcd' : c = d := by simpa using hcd
      subst hcd'
      simp only [hcd, ↓reduceIte]
      have hnext : Pos.Raw.next s ⟨utf8Len pre + utf8Len cur + utf8Len matched⟩ =
          ⟨utf8Len pre + utf8Len cur + utf8Len (matched ++ [c])⟩ := by
        rw [hS, show utf8Len pre + utf8Len cur + utf8Len matched = utf8Len (pre ++ cur ++ matched) by
          simp [utf8Len_append, Nat.add_assoc]]
        rw [show pre ++ cur ++ matched ++ c :: rest = (pre ++ cur ++ matched) ++ c :: rest by simp]
        rw [next_of_valid]
        simp [utf8Len_append]; omega
      have hnextp : Pos.Raw.next sep ⟨utf8Len matched⟩ = ⟨utf8Len (matched ++ [c])⟩ := by
        rw [hP, next_of_valid]; simp [utf8Len_append]
      rw [hnext, hnextp]
      cases sr' with
      | nil =>
        have hendp : Pos.Raw.atEnd sep ⟨utf8Len (matched ++ [c])⟩ = true := by
          rw [hP]; simpa using (atEnd_of_valid (matched ++ [c]) []).2 rfl
        simp only [hendp, ↓reduceIte]
        have hun : Pos.Raw.unoffsetBy
            (⟨utf8Len pre + utf8Len cur + utf8Len (matched ++ [c])⟩ : Pos.Raw) ⟨utf8Len (matched ++ [c])⟩ =
            ⟨utf8Len pre + utf8Len cur⟩ := by
          simp [Pos.Raw.unoffsetBy]
        rw [hun]
        have hext : Pos.Raw.extract s ⟨utf8Len pre⟩ ⟨utf8Len pre + utf8Len cur⟩ = ofList cur := by
          rw [hS]
          simpa [List.append_assoc] using extract_of_valid pre cur (matched ++ c :: rest)
        rw [hext]
        rw [ih (pre ++ cur ++ (matched ++ [c])) [] [] rest (matched ++ [c]) _
          ⟨utf8Len pre + utf8Len cur + utf8Len (matched ++ [c])⟩
          ⟨utf8Len pre + utf8Len cur + utf8Len (matched ++ [c])⟩ 0 ?_
          (by simp [hs]) (by simp [hsr]) (by simp) (by simp [utf8Len_append, Nat.add_assoc])
          (by simp [utf8Len_append, Nat.add_assoc]) rfl]
        · have hpre : (sep.toList).isPrefixOf (matched ++ c :: rest) = true := by
            rw [hsr, show matched ++ c :: rest = (matched ++ [c]) ++ rest by simp]
            exact isPrefixOf_append _ _
          have hlen : sep.toList.length = (matched ++ [c]).length := by rw [hsr]
          have hsplit : splitL sep.toList (matched ++ c :: rest) = [] :: splitL sep.toList rest := by
            obtain ⟨x, xs, hx⟩ : ∃ x xs, matched ++ c :: rest = x :: xs := by
              cases matched with
              | nil => exact ⟨c, rest, rfl⟩
              | cons m ms => exact ⟨m, ms ++ c :: rest, rfl⟩
            rw [hx] at hpre
            rw [hx, splitL_cons]
            simp only [ne_eq, hsep, not_false_eq_true, hpre, and_self, ↓reduceIte]
            rw [← hx, hlen, show matched ++ c :: rest = (matched ++ [c]) ++ rest by simp,
              List.drop_left]
          rw [hsplit]
          simp [modifyHead_id]
        · have key := mul_step rest.length (matched ++ c :: rest).length (sep.toList.length + 1)
            (by simp; omega)
          have hl : (matched ++ [c]).length = sep.toList.length := by rw [hsr]
          rw [List.nil_append]
          omega
      | cons e sr'' =>
        have hendp : Pos.Raw.atEnd sep ⟨utf8Len (matched ++ [c])⟩ = false := by
          rw [hP]
          have := atEnd_of_valid (matched ++ [c]) (e :: sr'')
          simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
          cases h : Pos.Raw.atEnd (ofList (matched ++ c :: e :: sr'')) ⟨utf8Len (matched ++ [c])⟩ <;>
            simp_all
        simp only [hendp, Bool.false_eq_true, ↓reduceIte]
        rw [ih pre cur (matched ++ [c]) rest (e :: sr'') r _ _ _ ?_ (by simp [hs])
          (by simp [hsr]) (by simp) rfl rfl rfl]
        · simp
        · rw [show matched ++ [c] ++ rest = matched ++ c :: rest by simp]
          simp only [List.length_cons] at hn ⊢
          omega
    · have hcd' : (c == d) = false := by simpa using hcd
      simp only [hcd', Bool.false_eq_true, ↓reduceIte]
      have hnp : (sep.toList).isPrefixOf (matched ++ c :: rest) = false := by
        rw [hsr]; exact not_prefix matched (d :: sr') rest c d rfl hcd'
      cases matched with
      | nil =>
        have hun : Pos.Raw.unoffsetBy
            (⟨utf8Len pre + utf8Len cur + utf8Len ([] : List Char)⟩ : Pos.Raw) ⟨utf8Len ([] : List Char)⟩ =
            ⟨utf8Len (pre ++ cur)⟩ := by
          simp [Pos.Raw.unoffsetBy, utf8Len_append]
        rw [hun]
        have hnext : Pos.Raw.next s ⟨utf8Len (pre ++ cur)⟩ =
            ⟨utf8Len pre + utf8Len (cur ++ [c]) + utf8Len ([] : List Char)⟩ := by
          rw [hS, show pre ++ cur ++ [] ++ c :: rest = (pre ++ cur) ++ c :: rest by simp]
          rw [next_of_valid]
          simp [utf8Len_append]; omega
        rw [hnext]
        rw [ih pre (cur ++ [c]) [] rest (d :: sr') r ⟨utf8Len pre⟩
          ⟨utf8Len pre + utf8Len (cur ++ [c]) + utf8Len ([] : List Char)⟩ 0 ?_ (by simp [hs]) (by simp [hsr])
          (by simp) rfl rfl rfl]
        · rw [List.nil_append, List.nil_append, splitL_cons]
          simp only [List.nil_append] at hnp
          simp only [hnp, Bool.false_eq_true, and_false, ↓reduceIte, modifyHead_modifyHead]
          simp [Function.comp_def]
        · have key := mul_step rest.length (rest.length + 1) (sep.toList.length + 1) (by omega)
          have hl : sep.toList.length = sr'.length + 1 := by rw [hsr]; simp
          rw [List.nil_append]; rw [List.nil_append] at hn
          simp only [List.length_cons] at hn ⊢
          omega
      | cons m0 ms =>
        have hun : Pos.Raw.unoffsetBy
            (⟨utf8Len pre + utf8Len cur + utf8Len (m0 :: ms)⟩ : Pos.Raw) ⟨utf8Len (m0 :: ms)⟩ =
            ⟨utf8Len (pre ++ cur)⟩ := by
          simp [Pos.Raw.unoffsetBy, utf8Len_append]
        rw [hun]
        have hnext : Pos.Raw.next s ⟨utf8Len (pre ++ cur)⟩ =
            ⟨utf8Len pre + utf8Len (cur ++ [m0]) + utf8Len ([] : List Char)⟩ := by
          rw [hS, show pre ++ cur ++ (m0 :: ms) ++ c :: rest = (pre ++ cur) ++ m0 :: (ms ++ c :: rest)
            by simp]
          rw [next_of_valid]
          simp [utf8Len_append]; omega
        rw [hnext]
        have hsep' : sep.toList.length = ms.length + sr'.length + 2 := by rw [hsr]; simp; omega
        rw [ih pre (cur ++ [m0]) [] (ms ++ c :: rest) sep.toList r ⟨utf8Len pre⟩
          ⟨utf8Len pre + utf8Len (cur ++ [m0]) + utf8Len ([] : List Char)⟩ 0 ?_ (by simp [hs])
          (by simp) hsep rfl rfl rfl]
        · rw [List.nil_append, List.cons_append, splitL_cons]
          simp only [List.cons_append] at hnp
          simp only [hnp, Bool.false_eq_true, and_false, ↓reduceIte, modifyHead_modifyHead]
          simp [Function.comp_def]
        · have key := mul_step (ms ++ c :: rest).length ((m0 :: ms) ++ c :: rest).length
            (sep.toList.length + 1) (by simp)
          rw [List.nil_append]
          simp only [List.length_cons] at hn
          omega

/-- `String.splitOn` at a nonempty separator is `splitL` of the characters. -/
theorem splitOn_eq (s sep : String) (hsep : sep.toList ≠ []) :
    s.splitOn sep = (splitL sep.toList s.toList).map ofList := by
  have hne : (sep == "") = false := by
    cases h : (sep == "")
    · rfl
    · exfalso; apply hsep; simp at h; subst h; rfl
  simp only [String.splitOn, hne, Bool.false_eq_true, ↓reduceIte]
  have := splitOnAux_eq s sep hsep
    ((s.toList).length * (sep.toList.length + 1) + sep.toList.length + 1) [] [] [] s.toList
    sep.toList [] 0 0 0 (by simp) (by simp) (by simp) hsep rfl rfl rfl
  simpa [modifyHead_id] using this

end Http2EngineSplit
