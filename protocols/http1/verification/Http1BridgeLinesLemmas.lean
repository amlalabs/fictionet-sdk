import Http1BridgeLinesFacts

/-! # The lines of a section: facts about the reference

How `split`, `verdictAt` and `ref` of `Http1BridgeLinesFacts` change when one
more octet, or a run of octets, is read. Imports no translation. -/

namespace Http1BridgeLinesFacts

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

/-- Induction on a list from its end. -/
theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P [])
    (h1 : ∀ s x, P s → P (s ++ [x])) (s : List α) : P s := by
  rw [← List.reverse_reverse s]
  generalize s.reverse = r
  induction r with
  | nil => exact h0
  | cons x r ih => rw [List.reverse_cons]; exact h1 _ _ ih

/-! ## Splitting -/

theorem split_nil : split [] = some ([], []) := rfl

theorem split_snoc (s : Bytes) (x : Byte) : split (s ++ [x]) = splitStep (split s) x := by
  simp [split, List.foldl_append]

theorem splitStep_none (x : Byte) : splitStep none x = none := rfl

theorem split_append_none (s u : Bytes) (h : split s = none) : split (s ++ u) = none := by
  induction u using snoc_ind with
  | h0 => simpa using h
  | h1 u x ih =>
    rw [← List.append_assoc, split_snoc, ih]
    rfl

theorem splitStep_other (ls : List Bytes) (t : Bytes) (x : Byte) (hx : x ≠ bLF) :
    splitStep (some (ls, t)) x = some (ls, t ++ [x]) := by
  simp [splitStep, hx]

theorem splitStep_crlf (ls : List Bytes) (t : Bytes) (ht : t.getLast? = some bCR) :
    splitStep (some (ls, t)) bLF = some (ls ++ [t.dropLast], []) := by
  simp [splitStep, ht]

theorem splitStep_bare (ls : List Bytes) (t : Bytes) (ht : t.getLast? ≠ some bCR) :
    splitStep (some (ls, t)) bLF = none := by
  simp [splitStep, ht]

/-- Octets with no LF are added to the unfinished line. -/
theorem split_append_run (s u : Bytes) (ls : List Bytes) (t : Bytes) (h : split s = some (ls, t))
    (hu : bLF ∉ u) : split (s ++ u) = some (ls, t ++ u) := by
  induction u using snoc_ind with
  | h0 => simpa using h
  | h1 u x ih =>
    have hu' : bLF ∉ u := fun hm => hu (List.mem_append_left _ hm)
    have hx : x ≠ bLF := fun he => hu (by simp [he])
    rw [← List.append_assoc, split_snoc, ih hu', splitStep_other _ _ _ hx, List.append_assoc]

theorem joinLines_app (a b : List Bytes) : joinLines (a ++ b) = joinLines a ++ joinLines b := by
  induction a with
  | nil => rfl
  | cons l a ih =>
    simp only [List.cons_append, joinLines, List.foldr_cons] at ih ⊢
    rw [ih]
    simp

/-- What `split` gives is a cut of the octets into lines and the rest. -/
theorem split_shape (s : Bytes) (ls : List Bytes) (t : Bytes) (h : split s = some (ls, t)) :
    s = joinLines ls ++ t ∧ bLF ∉ t ∧ ∀ l ∈ ls, bLF ∉ l := by
  induction s using snoc_ind generalizing ls t with
  | h0 =>
    simp [split_nil] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [joinLines]
  | h1 s x ih =>
    rw [split_snoc] at h
    cases hs : split s with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨ls0, t0⟩ := p
      obtain ⟨e0, n0, a0⟩ := ih ls0 t0 hs
      rw [hs] at h
      by_cases hx : x = bLF
      · subst hx
        by_cases hc : t0.getLast? = some bCR
        · rw [splitStep_crlf _ _ hc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨ys, rfl⟩ : ∃ ys, t0 = ys ++ [bCR] := List.getLast?_eq_some_iff.mp hc
          rw [List.dropLast_concat]
          refine ⟨?_, by simp, ?_⟩
          · have hj : joinLines (ls0 ++ [ys]) = joinLines ls0 ++ (ys ++ CRLF) := by
              rw [joinLines_app]; simp [joinLines]
            rw [hj, e0]
            simp [CRLF]
          · intro l hl
            rcases List.mem_append.mp hl with hl | hl
            · exact a0 l hl
            · simp only [List.mem_singleton] at hl
              subst hl
              exact fun hm => n0 (List.mem_append_left _ hm)
        · rw [splitStep_bare _ _ hc] at h
          cases h
      · rw [splitStep_other _ _ _ hx] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by rw [e0, List.append_assoc], ?_, a0⟩
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨n0, fun he => hx he.symm⟩

/-- Where the unfinished line starts. -/
theorem off_length_eq (ls : List Bytes) : off ls ls.length = (joinLines ls).length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [off, List.take_length, joinLines, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_append] at ih ⊢
    rw [ih]
    simp [CRLF]

theorem split_length (s : Bytes) (ls : List Bytes) (t : Bytes) (h : split s = some (ls, t)) :
    s.length = off ls ls.length + t.length := by
  rw [off_length_eq, (split_shape s ls t h).1, List.length_append]

theorem off_snoc (ls : List Bytes) (l : Bytes) (i : Nat) (hi : i ≤ ls.length) :
    off (ls ++ [l]) i = off ls i := by
  simp [off, List.take_append_of_le_length hi]

theorem off_snoc_length (ls : List Bytes) (l : Bytes) :
    off (ls ++ [l]) (ls.length + 1) = off ls ls.length + l.length + 2 := by
  unfold off
  rw [List.take_of_length_le (by simp), List.take_of_length_le (Nat.le_refl _)]
  simp [List.sum_append]
  omega

theorem off_mono (ls : List Bytes) (i j : Nat) (h : i ≤ j) : off ls i ≤ off ls j := by
  unfold off
  have : ls.take i = (ls.take j).take i := by
    rw [List.take_take]; congr 1; omega
  rw [this]
  generalize ls.take j = l
  clear this h
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := ih i; omega

end Http1BridgeLinesFacts
