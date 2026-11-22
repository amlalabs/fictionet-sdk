import Http1RfcLinesServer4

/-! # The lines of a request head, in the words of the RFC spec: the whole

`ref (srvLB lim)` against the RFC spec as a whole: when it settles nothing
(item 2), what it finds in a complete head (item 4), and where the lines it
keeps are in the octets (item 10). -/

namespace Http1Rfc.Lines

open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts Http1Spec.Ref.ServerFacts
  Http1BridgeLinesFacts

set_option autoImplicit false

theorem take_append_drop_settled (B : LB) (w : Bytes) :
    w.take (settledAt B w) ++ w.drop (settledAt B w) = w := List.take_append_drop _ _

/-! ## Nothing settled (item 2) -/

/-- A head that is not complete, not past the limits, and can still become a
request-line with a method and target within the limits: the reference settles
nothing. -/
theorem srv_more_of (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (hnc : ¬ headComplete ch w) (hnl : ¬ headerTooLargeAt lim ch w)
    (hex : ∃ ext start fls rest m t v, HeadSplit ch true (w ++ ext) start fls rest ∧
      RecvRequestWords ch start m t v ∧ m.length ≤ lim.maxMethod ∧ t.length ≤ lim.maxTarget) :
    (ref (srvLB lim) w).out = .more := by
  obtain ⟨ext, S, fls, rest, m, t, v, hsp, hw, hm, ht⟩ := hex
  have hw' : w.take (settledAt (srvLB lim) w) ++ (w.drop (settledAt (srvLB lim) w) ++ ext) =
      w ++ ext := by rw [← List.append_assoc, take_append_drop_settled]
  have hsp' : HeadSplit ch true (w.take (settledAt (srvLB lim) w) ++
      (w.drop (settledAt (srvLB lim) w) ++ ext)) S fls rest := by rw [hw']; exact hsp
  cases h : (ref (srvLB lim) w).out with
  | done n =>
    obtain ⟨_, _, _, _, _, hsa, _⟩ := srv_done lim ch hS w n (Or.inl h)
    exact absurd ⟨_, _, _, hsa⟩ hnc
  | doneOver n =>
    obtain ⟨_, _, _, _, _, hsa, _⟩ := srv_done lim ch hS w n (Or.inr h)
    exact absurd ⟨_, _, _, hsa⟩ hnc
  | bareLF =>
    exact absurd ⟨_, S, fls, rest, hsp'.1⟩ (srv_bareLF lim ch hS w (Or.inl h)).1
  | bareLFOver =>
    exact absurd ⟨_, S, fls, rest, hsp'.1⟩ (srv_bareLF lim ch hS w (Or.inr h)).1
  | tooLarge =>
    exfalso
    apply hnl
    have hl := (srv_tooLarge lim ch hS w h).1
    rw [large_iff lim ch hS] at hl ⊢
    have := headerTooLargeB_append lim ch _ (w.drop (settledAt (srvLB lim) w)) hl
    rwa [take_append_drop_settled] at this
  | start f =>
    exfalso
    cases f with
    | target =>
      have := (srv_target lim ch hS w h).2 _ _ _ _ _ _ _ hsp' hw
      omega
    | method =>
      have := (srv_method lim ch hS w h).1.2 _ _ _ _ _ _ _ hsp' hw
      omega
    | bad => exact srv_bad_words lim ch hS w h _ _ _ _ _ _ _ hsp'.1 hw
  | more => rfl

/-! ## A complete head (item 4) -/

/-- A complete head in `w`: the reference ends it where it ends, or stops
before its end at a size limit the octets up to its last LF are past, or at a
request-line the server will not read. -/
theorem srv_complete (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (start : Bytes) (fls : List Bytes) (rest : Bytes) (hsa : HeadSplitAny ch true w start fls rest) :
    (ref (srvLB lim) w).out = .done (w.length - rest.length) ∨
      (ref (srvLB lim) w).out = .doneOver (w.length - rest.length) ∨
      ((ref (srvLB lim) w).out = .tooLarge ∧
        headerTooLargeAt lim ch (w.take (w.length - rest.length - 1))) ∨
      ∃ f, (ref (srvLB lim) w).out = .start f := by
  have hc := (headOf_complete_iff ch hS.lf true _ _ _ _).mpr hsa
  obtain ⟨head, hw, hhead⟩ := headOf_complete_length ch true w start fls rest hc
  have hn : w.length - rest.length = head.length := by rw [hw]; simp
  -- the done verdicts end the head where it ends
  have hdone : ∀ n, ((ref (srvLB lim) w).out = .done n ∨ (ref (srvLB lim) w).out = .doneOver n) →
      n = w.length - rest.length := by
    intro n hd
    obtain ⟨hnw, _, _, _, _, hsa', _⟩ := srv_done lim ch hS w n hd
    have hc' := (headOf_complete_iff ch hS.lf true _ _ _ _).mpr hsa'
    rw [hc] at hc'
    cases hc'
    simp
    omega
  cases h : (ref (srvLB lim) w).out with
  | done n => rw [hdone n (Or.inl h)]; exact Or.inl rfl
  | doneOver n => rw [hdone n (Or.inr h)]; exact Or.inr (Or.inl rfl)
  | tooLarge =>
    right; right; left
    refine ⟨rfl, ?_⟩
    obtain ⟨hl, hnc, _⟩ := srv_tooLarge lim ch hS w h
    have hk : settledAt (srvLB lim) w < head.length := by
      apply Nat.lt_of_not_le
      intro hle
      apply hnc
      have e : ∀ K, head.length ≤ K → w.take K = head ++ rest.take (K - head.length) := by
        intro K hK
        rw [hw, List.take_append, List.take_of_length_le hK]
      rw [e _ hle]
      have := headOf_complete_append ch true head (rest.take (settledAt (srvLB lim) w - head.length))
        start fls [] hhead
      exact ⟨_, _, _, (headOf_complete_iff ch hS.lf true _ _ _ _).mp this⟩
    rw [large_iff lim ch hS] at hl ⊢
    have e : w.take (w.length - rest.length - 1) =
        w.take (settledAt (srvLB lim) w) ++
          (w.take (w.length - rest.length - 1)).drop (settledAt (srvLB lim) w) := by
      conv => lhs; rw [← List.take_append_drop (settledAt (srvLB lim) w)
        (w.take (w.length - rest.length - 1))]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [e]
    exact headerTooLargeB_append lim ch _ _ hl
  | bareLF =>
    exfalso
    apply (srv_bareLF lim ch hS w (Or.inl h)).1
    exact ⟨w.drop (settledAt (srvLB lim) w), start, fls, rest,
      by rw [take_append_drop_settled]; exact hsa⟩
  | bareLFOver =>
    exfalso
    apply (srv_bareLF lim ch hS w (Or.inr h)).1
    exact ⟨w.drop (settledAt (srvLB lim) w), start, fls, rest,
      by rw [take_append_drop_settled]; exact hsa⟩
  | start f => exact Or.inr (Or.inr (Or.inr ⟨f, rfl⟩))
  | more => exact absurd ⟨start, fls, rest, hsa⟩ (srv_more lim ch hS w h).1

/-! ## Where the lines are (item 10) -/

theorem dropLast_append_getLast' {α : Type} (l : List α) : l.dropLast ++ l.getLast?.toList = l := by
  by_cases h : l = []
  · subst h; rfl
  · rw [List.getLast?_eq_some_getLast h]
    exact List.dropLast_concat_getLast h

/-- Line `j` of lines `ls` starts at `off ls j` in octets that start with them,
and the next one starts after it and its CRLF. -/
theorem line_at (ls : List Bytes) (X : Bytes) (j : Nat) (hj : j < ls.length) :
    off ls j + ls[j].length ≤ (joinLines ls ++ X).length ∧
      ((joinLines ls ++ X).drop (off ls j)).take ls[j].length = ls[j] ∧
      off ls (j + 1) = off ls j + ls[j].length + 2 := by
  have hsplit : ls = ls.take j ++ ls[j] :: ls.drop (j + 1) := by
    conv => lhs; rw [← List.take_append_drop j ls]
    rw [List.drop_eq_getElem_cons hj]
  have hjoin : joinLines ls ++ X =
      joinLines (ls.take j) ++ (ls[j] ++ (bCR :: bLF :: (joinLines (ls.drop (j + 1)) ++ X))) := by
    conv => lhs; rw [hsplit]
    rw [joinLines_append, joinLines_cons]
    simp
  have ho : off ls j = (joinLines (ls.take j)).length := off_eq_join ls j
  refine ⟨?_, ?_, ?_⟩
  · rw [hjoin, ho]; simp
  · rw [hjoin, ho, List.drop_left, List.take_left]
  · have h1 : ls.take (j + 1) = ls.take j ++ [ls[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj]
      rfl
    rw [off_eq_join ls (j + 1), h1, joinLines_append, ho, joinLines_cons, joinLines_nil]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The field lines a scan keeps, with their offsets: the lines of `ls` from
the `c`-th on. -/
def fieldsFrom (ls : List Bytes) (c : Nat) : List (Nat × Bytes) :=
  ((ls.drop c).zipIdx 0).map (fun x : Bytes × Nat => (off ls (x.2 + c), x.1))

theorem fieldsFrom_length (ls : List Bytes) (c : Nat) :
    (fieldsFrom ls c).length = ls.length - c := by
  simp [fieldsFrom]

theorem fieldsFrom_get (ls : List Bytes) (c i : Nat) (hi : i < (fieldsFrom ls c).length) :
    ∃ h : c + i < ls.length, (fieldsFrom ls c)[i] = (off ls (c + i), ls[c + i]) := by
  have hi' : c + i < ls.length := by rw [fieldsFrom_length] at hi; omega
  refine ⟨hi', ?_⟩
  simp only [fieldsFrom, List.getElem_map, List.getElem_zipIdx, List.getElem_drop]
  congr 2
  omega

/-- Where the lines a scan keeps are, for the lines `ls` the octets start with. -/
theorem placed_at (B : LB) (ls : List Bytes) (X : Bytes) :
    (∀ o l, (placed B ls).1 = some (o, l) →
      o + l.length ≤ (joinLines ls ++ X).length ∧ ((joinLines ls ++ X).drop o).take l.length = l) ∧
    (∀ o l, (o, l) ∈ (placed B ls).2 →
      o + l.length ≤ (joinLines ls ++ X).length ∧ ((joinLines ls ++ X).drop o).take l.length = l) ∧
    (∀ o l, (placed B ls).1 = some (o, l) → ∀ o' l', (o', l') ∈ (placed B ls).2 →
      o + l.length + 2 ≤ o') ∧
    (∀ o l o' l', (placed B ls).1 = some (o, l) → (placed B ls).2.head? = some (o', l') →
      o' = o + l.length + 2) ∧
    (∀ i a b, (placed B ls).2[i]? = some a → (placed B ls).2[i + 1]? = some b →
      a.1 + a.2.length + 2 = b.1) ∧
    (placed B ls).2.Pairwise (fun a b => a.1 + a.2.length + 2 ≤ b.1) := by
  have hfs : (placed B ls).2 = fieldsFrom ls (if B.startLine then skipped B ls + 1 else 0) := by
    dsimp only [placed, fieldsFrom]
    congr 1
    unfold fieldLines
    split <;> simp
  generalize hc : (if B.startLine then skipped B ls + 1 else 0) = c at hfs
  have hst : ∀ o l, (placed B ls).1 = some (o, l) →
      c = skipped B ls + 1 ∧ ∃ hs : skipped B ls < ls.length, o = off ls (skipped B ls) ∧
        l = ls[skipped B ls] := by
    intro o l h
    dsimp only [placed] at h
    split at h
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      have hs : skipped B ls < ls.length := by
        have := hb.2
        unfold started at this
        simp [hb.1] at this
        exact this
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨by rw [← hc, hb.1]; rfl, hs, h.1.symm, ?_⟩
      rw [← h.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
      rfl
    · cases h
  have hmem : ∀ o l, (o, l) ∈ fieldsFrom ls c →
      ∃ j, c ≤ j ∧ ∃ hj : j < ls.length, o = off ls j ∧ l = ls[j] := by
    intro o l h
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨hi', e'⟩ := fieldsFrom_get ls c i hi
    rw [e'] at e
    simp only [Prod.mk.injEq] at e
    exact ⟨c + i, by omega, hi', e.1.symm, e.2.symm⟩
  have hadj : ∀ i a b, (fieldsFrom ls c)[i]? = some a → (fieldsFrom ls c)[i + 1]? = some b →
      a.1 + a.2.length + 2 = b.1 := by
    intro i a b ha hb
    obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hi2, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨h1, e1⟩ := fieldsFrom_get ls c i hi1
    obtain ⟨h2, e2⟩ := fieldsFrom_get ls c (i + 1) hi2
    rw [e1, e2]
    simp only
    rw [← (line_at ls X (c + i) h1).2.2, Nat.add_assoc]
  rw [hfs]
  refine ⟨?_, ?_, ?_, ?_, hadj, ?_⟩
  · intro o l h
    obtain ⟨_, hs, rfl, rfl⟩ := hst o l h
    exact ⟨(line_at ls X _ hs).1, (line_at ls X _ hs).2.1⟩
  · intro o l h
    obtain ⟨j, _, hj, rfl, rfl⟩ := hmem o l h
    exact ⟨(line_at ls X _ hj).1, (line_at ls X _ hj).2.1⟩
  · intro o l h o' l' h'
    obtain ⟨hcs, hs, rfl, rfl⟩ := hst o l h
    obtain ⟨j, hj1, _, rfl, rfl⟩ := hmem o' l' h'
    have := off_mono ls _ _ (show skipped B ls + 1 ≤ j by omega)
    rw [(line_at ls X _ hs).2.2] at this
    exact this
  · intro o l o' l' h h'
    obtain ⟨hcs, hs, rfl, rfl⟩ := hst o l h
    have hne : 0 < (fieldsFrom ls c).length := by
      cases e : fieldsFrom ls c with
      | nil => rw [e] at h'; cases h'
      | cons _ _ => simp
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hne] at h'
    obtain ⟨_, e⟩ := fieldsFrom_get ls c 0 hne
    rw [e] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    rw [← h'.1, hcs, Nat.add_zero, (line_at ls X _ hs).2.2]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    obtain ⟨h1, e1⟩ := fieldsFrom_get ls c i hi
    obtain ⟨h2, e2⟩ := fieldsFrom_get ls c j hj
    rw [e1, e2]
    simp only
    rw [← (line_at ls X (c + i) h1).2.2]
    exact off_mono ls _ _ (by omega)

/-- What a scan keeps is the lines of some lines the octets read start with,
or nothing. -/
theorem linesAt_shape (B : LB) (s : Bytes) (v : Out) :
    linesAt B s v = (none, []) ∨ ∃ ls X, s = joinLines ls ++ X ∧ linesAt B s v = placed B ls := by
  have hdl : ∀ ls : List Bytes, ∃ Y, joinLines ls = joinLines ls.dropLast ++ Y := by
    intro ls
    refine ⟨joinLines ls.getLast?.toList, ?_⟩
    conv => lhs; rw [← dropLast_append_getLast' ls]
    rw [joinLines_append]
  unfold linesAt
  cases hs : split s with
  | none =>
    cases hd : split s.dropLast with
    | none => exact Or.inl rfl
    | some lt =>
      obtain ⟨ls, t⟩ := lt
      right
      refine ⟨ls, t ++ s.getLast?.toList, ?_, rfl⟩
      rw [← List.append_assoc, ← (split_shape _ ls t hd).1, dropLast_append_getLast']
  | some lt =>
    obtain ⟨ls, t⟩ := lt
    have e := (split_shape _ ls t hs).1
    obtain ⟨Y, hY⟩ := hdl ls
    have e' : s = joinLines ls.dropLast ++ (Y ++ t) := by rw [e, hY, List.append_assoc]
    simp only
    split
    · exact Or.inl rfl
    · split
      · split
        · exact Or.inr ⟨_, _, e', rfl⟩
        · exact Or.inr ⟨_, _, e', rfl⟩
        · split
          · exact Or.inr ⟨_, _, e', rfl⟩
          · exact Or.inr ⟨_, _, e, rfl⟩
      · exact Or.inr ⟨_, _, e, rfl⟩

/-- Where the lines the reference keeps are in `w`: the start-line and each
field line are the octets at their offsets, the start-line comes before the
field lines and the first field line starts two octets (its CRLF) after its
end, each field line starts two octets after the end of the one before it, and
every field line ends, with its CRLF, before any later one starts. -/
theorem srv_lines (B : LB) (w : Bytes) :
    (∀ o l, (ref B w).start = some (o, l) → o + l.length ≤ w.length ∧ (w.drop o).take l.length = l) ∧
    (∀ o l, (o, l) ∈ (ref B w).fields → o + l.length ≤ w.length ∧ (w.drop o).take l.length = l) ∧
    (∀ o l, (ref B w).start = some (o, l) → ∀ o' l', (o', l') ∈ (ref B w).fields →
      o + l.length + 2 ≤ o') ∧
    (∀ o l o' l', (ref B w).start = some (o, l) → (ref B w).fields.head? = some (o', l') →
      o' = o + l.length + 2) ∧
    (∀ i a b, (ref B w).fields[i]? = some a → (ref B w).fields[i + 1]? = some b →
      a.1 + a.2.length + 2 = b.1) ∧
    (ref B w).fields.Pairwise (fun a b => a.1 + a.2.length + 2 ≤ b.1) := by
  -- the reference keeps the lines of a prefix of `w`
  have key : ∃ s v, (∃ Y, w = s ++ Y) ∧ (ref B w).start = (linesAt B s v).1 ∧
      (ref B w).fields = (linesAt B s v).2 := by
    cases hf : first B w with
    | none =>
      rw [ref_none hf]
      exact ⟨w, _, ⟨[], by simp⟩, rfl, rfl⟩
    | some kv =>
      obtain ⟨k, v⟩ := kv
      rw [ref_some hf]
      exact ⟨w.take k, v, ⟨w.drop k, (List.take_append_drop k w).symm⟩, rfl, rfl⟩
  obtain ⟨s, v, ⟨Y, hY⟩, hs, hfs⟩ := key
  rw [hs, hfs]
  rcases linesAt_shape B s v with e | ⟨ls, X, hX, e⟩
  · rw [e]; simp
  · rw [e]
    have hw : w = joinLines ls ++ (X ++ Y) := by rw [hY, hX, List.append_assoc]
    rw [hw]
    exact placed_at B ls (X ++ Y)

end Http1Rfc.Lines

#print axioms Http1Rfc.Lines.srv_more_of
#print axioms Http1Rfc.Lines.srv_complete
#print axioms Http1Rfc.Lines.srv_lines
