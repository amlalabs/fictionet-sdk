import Http1Reference.KnownFields

/-! # A Content-Length list, line by line

Facts about the recipient's list parser with the digit scanner
(`recipientListGo scanDecElem`, RFC 9110 5.6.1, 8.6) that `content_length`'s
proof needs: how many steps of fuel it takes, and that a list split at a
comma, where the part before it does not end in whitespace, reads as the two
parts one after the other. `field::content_length` reads the lines of a
combined value one at a time, with the comma between two lines implied, and
this is what puts the lines back together. Reads no translation. -/

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc.Cl

/-- The list parser with as much fuel as it can use. -/
def G (s : Bytes) : Option (List Nat) := recipientListGo scanDecElem (s.length + 1) s

/-- From a place where an element may start, whitespace first: after a comma,
or at the start of a value that holds no whitespace there. -/
def O (s : Bytes) : Option (List Nat) := G (s.dropWhile isWsp)

/-- From the end of an element. -/
def A (s : Bytes) : Option (List Nat) := recipientTail scanDecElem (s.length + 1) [] s

/-- A value with no whitespace at its end. -/
def NoEndWs (s : Bytes) : Prop := ∀ y, s.getLast? = some y → isWsp y = false

/-! ## Lists -/

theorem dw_len (p : Byte → Bool) (s : Bytes) : (s.dropWhile p).length ≤ s.length :=
  (List.dropWhile_suffix p).length_le

theorem dw_nil (p : Byte → Bool) : ∀ s : Bytes, s.dropWhile p = [] → ∀ y ∈ s, p y = true
  | [], _, y, hy => by cases hy
  | x :: r, h, y, hy => by
    by_cases hx : p x = true
    · rw [List.dropWhile_cons_of_pos hx] at h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact dw_nil p r h y hy
    · rw [List.dropWhile_cons_of_neg hx] at h
      cases h

theorem dw_cons (p : Byte → Bool) : ∀ (s : Bytes) (x : Byte) (r : Bytes),
    s.dropWhile p = x :: r → p x = false ∧ r.length < s.length
  | [], _, _, h => by cases h
  | y :: t, x, r, h => by
    by_cases hy : p y = true
    · rw [List.dropWhile_cons_of_pos hy] at h
      have := dw_cons p t x r h
      simp only [List.length_cons]
      exact ⟨this.1, by omega⟩
    · rw [List.dropWhile_cons_of_neg hy] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_cons]
      exact ⟨by simpa using hy, by omega⟩

theorem map_id_eq (o : Option (List Nat)) : o.map id = o := by cases o <;> rfl

/-! ## Fuel -/

theorem go_fuel (f1 f2 : Nat) (s : Bytes) (h1 : s.length < f1) (h2 : s.length < f2) :
    recipientListGo scanDecElem f1 s = recipientListGo scanDecElem f2 s := by
  cases h : recipientListGo scanDecElem f1 s with
  | none =>
    cases h' : recipientListGo scanDecElem f2 s with
    | none => rfl
    | some as =>
      have := (recipientListGo_iff Fields.scanDecElem_ok f2 s h2 as).mp h'
      rw [(recipientListGo_iff Fields.scanDecElem_ok f1 s h1 as).mpr this] at h
      cases h
  | some as =>
    exact ((recipientListGo_iff Fields.scanDecElem_ok f2 s h2 as).mpr
      ((recipientListGo_iff Fields.scanDecElem_ok f1 s h1 as).mp h)).symm

/-- After an element, with any fuel that reaches past what follows it. -/
theorem tail_eq (f : Nat) (e : List Nat) (s : Bytes) (h : s.length ≤ f) :
    recipientTail scanDecElem f e s = match s.dropWhile isWsp with
      | [] => if s.isEmpty then some e else none
      | y :: r => if y == bComma then (O r).map (e ++ ·) else none := by
  unfold recipientTail
  cases hd : s.dropWhile isWsp with
  | nil => rfl
  | cons y r =>
    have hl := (dw_cons isWsp s y r hd).2
    have hl2 := dw_len isWsp r
    simp only
    split
    · unfold O G
      rw [go_fuel f ((r.dropWhile isWsp).length + 1) _ (by omega) (by omega)]
    · rfl

theorem tail_cons (f : Nat) (a : Nat) (s : Bytes) :
    recipientTail scanDecElem f [a] s = (recipientTail scanDecElem f [] s).map (a :: ·) := by
  unfold recipientTail
  cases s.dropWhile isWsp with
  | nil => cases s.isEmpty <;> rfl
  | cons y r =>
    simp only
    split
    · rw [Option.map_map]
      rfl
    · rfl

/-! ## The steps -/

theorem G_nil : G [] = some [] := rfl

theorem comma_not_ws : isWsp bComma = false := by decide

theorem A_shape (s : Bytes) : A s = match s.dropWhile isWsp with
    | [] => if s.isEmpty then some [] else none
    | y :: r => if y == bComma then O r else none := by
  unfold A
  rw [tail_eq _ _ _ (by omega)]
  cases s.dropWhile isWsp with
  | nil => rfl
  | cons y r =>
    simp only
    split
    · rw [List.nil_append_fun, map_id_eq]
    · rfl

theorem G_comma (r : Bytes) : G (bComma :: r) = O r := by
  unfold G
  rw [List.length_cons, recipientListGo_empty _ _ _ _ (by simp [comma_not_ws]),
    tail_eq _ _ _ (by simp), List.dropWhile_cons_of_neg (by simp [comma_not_ws])]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [List.nil_append_fun, map_id_eq]

theorem A_comma (r : Bytes) : A (bComma :: r) = O r := by
  rw [A_shape, List.dropWhile_cons_of_neg (by simp [comma_not_ws])]
  simp

theorem A_nil : A [] = some [] := rfl

theorem G_elem (x : Byte) (r : Bytes) (hc : x ≠ bComma) (hw : isWsp x = false) :
    G (x :: r) = match scanDecElem (x :: r) with
      | none => none
      | some (a, rest) => (A rest).map (a :: ·) := by
  unfold G A
  rw [List.length_cons, recipientListGo_elem _ _ _ _ (by simp [hc, hw])]
  cases hs : scanDecElem (x :: r) with
  | none => rfl
  | some p =>
    obtain ⟨a, rest⟩ := p
    obtain ⟨raw, he, -, hne⟩ := Fields.scanDecElem_ok.sound _ a rest hs
    have hl : rest.length ≤ r.length + 1 := by
      have := congrArg List.length he
      simp only [List.length_cons, List.length_append] at this
      cases raw with
      | nil => exact absurd rfl hne
      | cons _ _ => simp only [List.length_cons] at this; omega
    simp only
    rw [tail_cons, tail_eq _ _ _ (by omega), tail_eq _ _ _ (by omega)]

/-! ## Whitespace and digits -/

theorem dropWhile_append_of_not_all (s R : Bytes) (h : ∃ y ∈ s, isWsp y = false) :
    (s ++ R).dropWhile isWsp = s.dropWhile isWsp ++ R := by
  induction s with
  | nil => obtain ⟨y, hy, -⟩ := h; cases hy
  | cons x r ih =>
    by_cases hx : isWsp x = true
    · rw [List.cons_append, List.dropWhile_cons_of_pos hx, List.dropWhile_cons_of_pos hx]
      obtain ⟨y, hy, hyw⟩ := h
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hx] at hyw; cases hyw
      · exact ih ⟨y, hy, hyw⟩
    · rw [List.cons_append, List.dropWhile_cons_of_neg hx, List.dropWhile_cons_of_neg hx]
      rfl

theorem noEnd_not_all (s : Bytes) (hs : s ≠ []) (h : NoEndWs s) : ∃ y ∈ s, isWsp y = false := by
  cases hl : s.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hs
  | some y => exact ⟨y, List.mem_of_getLast? hl, h y hl⟩

theorem noEnd_suffix {s t : Bytes} (hst : t <:+ s) (h : NoEndWs s) : NoEndWs t := by
  intro y hy
  obtain ⟨p, hp⟩ := hst
  apply h y
  rw [← hp, List.getLast?_append, hy]
  rfl

theorem noEnd_tail (x : Byte) (r : Bytes) (h : NoEndWs (x :: r)) : NoEndWs r :=
  noEnd_suffix (List.suffix_cons x r) h

theorem digits_append (t R : Bytes) :
    (t ++ bComma :: R).takeWhile isDigit = t.takeWhile isDigit ∧
      (t ++ bComma :: R).dropWhile isDigit = t.dropWhile isDigit ++ bComma :: R := by
  have hc : isDigit bComma = false := by decide
  induction t with
  | nil => simp [hc]
  | cons x r ih =>
    by_cases hx : isDigit x = true
    · simp [hx, ih.1, ih.2]
    · simp [hx]

theorem scan_append (t R : Bytes) (n : Nat) (rest : Bytes) (h : scanDecElem t = some (n, rest)) :
    scanDecElem (t ++ bComma :: R) = some (n, rest ++ bComma :: R) := by
  rw [Fields.scanDecElem_eq] at h ⊢
  obtain ⟨h1, h2⟩ := digits_append t R
  by_cases he : (t.takeWhile isDigit).isEmpty = true
  · rw [ite_eq_left he] at h; cases h
  · rw [ite_eq_right he] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h1, ite_eq_right he, h2]

theorem scan_append_none (t R : Bytes) (h : scanDecElem t = none) :
    scanDecElem (t ++ bComma :: R) = none := by
  rw [Fields.scanDecElem_eq] at h ⊢
  obtain ⟨h1, -⟩ := digits_append t R
  rw [h1]
  by_cases he : (t.takeWhile isDigit).isEmpty = true
  · rw [ite_eq_left he]
  · rw [ite_eq_right he] at h; cases h

theorem bind_map_cons (o : Option (List Nat)) (a : Nat) (P : Option (List Nat)) :
    (o.bind (fun b => P.map (b ++ ·))).map (a :: ·) =
      (o.map (a :: ·)).bind (fun c => P.map (c ++ ·)) := by
  cases o with
  | none => rfl
  | some b =>
    cases P with
    | none => rfl
    | some p => rfl

theorem bind_nil (P : Option (List Nat)) : (some []).bind (fun a => P.map (a ++ ·)) = P := by
  cases P <;> rfl

/-! ## Split at a comma -/

/-- A list split at a comma, where the part before it does not end in
whitespace, reads as the two parts one after the other: from an element
place (`O`) and from the end of an element (`A`). -/
theorem split (n : Nat) : ∀ s R : Bytes, s.length ≤ n → NoEndWs s →
    O (s ++ bComma :: R) = (O s).bind (fun a => (O R).map (a ++ ·)) ∧
    A (s ++ bComma :: R) = (A s).bind (fun a => (O R).map (a ++ ·)) := by
  induction n with
  | zero =>
    intro s R hs _
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    refine ⟨?_, ?_⟩
    · unfold O
      rw [List.nil_append, List.dropWhile_cons_of_neg (by simp [comma_not_ws]), G_comma]
      show O R = (G []).bind _
      rw [G_nil, bind_nil]
      rfl
    · rw [List.nil_append, A_comma, A_nil, bind_nil]
  | succ n ih =>
    intro s R hs hn
    by_cases hs0 : s = []
    · subst hs0
      exact ih [] R (by simp) (by intro y hy; cases hy)
    have hnot := noEnd_not_all s hs0 hn
    have hdrop := dropWhile_append_of_not_all s (bComma :: R) hnot
    cases ht : s.dropWhile isWsp with
    | nil =>
      exfalso
      obtain ⟨y, hy, hyw⟩ := hnot
      have := dw_nil isWsp s ht y hy
      rw [hyw] at this
      cases this
    | cons x r =>
      obtain ⟨hxw, hrs⟩ := dw_cons isWsp s x r ht
      have hnt : NoEndWs (x :: r) := ht ▸ noEnd_suffix (List.dropWhile_suffix isWsp) hn
      have hr : r.length ≤ n := by omega
      rw [ht] at hdrop
      refine ⟨?_, ?_⟩
      · unfold O
        rw [hdrop, ht, List.cons_append]
        by_cases hxc : x = bComma
        · subst hxc
          rw [G_comma, G_comma]
          exact (ih r R hr (noEnd_tail _ _ hnt)).1
        · rw [G_elem x _ hxc hxw, G_elem x r hxc hxw]
          cases hsc : scanDecElem (x :: r) with
          | none =>
            rw [← List.cons_append, scan_append_none _ _ hsc]
            rfl
          | some p =>
            obtain ⟨a, rest⟩ := p
            rw [← List.cons_append, scan_append _ _ _ _ hsc]
            simp only
            obtain ⟨raw, he, -, hne⟩ := Fields.scanDecElem_ok.sound _ a rest hsc
            have hrl : rest.length ≤ n := by
              have := congrArg List.length he
              simp only [List.length_cons, List.length_append] at this
              cases raw with
              | nil => exact absurd rfl hne
              | cons _ _ => simp only [List.length_cons] at this; omega
            have hrest : NoEndWs rest := noEnd_suffix ⟨raw, he.symm⟩ hnt
            rw [(ih rest R hrl hrest).2, bind_map_cons]
            rfl
      · rw [A_shape, A_shape (s := s), hdrop, ht]
        simp only [List.cons_append]
        by_cases hxc : x = bComma
        · subst hxc
          simp only [beq_self_eq_true, ↓reduceIte]
          exact (ih r R hr (noEnd_tail _ _ hnt)).1
        · have hb : (x == bComma) = false := by simpa using hxc
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          rfl

theorem G_ws (x : Byte) (r : Bytes) (hw : isWsp x = true) : G (x :: r) = A (x :: r) := by
  unfold G A
  rw [List.length_cons, recipientListGo_empty _ _ _ _ (by simp [hw]), tail_eq _ _ _ (by simp),
    tail_eq _ _ _ (by simp)]

/-- A list holds no more values than octets. -/
theorem len_le (n : Nat) : ∀ s : Bytes, s.length ≤ n →
    (∀ ns, G s = some ns → ns.length ≤ s.length) ∧ (∀ ns, A s = some ns → ns.length ≤ s.length) := by
  induction n with
  | zero =>
    intro s hs
    have : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    refine ⟨fun ns h => ?_, fun ns h => ?_⟩
    · rw [G_nil] at h; cases h; exact Nat.le_refl _
    · rw [A_nil] at h; cases h; exact Nat.le_refl _
  | succ n ih =>
    intro s hs
    have hA : ∀ ns, A s = some ns → ns.length ≤ s.length := by
      intro ns h
      rw [A_shape] at h
      cases hd : s.dropWhile isWsp with
      | nil =>
        rw [hd] at h
        simp only at h
        split at h
        · cases h; simp
        · cases h
      | cons y r =>
        rw [hd] at h
        simp only at h
        split at h
        · have hl := (dw_cons isWsp s y r hd).2
          have := (ih (r.dropWhile isWsp) (by have := dw_len isWsp r; omega)).1 ns h
          have := dw_len isWsp r
          omega
        · cases h
    refine ⟨fun ns h => ?_, hA⟩
    cases s with
    | nil => rw [G_nil] at h; cases h; simp
    | cons x r =>
      by_cases hxc : x = bComma
      · subst hxc
        rw [G_comma] at h
        have := (ih (r.dropWhile isWsp) (by have := dw_len isWsp r; simp at hs; omega)).1 ns h
        have := dw_len isWsp r
        simp
        omega
      · by_cases hxw : isWsp x = true
        · rw [G_ws x r hxw] at h
          exact hA ns h
        · rw [G_elem x r hxc (by simpa using hxw)] at h
          cases hsc : scanDecElem (x :: r) with
          | none => rw [hsc] at h; cases h
          | some p =>
            obtain ⟨a, rest⟩ := p
            rw [hsc] at h
            simp only at h
            obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨raw, he, -, hne⟩ := Fields.scanDecElem_ok.sound _ a rest hsc
            have hrl : rest.length < (x :: r).length := by
              have := congrArg List.length he
              cases raw with
              | nil => exact absurd rfl hne
              | cons _ _ => simp only [List.length_cons, List.length_append] at this ⊢; omega
            have := (ih rest (by simp only [List.length_cons] at hs hrl; omega)).2 ns' h'
            simp only [List.length_cons] at hrl ⊢
            omega

theorem O_len (s : Bytes) (ns : List Nat) (h : O s = some ns) : ns.length ≤ s.length := by
  have := (len_le _ (s.dropWhile isWsp) (Nat.le_refl _)).1 ns h
  have := dw_len isWsp s
  omega

end Http1Rfc.Cl
