import Http1BridgeUriStop3

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

theorem absoluteM_le (s : Bytes) (q : Nat × Bool × (Bool × Nat × Nat × Nat) × Nat)
    (h : absoluteM s = some q) : q.2.2.2 ≤ s.length := by
  unfold absoluteM at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hs
    have hc : s[schemeLen s]? = some bColon := not_not.mp (not_or.mp hs).2
    have hse := (List.getElem?_eq_some_iff.mp hc).choose
    split at h
    · rename_i hslashes
      have hsl := (List.getElem?_eq_some_iff.mp hslashes.2).choose
      cases ha : authorityM (s.drop (schemeLen s + 3)) with
      | none => simp [ha] at h
      | some a =>
        have hab := authorityM_le (s.drop (schemeLen s + 3)) a ha
        obtain ⟨u, hs, he, ae⟩ := a
        rw [ha] at h
        dsimp only at h hab
        have he0 : schemeLen s + 3 + ae ≤ s.length := by
          simp only [List.length_drop] at hab
          omega
        have hp := pctLen_le isPathChar (s.drop (schemeLen s + 3 + ae))
        simp only [List.length_drop] at hp
        split at h
        · have hq := queryPartLen_le
            (s.drop (schemeLen s + 3 + ae + pctLen isPathChar (s.drop (schemeLen s + 3 + ae))))
          simp only [List.length_drop] at hq
          cases h
          dsimp only
          omega
        · have hq := queryPartLen_le (s.drop (schemeLen s + 3 + ae))
          simp only [List.length_drop] at hq
          cases h
          dsimp only
          omega
    · have hp := pctLen_le isPathChar (s.drop (schemeLen s + 1))
      have hq := queryPartLen_le
        (s.drop (schemeLen s + 1 + pctLen isPathChar (s.drop (schemeLen s + 1))))
      simp only [List.length_drop] at hp hq
      cases h
      dsimp only
      omega

theorem absoluteM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    absoluteM (A ++ x :: V) = absoluteM A := by
  have hpath : ∀ w : Bytes,
      pctLen isPathChar (w ++ x :: V) = pctLen isPathChar w := by
    intro w
    exact pctLen_stop isPathChar (fun y hy => Or.inl (by
      change (isPathChar y || y == bQuestion) = true
      simp [hy])) w V hx
  have hse := schemeLen_le A
  have hc := getElem?_stop_eq A V hx (c := bColon) (by decide) (schemeLen A) hse
  unfold absoluteM
  rw [schemeLen_stop A V hx]
  dsimp only
  by_cases hcolon : A[schemeLen A]? = some bColon
  · have hcolon' := hc.mpr hcolon
    by_cases hz : schemeLen A = 0
    · simp [hz]
    · have hg : ¬(schemeLen A = 0 ∨ (A ++ x :: V)[schemeLen A]? ≠ some bColon) :=
        fun hh => hh.elim hz (fun hh => hh hcolon')
      have hgA : ¬(schemeLen A = 0 ∨ A[schemeLen A]? ≠ some bColon) :=
        fun hh => hh.elim hz (fun hh => hh hcolon)
      simp only [ite_eq_right hg, ite_eq_right hgA]
      have hsl := (List.getElem?_eq_some_iff.mp hcolon).choose
      have hs1 := getElem?_stop_eq A V hx (c := bSlash) (by decide)
        (schemeLen A + 1) (by omega)
      have hslashes :
          ((A ++ x :: V)[schemeLen A + 1]? = some bSlash ∧
              (A ++ x :: V)[schemeLen A + 2]? = some bSlash) ↔
            (A[schemeLen A + 1]? = some bSlash ∧ A[schemeLen A + 2]? = some bSlash) := by
        by_cases hs : A[schemeLen A + 1]? = some bSlash
        · have hl := (List.getElem?_eq_some_iff.mp hs).choose
          simp only [hs1, getElem?_stop_eq A V hx (c := bSlash) (by decide)
            (schemeLen A + 2) (by omega)]
        · constructor
          · intro hh
            exact False.elim (hs (hs1.mp hh.1))
          · intro hh
            exact False.elim (hs hh.1)
      by_cases hs : A[schemeLen A + 1]? = some bSlash ∧ A[schemeLen A + 2]? = some bSlash
      · simp only [ite_eq_left (hslashes.mpr hs), ite_eq_left hs]
        have hl := (List.getElem?_eq_some_iff.mp hs.2).choose
        rw [List.drop_append_of_le_length (by omega), authorityM_stop (A.drop (schemeLen A + 3)) V x hx]
        cases ha : authorityM (A.drop (schemeLen A + 3)) with
        | none => rfl
        | some a =>
          have hb := authorityM_le (A.drop (schemeLen A + 3)) a ha
          obtain ⟨u, hstart, hend, ae⟩ := a
          dsimp only
          simp only [List.length_drop] at hb
          have he0 : schemeLen A + 3 + ae ≤ A.length := by omega
          have hs0 := getElem?_stop_eq A V hx (c := bSlash) (by decide)
            (schemeLen A + 3 + ae) he0
          by_cases hs : A[schemeLen A + 3 + ae]? = some bSlash
          · simp only [ite_eq_left (hs0.mpr hs), ite_eq_left hs]
            rw [List.drop_append_of_le_length he0, hpath]
            have hp := pctLen_le isPathChar (A.drop (schemeLen A + 3 + ae))
            simp only [List.length_drop] at hp
            rw [List.drop_append_of_le_length (by omega), queryPartLen_stop _ V hx]
          · simp only [ite_eq_right (fun h => hs (hs0.mp h)), ite_eq_right hs]
            rw [List.drop_append_of_le_length he0, queryPartLen_stop _ V hx]
      · simp only [ite_eq_right (fun h => hs (hslashes.mp h)), ite_eq_right hs]
        rw [List.drop_append_of_le_length (by omega), hpath]
        have hp := pctLen_le isPathChar (A.drop (schemeLen A + 1))
        simp only [List.length_drop] at hp
        rw [List.drop_append_of_le_length (by omega), queryPartLen_stop _ V hx]
  · have hc' : (A ++ x :: V)[schemeLen A]? ≠ some bColon := fun h => hcolon (hc.mp h)
    simp [hcolon, hc']

#print axioms absoluteM_le
#print axioms absoluteM_stop

end Http1Bridge
