import Http1BridgeUriStop2

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

theorem leadGo_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true)
    (pos colon : Nat) (seen digits : Bool) :
    leadGo (A ++ x :: V) pos colon seen digits = leadGo A pos colon seen digits := by
  induction A using length_ind generalizing pos colon seen digits with
  | h A ih =>
    cases A with
    | nil =>
      have hp : pctAt (x :: V) = false := by simpa [pctAt] using pctAt_stop [] V hx
      simp [leadGo, stop_ne_colon hx, stop_reg hx, hp]
    | cons y r =>
      rw [List.cons_append]
      conv_lhs => rw [leadGo]
      conv_rhs => rw [leadGo]
      by_cases hc : y = bColon
      · simp only [hc, beq_self_eq_true, ite_true]
        exact ih r (by simp) _ _ _ _
      · simp only [beq_iff_eq, hc, ite_false]
        by_cases hr : isRegChar y = true
        · simp only [hr, ite_true]
          exact ih r (by simp) _ _ _ _
        · simp only [hr, Bool.false_eq_true, ite_false]
          have hpct := pctAt_stop (y :: r) V hx
          simp only [List.cons_append] at hpct
          rw [hpct]
          by_cases hp : pctAt (y :: r) = true
          · simp only [hp, ite_true]
            have hl := pctAt_length hp
            rw [List.drop_append_of_le_length (by simp only [List.length_cons] at hl; omega)]
            exact ih (r.drop 2) (by simp) _ _ _ _
          · simp only [hp, Bool.false_eq_true, ite_false]

theorem leadM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    leadM (A ++ x :: V) = leadM A := by
  unfold leadM
  rw [leadGo_stop A V x hx]

theorem leadGo_le (s : Bytes) (pos colon : Nat) (seen digits : Bool)
    (hc : colon ≤ pos) :
    (leadGo s pos colon seen digits).1 ≤ pos + s.length ∧
      (leadGo s pos colon seen digits).2.1 ≤ (leadGo s pos colon seen digits).1 := by
  induction s using length_ind generalizing pos colon seen digits with
  | h s ih =>
    cases s with
    | nil => simpa [leadGo] using hc
    | cons y r =>
      rw [leadGo]
      split
      · rename_i hy
        have h := ih r (by simp) (pos + 1) (if seen then colon else pos) true
          (if seen then false else digits) (by split <;> omega)
        simp only [List.length_cons] at h ⊢
        omega
      · split
        · have h := ih r (by simp) (pos + 1) colon seen
            (digits && (!seen || isDigit y)) (by omega)
          simp only [List.length_cons] at h ⊢
          omega
        · split
          · rename_i hp
            have hl := pctAt_length hp
            have h := ih (r.drop 2) (by simp) (pos + 3) colon seen
              (digits && !seen) (by omega)
            simp only [List.length_cons, List.length_drop] at hl h ⊢
            omega
          · exact ⟨by simp, hc⟩

theorem leadM_le (s : Bytes) :
    (leadM s).1 ≤ s.length ∧ (leadM s).2.1 ≤ (leadM s).1 := by
  have h := leadGo_le s 0 0 false true (by omega)
  unfold leadM
  generalize hs : leadGo s 0 0 false true = result at h ⊢
  obtain ⟨e, c, seen, d⟩ := result
  simp only [Nat.zero_add] at h
  cases seen with
  | false => simpa using h.1
  | true => simpa using h

theorem authorityM_le (s : Bytes) (q : Bool × Nat × Nat × Nat)
    (h : authorityM s = some q) :
    q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ s.length := by
  unfold authorityM at h
  split at h
  · cases hh : hostPortM s with
    | none => simp [hh] at h
    | some hp =>
      have hb := hostPortM_le s hp hh
      simp only [hh, Option.map_some, Option.some.injEq] at h
      subst q
      dsimp only at hb ⊢
      omega
  · have hb := leadM_le s
    generalize hl : leadM s = result at h hb
    obtain ⟨e, c, d⟩ := result
    dsimp only at h hb
    split at h
    · rename_i hat
      have he := (List.getElem?_eq_some_iff.mp hat).choose
      cases hh : hostPortM (s.drop (e + 1)) with
      | none => simp [hh] at h
      | some hp =>
        have hh' := hostPortM_le (s.drop (e + 1)) hp hh
        simp only [hh, Option.map_some, Option.some.injEq] at h
        subst q
        simp only [List.length_drop] at hh'
        dsimp only at hb hh' ⊢
        omega
    · split at h
      · cases h
        dsimp only at hb ⊢
        omega
      · cases h

theorem authorityM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    authorityM (A ++ x :: V) = authorityM A := by
  have hbr : startsBracket (A ++ x :: V) = startsBracket A := by
    cases A <;> simp [startsBracket, stop_ne_lBracket hx]
  unfold authorityM
  rw [hbr, leadM_stop A V x hx]
  split
  · rw [hostPortM_stop A V x hx]
  · have hb := leadM_le A
    generalize hl : leadM A = result at hb ⊢
    obtain ⟨e, c, d⟩ := result
    dsimp only at hb ⊢
    have hat := getElem?_stop_eq A V hx (c := bAt) (by decide) e hb.1
    by_cases he : A[e]? = some bAt
    · rw [ite_eq_left (hat.mpr he), ite_eq_left he]
      have hl := (List.getElem?_eq_some_iff.mp he).choose
      rw [List.drop_append_of_le_length (by omega), hostPortM_stop (A.drop (e + 1)) V x hx]
    · rw [ite_eq_right (fun h => he (hat.mp h)), ite_eq_right he]

#print axioms leadGo_stop
#print axioms leadM_stop
#print axioms leadGo_le
#print axioms leadM_le
#print axioms authorityM_le
#print axioms authorityM_stop

end Http1Bridge
