import Http1BridgeUriStop5

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

theorem authorityFormM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    authorityFormM (A ++ x :: V) = authorityFormM A := by
  unfold authorityFormM
  rw [hostPortM_stop A V x hx]
  cases hh : hostPortM A with
  | none => rfl
  | some hp =>
    have hb := hostPortM_le A hp hh
    obtain ⟨he, p, e, b⟩ := hp
    cases b with
    | false => rfl
    | true =>
      dsimp only
      rw [List.drop_append_of_le_length (by dsimp only at hb; omega),
        List.take_append_of_le_length (by simp only [List.length_drop]; dsimp only at hb; omega)]

theorem requestTargetM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true)
    (connect options : Bool) :
    requestTargetM (A ++ x :: V) connect options = requestTargetM A connect options := by
  unfold requestTargetM
  cases connect with
  | true => exact authorityFormM_stop A V x hx
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases A with
    | nil =>
      simp [stop_ne_slash hx, stop_ne_star hx, stop_alpha hx, absoluteM, schemeLen]
    | cons y r =>
      simp only [List.cons_append]
      by_cases hs : y = bSlash
      · simp only [hs, beq_self_eq_true, ite_true]
        rw [show originLen (bSlash :: (r ++ x :: V)) = originLen (bSlash :: r) from
          originLen_stop (bSlash :: r) V hx]
      · simp only [beq_iff_eq, hs, ite_false]
        by_cases ht : y = bStar
        · simp only [ht, ite_true]
        · simp only [ht, ite_false]
          rw [show absoluteM (y :: (r ++ x :: V)) = absoluteM (y :: r) from
            absoluteM_stop (y :: r) V x hx]
          cases ha : absoluteM (y :: r) with
          | none => rfl
          | some a =>
            have hse := schemeLen_le (y :: r)
            have hfirst : a.1 = schemeLen (y :: r) := by
              unfold absoluteM at ha
              dsimp only at ha
              split at ha
              · cases ha
              · split at ha
                · split at ha
                  · cases ha
                  · cases ha
                    rfl
                · cases ha
                  rfl
            have hb : a.1 ≤ (y :: r).length := by rw [hfirst]; exact hse
            have ht := List.take_append_of_le_length (l₂ := x :: V) hb
            simp only [List.cons_append] at ht
            simp only [Option.map_some]
            rw [ht]

theorem requestTargetM_le (s : Bytes) (connect options : Bool) (m : TgtM)
    (h : requestTargetM s connect options = some m) : m.stop ≤ s.length := by
  unfold requestTargetM at h
  cases connect with
  | true =>
    unfold authorityFormM at h
    cases hh : hostPortM s with
    | none => simp [hh] at h
    | some hp =>
      have hb := hostPortM_le s hp hh
      obtain ⟨he, p, e, b⟩ := hp
      cases b <;> simp only [hh] at h
      · cases h
      · cases h
        exact hb.2.2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases s with
    | nil => cases h
    | cons y r =>
      dsimp only at h
      split at h
      · cases ho : originLen (y :: r) with
        | none => simp [ho] at h
        | some n =>
          simp only [ho, Option.map_some, Option.some.injEq] at h
          cases h
          exact originLen_le (y :: r) n ho
      · split at h
        · split at h
          · cases h
            simp [plainM]
          · cases h
        · cases ha : absoluteM (y :: r) with
          | none => simp [ha] at h
          | some a =>
            simp only [ha, Option.map_some, Option.some.injEq] at h
            cases h
            exact absoluteM_le (y :: r) a ha

#print axioms authorityFormM_stop
#print axioms requestTargetM_stop
#print axioms requestTargetM_le

end Http1Bridge
