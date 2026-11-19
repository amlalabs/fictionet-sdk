import Http1BridgeUriStop4

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

private theorem uri_index_lt {s : Bytes} {i : Nat} {b : Http1Spec.Byte}
    (h : s[i]? = some b) : i < s.length := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  exact hi

private theorem piece_end_le (s : Bytes) (st : PSt) (h : st.pos ≤ s.length) :
    st.pos + ((s.drop st.pos).takeWhile isHexdig).length ≤ s.length := by
  have ht := (List.takeWhile_sublist (l := s.drop st.pos) isHexdig).length_le
  simp only [List.length_drop] at ht
  omega

theorem pieceM_pos_le (s : Bytes) (st : PSt) (h : st.pos ≤ s.length) :
    (pieceM s st).pos ≤ s.length := by
  have he := piece_end_le s st h
  unfold pieceM
  dsimp only
  split
  · exact h
  · split
    · split
      · exact h
      · rename_i n hn
        have hb := ipv4RunLen_le (s.drop st.pos) n hn
        simp only [List.length_drop] at hb
        dsimp only
        omega
    · split
      · exact h
      · split
        · exact he
        · rename_i hc
          have hcolon : s[st.pos + ((s.drop st.pos).takeWhile isHexdig).length]? =
              some bColon := by simpa using hc
          have hl := uri_index_lt hcolon
          split
          · rename_i hc2
            have hl2 := uri_index_lt hc2
            dsimp only
            omega
          · dsimp only
            omega

theorem pieceM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true)
    (st : PSt) (h : st.pos ≤ A.length) :
    pieceM (A ++ x :: V) st = pieceM A st := by
  have he := piece_end_le A st h
  have hr : (((A ++ x :: V).drop st.pos).takeWhile isHexdig).length =
      ((A.drop st.pos).takeWhile isHexdig).length := by
    rw [List.drop_append_of_le_length h, takeWhile_hexdig_stop _ _ hx]
  unfold pieceM
  dsimp only
  rw [hr]
  simp only [getElem?_stop_eq A V hx (c := bDot) (by decide) _ he]
  rw [List.drop_append_of_le_length h, ipv4RunLen_stop _ _ x hx]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [ne_eq, getElem?_stop_eq A V hx (c := bColon) (by decide) _ he]
        split
        · rfl
        · rename_i hc
          have hcolon : A[st.pos + ((A.drop st.pos).takeWhile isHexdig).length]? =
              some bColon := by simpa using hc
          have hl := uri_index_lt hcolon
          simp only [getElem?_stop_eq A V hx (c := bColon) (by decide)
            (st.pos + ((A.drop st.pos).takeWhile isHexdig).length + 1) (by omega)]

private theorem piecesM_pos_le (s : Bytes) (n : Nat) (st : PSt)
    (h : st.pos ≤ s.length) : (piecesM s n st).pos ≤ s.length := by
  induction n generalizing st with
  | zero => exact h
  | succ n ih =>
    simp only [piecesM]
    split
    · exact ih _ (pieceM_pos_le s st h)
    · exact h

theorem piecesM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true)
    (n : Nat) (st : PSt) (h : st.pos ≤ A.length) :
    piecesM (A ++ x :: V) n st = piecesM A n st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    simp only [piecesM]
    split
    · rw [pieceM_stop A V x hx st h]
      exact ih _ (pieceM_pos_le A st h)
    · rfl

private theorem ipv6Start_pos_le (s : Bytes) (st : PSt) (h : ipv6Start s = some st) :
    st.pos ≤ s.length := by
  unfold ipv6Start at h
  split at h
  · split at h
    · rename_i hc
      have hl := uri_index_lt hc
      cases h
      dsimp only
      omega
    · cases h
  · cases h
    exact Nat.zero_le _

private theorem ipv6Start_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    ipv6Start (A ++ x :: V) = ipv6Start A := by
  unfold ipv6Start
  simp only [getElem?_stop_eq A V hx (c := bColon) (by decide) 0 (Nat.zero_le _)]
  split
  · rename_i hc
    have hl := uri_index_lt hc
    simp only [getElem?_stop_eq A V hx (c := bColon) (by decide) 1 (by omega)]
  · rfl

theorem ipv6Len_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    ipv6Len (A ++ x :: V) = ipv6Len A := by
  unfold ipv6Len
  rw [ipv6Start_stop A V x hx]
  cases hs : ipv6Start A with
  | none => rfl
  | some st =>
    dsimp only
    rw [piecesM_stop A V x hx 10 st (ipv6Start_pos_le A st hs)]

theorem ipv6Len_le (s : Bytes) (n : Nat) (h : ipv6Len s = some n) : n ≤ s.length := by
  unfold ipv6Len at h
  cases hs : ipv6Start s with
  | none => simp [hs] at h
  | some st =>
    rw [hs] at h
    have hb := piecesM_pos_le s 10 st (ipv6Start_pos_le s st hs)
    dsimp only at h
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · cases h
          exact hb
      · split at h
        · cases h
        · cases h
          exact hb

theorem ipLiteralLen_le (s : Bytes) (n : Nat) (h : ipLiteralLen s = some n) :
    n ≤ s.length := by
  cases s with
  | nil => cases h
  | cons b r =>
    simp only [ipLiteralLen] at h
    split at h
    · split at h
      · rename_i e he
        split at h
        · rename_i hc
          have hl := uri_index_lt hc
          cases h
          simp only [List.length_cons]
          omega
        · cases h
      · cases h
    · cases h

private theorem startsV_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    startsV (A ++ x :: V) = startsV A := by
  cases A with
  | nil =>
    simp [startsV, stop_not_char hx (c := 0x76) (by decide),
      stop_not_char hx (c := 0x56) (by decide)]
  | cons b r => rfl

theorem ipLiteralLen_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    ipLiteralLen (A ++ x :: V) = ipLiteralLen A := by
  cases A with
  | nil => simp [ipLiteralLen, stop_ne_lBracket hx]
  | cons b r =>
    simp only [List.cons_append, ipLiteralLen]
    rw [startsV_stop r V x hx, scanIpvFuture_len_stop r V x hx, ipv6Len_stop r V x hx]
    split
    · cases hs : (if startsV r then (scanIpvFuture r).map (fun p => p.1.length)
        else ipv6Len r) with
      | none => rfl
      | some e =>
        have he : e ≤ r.length := by
          split at hs
          · exact scanIpvFuture_len_le r e hs
          · exact ipv6Len_le r e hs
        simp only [getElem?_stop_eq r V hx (c := bRBracket) (by decide) e he]
    · rfl

private theorem startsBracket_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    startsBracket (A ++ x :: V) = startsBracket A := by
  cases A with
  | nil => simp [startsBracket, stop_ne_lBracket hx]
  | cons b r => rfl

theorem hostLen_le (s : Bytes) (n : Nat) (h : hostLen s = some n) : n ≤ s.length := by
  unfold hostLen at h
  split at h
  · exact ipLiteralLen_le s n h
  · cases h
    exact pctLen_le _ _

theorem hostLen_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    hostLen (A ++ x :: V) = hostLen A := by
  unfold hostLen
  rw [startsBracket_stop A V x hx, ipLiteralLen_stop A V x hx]
  rw [pctLen_stop isRegChar (fun y hy => Or.inr (by simp [isUserChar, isRegChar] at *; simp_all))
    A V hx]

theorem hostPortM_le (s : Bytes) (q : Nat × Nat × Nat × Bool)
    (h : hostPortM s = some q) :
    q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ s.length := by
  unfold hostPortM at h
  cases hh : hostLen s with
  | none => simp [hh] at h
  | some he =>
    rw [hh] at h
    dsimp only at h
    have hb := hostLen_le s he hh
    split at h
    · rename_i hc
      have hl := uri_index_lt hc
      have ht := (List.takeWhile_sublist (l := s.drop (he + 1)) isDigit).length_le
      simp only [List.length_drop] at ht
      cases h
      dsimp only
      omega
    · cases h
      exact ⟨Nat.le_refl _, Nat.le_refl _, hb⟩

theorem hostPortM_stop (A V : Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    hostPortM (A ++ x :: V) = hostPortM A := by
  unfold hostPortM
  rw [hostLen_stop A V x hx]
  cases hh : hostLen A with
  | none => rfl
  | some he =>
    have hb := hostLen_le A he hh
    simp only [getElem?_stop_eq A V hx (c := bColon) (by decide) he hb]
    split
    · rename_i hc
      have hl := uri_index_lt hc
      rw [List.drop_append_of_le_length (by omega), takeWhile_digit_stop _ _ hx]
    · rfl

#print axioms uri_index_lt
#print axioms piece_end_le
#print axioms pieceM_pos_le
#print axioms pieceM_stop
#print axioms piecesM_pos_le
#print axioms piecesM_stop
#print axioms ipv6Start_pos_le
#print axioms ipv6Start_stop
#print axioms ipv6Len_stop
#print axioms ipv6Len_le
#print axioms ipLiteralLen_le
#print axioms startsV_stop
#print axioms ipLiteralLen_stop
#print axioms startsBracket_stop
#print axioms hostLen_le
#print axioms hostLen_stop
#print axioms hostPortM_le
#print axioms hostPortM_stop

end Http1Bridge
