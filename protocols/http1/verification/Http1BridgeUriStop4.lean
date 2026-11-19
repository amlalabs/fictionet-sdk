import Http1BridgeUriStop

open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem decOctetRunLen_le (s : Http1Spec.Bytes) (n : Nat) (h : decOctetRunLen s = some n) :
    n ≤ s.length := by
  obtain ⟨a, r, hs, _, hn, _⟩ := decOctetRunLen_split h
  rw [hs, hn]
  simp

theorem decOctetDotRunLen_le (s : Http1Spec.Bytes) (n : Nat) (h : decOctetDotRunLen s = some n) :
    n ≤ s.length := by
  obtain ⟨a, r, hs, _, hn, _⟩ := decOctetDotRunLen_split h
  rw [hs, hn]
  simp only [List.length_append, List.length_cons]
  omega

theorem ipv4RunLen_le (s : Http1Spec.Bytes) (n : Nat) (h : ipv4RunLen s = some n) :
    n ≤ s.length := by
  obtain ⟨a, r, hs, _, hn, _⟩ := ipv4RunLen_split h
  rw [hs, hn]
  simp

theorem decOctetRunLen_stop (A V : Http1Spec.Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    decOctetRunLen (A ++ x :: V) = decOctetRunLen A := by
  unfold decOctetRunLen
  rw [(span_append_stop A (stop_digit hx)).1]

theorem decOctetDotRunLen_stop (A V : Http1Spec.Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    decOctetDotRunLen (A ++ x :: V) = decOctetDotRunLen A := by
  unfold decOctetDotRunLen
  rw [(span_append_stop A (stop_digit hx)).1]
  have hle : (A.takeWhile isDigit).length ≤ A.length := (List.takeWhile_sublist (l := A) isDigit).length_le
  have hlookup := getElem?_stop_eq A V (c := bDot) hx (by decide) _ hle
  simp only [List.head?_drop]
  simp only [hlookup]

theorem ipv4RunLen_stop (A V : Http1Spec.Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    ipv4RunLen (A ++ x :: V) = ipv4RunLen A := by
  unfold ipv4RunLen
  simp only [Option.bind_eq_bind]
  rw [decOctetDotRunLen_stop A V x hx]
  cases ha : decOctetDotRunLen A with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    have hla := decOctetDotRunLen_le A a ha
    rw [List.drop_append_of_le_length hla, decOctetDotRunLen_stop (A.drop a) V x hx]
    cases hb : decOctetDotRunLen (A.drop a) with
    | none => rfl
    | some b =>
      simp only [Option.bind_some]
      have hlb := decOctetDotRunLen_le (A.drop a) b hb
      simp only [List.length_drop] at hlb
      have hab : a + b ≤ A.length := by omega
      rw [List.drop_append_of_le_length hab, decOctetDotRunLen_stop (A.drop (a + b)) V x hx]
      cases hc : decOctetDotRunLen (A.drop (a + b)) with
      | none => rfl
      | some c =>
        simp only [Option.bind_some]
        have hlc := decOctetDotRunLen_le (A.drop (a + b)) c hc
        simp only [List.length_drop] at hlc
        have habc : a + b + c ≤ A.length := by omega
        rw [List.drop_append_of_le_length habc, decOctetRunLen_stop (A.drop (a + b + c)) V x hx]

theorem scanIpvFuture_len_le (s : Http1Spec.Bytes) (n : Nat)
    (h : (scanIpvFuture s).map (fun p => p.1.length) = some n) : n ≤ s.length := by
  cases hs : scanIpvFuture s with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨a, r⟩ := p
    obtain ⟨he, _⟩ := scanIpvFuture_sound hs
    simp only [hs, Option.map_some, Option.some.injEq] at h
    rw [← h, he]
    simp

theorem scanIpvFuture_len_stop (A V : Http1Spec.Bytes) (x : Http1Spec.Byte) (hx : isStopByte x = true) :
    (scanIpvFuture (A ++ x :: V)).map (fun p => p.1.length) =
      (scanIpvFuture A).map (fun p => p.1.length) := by
  cases A with
  | nil =>
    have hv : (x == 0x76 || x == 0x56) = false := by
      have hs := stop_scheme hx
      by_cases h1 : x = 0x76
      · subst x; cases hs
      by_cases h2 : x = 0x56
      · subst x; cases hs
      simp [h1, h2]
    simp [scanIpvFuture, hv]
  | cons v r =>
    simp only [List.cons_append, scanIpvFuture]
    by_cases hv : (v == 0x76 || v == 0x56) = true
    · simp only [hv, ↓reduceIte]
      rw [(span_append_stop r (stop_hexdig hx)).1,
        (span_append_stop r (stop_hexdig hx)).2]
      cases hd : r.dropWhile isHexdig with
      | nil => simp [stop_ne_dot hx]
      | cons d r2 =>
        simp only [List.cons_append]
        rw [(span_append_stop r2 (stop_ipvFuture hx)).1]
        split <;> simp
    · simp [hv]

#print axioms decOctetRunLen_le
#print axioms decOctetDotRunLen_le
#print axioms ipv4RunLen_le
#print axioms decOctetRunLen_stop
#print axioms decOctetDotRunLen_stop
#print axioms ipv4RunLen_stop
#print axioms scanIpvFuture_len_le
#print axioms scanIpvFuture_len_stop

end Http1Bridge
