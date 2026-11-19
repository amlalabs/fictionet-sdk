import Http1BridgeUriMirror

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

/-- An octet no URI reader takes or compares against: not a query, userinfo,
scheme, hex, IPvFuture octet or DIGIT, and not "%", "[", "]" or "*". SP and CR
are such octets. -/
def isStopByte (x : Http1Spec.Byte) : Bool :=
  !(isQueryChar x || isUserChar x || isSchemeChar x || isHexdig x ||
    isIpvFutureChar x || isDigit x || x == bPercent || x == bLBracket ||
    x == bRBracket || x == bStar)

theorem stop_sp : isStopByte bSP = true := by decide

theorem stop_cr : isStopByte bCR = true := by decide

theorem target_of_not_stop (x : Http1Spec.Byte) (h : isStopByte x = false) :
    x ≠ bSP ∧ x ≠ bCR := by
  constructor <;> intro hx <;> subst x
  · rw [stop_sp] at h; cases h
  · rw [stop_cr] at h; cases h

theorem stop_query {z : Http1Spec.Byte} (hz : isStopByte z = true) : isQueryChar z = false := by
  simp only [isStopByte, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
  exact hz.1.1.1.1.1.1.1.1.1

theorem stop_user {z : Http1Spec.Byte} (hz : isStopByte z = true) : isUserChar z = false := by
  simp only [isStopByte, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
  exact hz.1.1.1.1.1.1.1.1.2

theorem stop_scheme {z : Http1Spec.Byte} (hz : isStopByte z = true) : isSchemeChar z = false := by
  simp only [isStopByte, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
  exact hz.1.1.1.1.1.1.1.2

theorem stop_hexdig {z : Http1Spec.Byte} (hz : isStopByte z = true) : isHexdig z = false := by
  simp only [isStopByte, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
  exact hz.1.1.1.1.1.1.2

theorem stop_ipvFuture {z : Http1Spec.Byte} (hz : isStopByte z = true) : isIpvFutureChar z = false := by
  simp only [isStopByte, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
  exact hz.1.1.1.1.1.2

theorem stop_digit {z : Http1Spec.Byte} (hz : isStopByte z = true) : isDigit z = false := by
  simp only [isStopByte, Bool.not_eq_true', Bool.or_eq_false_iff] at hz
  exact hz.1.1.1.1.2

theorem stop_not_char {z c : Http1Spec.Byte} (hz : isStopByte z = true)
    (hc : isStopByte c = false) : z ≠ c := by
  intro h
  subst c
  rw [hz] at hc
  cases hc

theorem stop_ne_percent {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bPercent :=
  stop_not_char hz (by decide)

theorem stop_ne_lBracket {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bLBracket :=
  stop_not_char hz (by decide)

theorem stop_ne_rBracket {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bRBracket :=
  stop_not_char hz (by decide)

theorem stop_ne_star {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bStar :=
  stop_not_char hz (by decide)

theorem stop_ne_colon {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bColon :=
  stop_not_char hz (by decide)

theorem stop_ne_slash {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bSlash :=
  stop_not_char hz (by decide)

theorem stop_ne_at {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bAt :=
  stop_not_char hz (by decide)

theorem stop_ne_question {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bQuestion :=
  stop_not_char hz (by decide)

theorem stop_ne_dot {z : Http1Spec.Byte} (hz : isStopByte z = true) : z ≠ bDot :=
  stop_not_char hz (by decide)

theorem stop_alpha {z : Http1Spec.Byte} (hz : isStopByte z = true) : isAlpha z = false := by
  have h := stop_scheme hz
  simp only [isSchemeChar, Bool.or_eq_false_iff] at h
  exact h.1.1

theorem stop_path {z : Http1Spec.Byte} (hz : isStopByte z = true) : isPathChar z = false := by
  have h := stop_query hz
  simp only [isQueryChar, Bool.or_eq_false_iff] at h
  simpa only [isPathChar, Bool.or_eq_false_iff] using h.1

theorem stop_reg {z : Http1Spec.Byte} (hz : isStopByte z = true) : isRegChar z = false := by
  have h := stop_user hz
  simp only [isUserChar, Bool.or_eq_false_iff] at h
  simpa only [isRegChar, Bool.or_eq_false_iff] using h.1

theorem getElem?_stop_eq (w r : Bytes) {z c : Http1Spec.Byte} (hz : isStopByte z = true)
    (hc : isStopByte c = false) (i : Nat) (hi : i ≤ w.length) :
    (w ++ z :: r)[i]? = some c ↔ w[i]? = some c := by
  by_cases hlt : i < w.length
  · rw [List.getElem?_append_left hlt]
  · have he : i = w.length := by omega
    subst i
    simp [stop_not_char hz hc]

theorem takeWhile_stop (p : Http1Spec.Byte → Bool) {z : Http1Spec.Byte} (hp : p z = false)
    (w r : Bytes) : (w ++ z :: r).takeWhile p = w.takeWhile p := by
  induction w with
  | nil => simp [hp]
  | cons x w ih => simp only [List.cons_append, List.takeWhile_cons]; rw [ih]

theorem takeWhile_hexdig_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    (w ++ z :: r).takeWhile isHexdig = w.takeWhile isHexdig :=
  takeWhile_stop isHexdig (stop_hexdig hz) w r

theorem takeWhile_digit_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    (w ++ z :: r).takeWhile isDigit = w.takeWhile isDigit :=
  takeWhile_stop isDigit (stop_digit hz) w r

theorem takeWhile_ipvFuture_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    (w ++ z :: r).takeWhile isIpvFutureChar = w.takeWhile isIpvFutureChar :=
  takeWhile_stop isIpvFutureChar (stop_ipvFuture hz) w r

theorem takeWhile_scheme_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    (w ++ z :: r).takeWhile isSchemeChar = w.takeWhile isSchemeChar :=
  takeWhile_stop isSchemeChar (stop_scheme hz) w r

theorem pctAt_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    pctAt (w ++ z :: r) = pctAt w := by
  cases w with
  | nil =>
    cases r with
    | nil => rfl
    | cons y r =>
      cases r with
      | nil => rfl
      | cons a r => simp [pctAt, stop_ne_percent hz]
  | cons x w =>
    cases w with
    | nil =>
      cases r with
      | nil => rfl
      | cons a r => simp [pctAt, stop_hexdig hz]
    | cons y w =>
      cases w with
      | nil => simp [pctAt, stop_hexdig hz]
      | cons a w => rfl

theorem pctLen_le (p : Http1Spec.Byte → Bool) (s : Bytes) : pctLen p s ≤ s.length := by
  induction s using pctLen.induct p with
  | case1 => simp [pctLen_nil]
  | case2 x r hx ih => rw [pctLen_cons, ite_eq_left hx]; simp only [List.length_cons]; omega
  | case3 x r hx ha ih =>
    rw [pctLen_cons, ite_eq_right hx, ite_eq_left ha]
    have hlen := pctAt_length ha
    simp only [List.length_drop, List.length_cons] at ih hlen ⊢
    omega
  | case4 x r hx ha => simp [pctLen_cons, hx, ha]

theorem pctLen_stop (p : Http1Spec.Byte → Bool)
    (hp : ∀ y, p y = true → isQueryChar y = true ∨ isUserChar y = true)
    (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    pctLen p (w ++ z :: r) = pctLen p w := by
  have hpz : p z = false := by
    cases h : p z with
    | false => rfl
    | true =>
      rcases hp z h with hq | hu
      · rw [stop_query hz] at hq; cases hq
      · rw [stop_user hz] at hu; cases hu
  induction w using pctLen.induct p with
  | case1 =>
    rw [List.nil_append, pctLen_cons, ite_eq_right (by simp [hpz])]
    have hpa : pctAt (z :: r) = false := by
      simpa [pctAt] using pctAt_stop [] r hz
    simp [hpa, pctLen_nil]
  | case2 x w hx ih => simp [pctLen_cons, hx, ih]
  | case3 x w hx ha ih =>
    have hlen := pctAt_length ha
    simp only [List.length_cons] at hlen
    have hpa := pctAt_stop (x :: w) r hz
    simp only [List.cons_append] at hpa
    rw [List.cons_append, pctLen_cons, pctLen_cons, ite_eq_right hx,
      ite_eq_right hx, hpa, ite_eq_left ha, ite_eq_left ha]
    rw [List.drop_append_of_le_length (by omega), ih]
  | case4 x w hx ha =>
    have hpa := pctAt_stop (x :: w) r hz
    simp only [List.cons_append] at hpa
    rw [List.cons_append, pctLen_cons, pctLen_cons, ite_eq_right hx,
      ite_eq_right hx, hpa, ite_eq_right ha, ite_eq_right ha]

theorem queryPartLen_le (s : Bytes) : queryPartLen s ≤ s.length := by
  cases s with
  | nil => simp [queryPartLen]
  | cons x s =>
    have h := pctLen_le isQueryChar s
    simp only [queryPartLen, List.length_cons]
    split <;> omega

theorem queryPartLen_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    queryPartLen (w ++ z :: r) = queryPartLen w := by
  cases w with
  | nil => simp [queryPartLen, stop_ne_question hz]
  | cons x w =>
    simp only [List.cons_append, queryPartLen]
    rw [pctLen_stop isQueryChar (fun _ h => Or.inl h) w r hz]

theorem originLen_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    originLen (w ++ z :: r) = originLen w := by
  have hp : ∀ y, isPathChar y = true → isQueryChar y = true ∨ isUserChar y = true := by
    intro y hy
    exact Or.inl (by simp only [isPathChar] at hy; simp [isQueryChar, hy])
  cases w with
  | nil => simp [originLen, stop_ne_slash hz]
  | cons x w =>
    have he := pctLen_stop isPathChar hp (x :: w) r hz
    have hl := pctLen_le isPathChar (x :: w)
    have hd := List.drop_append_of_le_length (l₂ := z :: r) hl
    simp only [List.cons_append] at he hd
    simp only [List.cons_append, originLen]
    rw [he, hd, queryPartLen_stop _ _ hz]

theorem schemeLen_stop (w r : Bytes) {z : Http1Spec.Byte} (hz : isStopByte z = true) :
    schemeLen (w ++ z :: r) = schemeLen w := by
  cases w with
  | nil => simp [schemeLen, stop_alpha hz]
  | cons x w => simp only [List.cons_append, schemeLen, takeWhile_scheme_stop w r hz]

theorem schemeLen_le (s : Bytes) : schemeLen s ≤ s.length := by
  cases s with
  | nil => simp [schemeLen]
  | cons x s =>
    have ht := (List.takeWhile_sublist (l := s) isSchemeChar).length_le
    simp only [schemeLen, List.length_cons]
    split <;> omega

theorem originLen_le (s : Bytes) (n : Nat) (hn : originLen s = some n) :
    n ≤ s.length := by
  cases s with
  | nil => simp [originLen] at hn
  | cons x s =>
    have hp := pctLen_le isPathChar (x :: s)
    have hq := queryPartLen_le ((x :: s).drop (pctLen isPathChar (x :: s)))
    simp only [originLen] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      simp only [List.length_drop] at hq
      omega
    · cases hn

#print axioms stop_sp
#print axioms stop_cr
#print axioms target_of_not_stop
#print axioms stop_query
#print axioms stop_user
#print axioms stop_scheme
#print axioms stop_hexdig
#print axioms stop_ipvFuture
#print axioms stop_digit
#print axioms stop_not_char
#print axioms stop_ne_percent
#print axioms stop_ne_lBracket
#print axioms stop_ne_rBracket
#print axioms stop_ne_star
#print axioms stop_ne_colon
#print axioms stop_ne_slash
#print axioms stop_ne_at
#print axioms stop_ne_question
#print axioms stop_ne_dot
#print axioms stop_alpha
#print axioms stop_path
#print axioms stop_reg
#print axioms getElem?_stop_eq
#print axioms takeWhile_stop
#print axioms takeWhile_hexdig_stop
#print axioms takeWhile_digit_stop
#print axioms takeWhile_ipvFuture_stop
#print axioms takeWhile_scheme_stop
#print axioms pctAt_stop
#print axioms pctLen_le
#print axioms pctLen_stop
#print axioms queryPartLen_le
#print axioms queryPartLen_stop
#print axioms originLen_stop
#print axioms schemeLen_stop
#print axioms schemeLen_le
#print axioms originLen_le

end Http1Bridge
