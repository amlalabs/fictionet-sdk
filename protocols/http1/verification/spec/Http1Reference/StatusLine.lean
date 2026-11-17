import Http1Reference.Version

/-!
# The status-line (RFC 9112 4)

status-line = HTTP-version SP status-code SP [ reason-phrase ], with
status-code = 3DIGIT and reason-phrase = 1*( HTAB / SP / VCHAR / obs-text ).
The parser reads the line strictly, in one pass; the theorems tie it to the
spec's `StatusLine.render` and, under strict start-line parsing, to
`RecvStatusLine`.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## status-code = 3DIGIT -/

/-- Three DIGITs are the status code they spell. -/
theorem code3_of_digits {a b c : Byte} (ha : isDigit a = true) (hb : isDigit b = true)
    (hc : isDigit c = true) :
    digitVal a * 100 + digitVal b * 10 + digitVal c < 1000 ∧
      code3 (digitVal a * 100 + digitVal b * 10 + digitVal c) = [a, b, c] := by
  obtain ⟨a1, a2⟩ := digit_dec ha
  obtain ⟨b1, b2⟩ := digit_dec hb
  obtain ⟨c1, c2⟩ := digit_dec hc
  refine ⟨by omega, ?_⟩
  unfold code3
  have e1 : (digitVal a * 100 + digitVal b * 10 + digitVal c) / 100 % 10 = digitVal a := by omega
  have e2 : (digitVal a * 100 + digitVal b * 10 + digitVal c) / 10 % 10 = digitVal b := by omega
  have e3 : (digitVal a * 100 + digitVal b * 10 + digitVal c) % 10 = digitVal c := by omega
  rw [e1, e2, e3, a2, b2, c2]

/-- A status code below 1000 is written as three DIGITs that spell it. -/
theorem code3_digits {n : Nat} (hn : n < 1000) :
    ∃ a b c, code3 n = [a, b, c] ∧ isDigit a = true ∧ isDigit b = true ∧ isDigit c = true ∧
      digitVal a * 100 + digitVal b * 10 + digitVal c = n := by
  obtain ⟨a1, a2⟩ := digit_enc (d := n / 100 % 10) (Nat.mod_lt _ (by decide))
  obtain ⟨b1, b2⟩ := digit_enc (d := n / 10 % 10) (Nat.mod_lt _ (by decide))
  obtain ⟨c1, c2⟩ := digit_enc (d := n % 10) (Nat.mod_lt _ (by decide))
  refine ⟨_, _, _, rfl, a1, b1, c1, ?_⟩
  rw [a2, b2, c2]
  omega

/-! ## reason-phrase -/

/-- An octet of a reason-phrase: HTAB / SP / VCHAR / obs-text (RFC 9112 4). -/
def isReasonOctet (x : Byte) : Bool := isWsp x || isVchar x || isObsText x

/-- `[ reason-phrase ]` is any run of reason-phrase octets, the empty one included. -/
theorem optReason_iff (r : Bytes) :
    (r = [] ∨ reasonPhrase r) ↔ r.all isReasonOctet = true := by
  unfold reasonPhrase
  rw [repMin_oneOf_iff]
  cases r with
  | nil => simp
  | cons x xs => simp [isReasonOctet]

/-! ## The status-line -/

/-- status-line = HTTP-version SP status-code SP [ reason-phrase ] (RFC 9112 4), read
strictly: eight octets of version, SP, three digits, SP, then the reason phrase. -/
def parseStatusLine : Bytes → Option StatusLine
  | v0 :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: sp1 :: c0 :: c1 :: c2 :: sp2 :: reason =>
    match parseVersion [v0, v1, v2, v3, v4, v5, v6, v7] with
    | some v =>
      if sp1 == bSP && isDigit c0 && isDigit c1 && isDigit c2 && sp2 == bSP &&
          reason.all isReasonOctet then
        some ⟨v, digitVal c0 * 100 + digitVal c1 * 10 + digitVal c2, reason⟩
      else none
    | none => none
  | _ => none

theorem parseStatusLine_iff (raw : Bytes) (sl : StatusLine) :
    parseStatusLine raw = some sl ↔ sl.Valid ∧ sl.render = raw := by
  constructor
  · intro h
    unfold parseStatusLine at h
    split at h
    · rename_i v0 v1 v2 v3 v4 v5 v6 v7 sp1 c0 c1 c2 sp2 reason
      split at h
      · rename_i v hv
        obtain ⟨hvv, hvr⟩ := (parseVersion_iff _ _).mp hv
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨⟨⟨rfl, h0⟩, h1⟩, h2⟩, rfl⟩, hr⟩ := hc
          obtain ⟨hlt, hcode⟩ := code3_of_digits h0 h1 h2
          cases h
          refine ⟨⟨hvv, hlt, (optReason_iff _).mpr hr⟩, ?_⟩
          simp only [StatusLine.render, hvr, hcode]
          rfl
        · cases h
      · cases h
    · cases h
  · rintro ⟨⟨hv, hc, hr⟩, rfl⟩
    obtain ⟨a, b, c, hcode, ha, hb, hc', hval⟩ := code3_digits hc
    have hpv := (parseVersion_iff _ _).mpr ⟨hv, version_render sl.version⟩
    have hr' := (optReason_iff _).mp hr
    obtain ⟨v, code, reason⟩ := sl
    simp only at hpv hr' hcode hval
    simp only [StatusLine.render, version_render, hcode, List.cons_append, List.nil_append,
      parseStatusLine, hpv, ha, hb, hc', hr', hval, beq_self_eq_true, Bool.and_self, ite_true]

/-! ## The recipient's relation under strict parsing -/

theorem isDigit_ne_cr {x : Byte} (h : isDigit x = true) : x ≠ bCR := by
  rintro rfl
  revert h
  decide

/-- A status-line a sender may write holds no CR. -/
theorem cr_not_mem_render (sl : StatusLine) (h : sl.Valid) : bCR ∉ sl.render := by
  obtain ⟨⟨hM, hm⟩, hc, hr⟩ := h
  obtain ⟨a, b, c, hcode, ha, hb, hc', -⟩ := code3_digits hc
  have hr' := (optReason_iff _).mp hr
  have hM' := isDigit_ne_cr (digit_enc (Nat.lt_succ_of_le hM)).1
  have hm' := isDigit_ne_cr (digit_enc (Nat.lt_succ_of_le hm)).1
  have ha' := isDigit_ne_cr ha
  have hb' := isDigit_ne_cr hb
  have hc'' := isDigit_ne_cr hc'
  intro hmem
  simp only [StatusLine.render, version_render, hcode, List.cons_append, List.nil_append,
    List.mem_cons] at hmem
  rcases hmem with e | e | e | e | e | e | e | e | e | e | e | e | e | e
  · revert e; decide
  · revert e; decide
  · revert e; decide
  · revert e; decide
  · revert e; decide
  · exact hM' e.symm
  · revert e; decide
  · exact hm' e.symm
  · revert e; decide
  · exact ha' e.symm
  · exact hb' e.symm
  · exact hc'' e.symm
  · revert e; decide
  · have := List.all_eq_true.mp hr' _ e
    revert this
    decide

/-- Under strict start-line parsing the spec's relation is this function. -/
theorem recvStatusLine_iff (ch : Choices) (hcr : ch.bareCR = .reject)
    (hl : ch.lenientStartLine = false) (raw : Bytes) (sl : StatusLine) :
    RecvStatusLine ch raw sl ↔ parseStatusLine raw = some sl := by
  rw [parseStatusLine_iff]
  unfold RecvStatusLine NormCR
  simp only [hcr, hl]
  constructor
  · rintro ⟨hv, h⟩
    rcases h with ⟨norm, ⟨-, rfl⟩, hn⟩ | ⟨hf, -⟩
    · exact ⟨hv, hn.symm⟩
    · cases hf
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, Or.inl ⟨_, ⟨cr_not_mem_render sl hv, rfl⟩, rfl⟩⟩

/-! ## Checks -/

example : parseStatusLine (str "HTTP/1.1 200 OK") = some ⟨http11, 200, str "OK"⟩ := by rfl
example : parseStatusLine (str "HTTP/1.1 200 ") = some ⟨http11, 200, []⟩ := by rfl
example : parseStatusLine (str "HTTP/1.1 200") = none := by rfl
example : parseStatusLine (str "HTTP/1.1 20 OK") = none := by rfl
example : parseStatusLine (str "HTTP/1.1  200 OK") = none := by rfl

end Http1Spec.Ref
