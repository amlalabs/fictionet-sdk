import Http1Reference.SpEqFields
import Http1Reference.SpEqCoding
import Http1Reference.SpEqLength

/-!
# All decodings of a response head frame the body alike

A user agent replaces each obs-fold with one or more SP (RFC 9112 5.2), so the
field values of two decodings of one head differ only in the length of runs of
SP. This file states that relation (`SpEq`, `FoldAgree`) and derives from it
that `framingF` gives the same error, or the same kind up to the coding
parameters (`framingF_agree`), for `respFraming_agree` of `ClientOk.lean`.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-! ## Fields that agree -/

theorem valuesOf_agree {fs fs' : List Field} (h : FoldAgree fs fs') (n : Bytes) :
    Each2 SpEq (valuesOf fs n) (valuesOf fs' n) := by
  induction h with
  | nil => exact Each2.nil
  | @cons f g as bs hfg _ ih =>
    obtain ⟨hn, hv⟩ := hfg
    unfold valuesOf at ih ⊢
    by_cases hc : ciEq f.name n = true
    · simp only [List.filter_cons, hc, hn, ↓reduceIte, List.map_cons]
      exact Each2.cons hv ih
    · simp only [List.filter_cons, hc, hn]
      exact ih

theorem each2_length {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β}
    (h : Each2 r as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem countOf_agree {fs fs' : List Field} (h : FoldAgree fs fs') (n : Bytes) :
    countOf fs n = countOf fs' n :=
  each2_length (valuesOf_agree h n)

theorem foldl_comma_agree {vs vs' : List Bytes} (h : Each2 SpEq vs vs') :
    ∀ {v v' : Bytes}, SpEq v v' →
      SpEq (vs.foldl (fun acc w => acc ++ [bComma] ++ w) v)
        (vs'.foldl (fun acc w => acc ++ [bComma] ++ w) v') := by
  induction h with
  | nil => exact fun hv => hv
  | cons hw _ ih => exact fun hv => ih (spEq_comma hv hw)

/-- The combined values of a field are both absent, or agree. -/
theorem combinedValue_agree {fs fs' : List Field} (h : FoldAgree fs fs') (n : Bytes) :
    (combinedValue fs n = none ∧ combinedValue fs' n = none) ∨
      ∃ v v', combinedValue fs n = some v ∧ combinedValue fs' n = some v' ∧ SpEq v v' := by
  have hv := valuesOf_agree h n
  unfold combinedValue
  generalize valuesOf fs n = a at hv ⊢
  generalize valuesOf fs' n = b at hv ⊢
  cases hv with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hw hr => exact Or.inr ⟨_, _, rfl, rfl, foldl_comma_agree hr hw⟩

/-! ## The framing -/

/-- A body kind without its coding parameters. -/
def kindShape : BodyKind → BodyKind
  | .chunked _ => .chunked []
  | .untilClose _ => .untilClose []
  | k => k

/-- A framing result without the coding parameters. -/
def resShape : Except FramingError BodyKind → Except FramingError BodyKind
  | .ok k => .ok (kindShape k)
  | .error e => .error e

/-- RFC 9112 6.3 items 3 to 8 for a response: what the fields say. -/
def fieldsFraming (ch : Choices) (fs : List Field) : Except FramingError BodyKind :=
  match combinedValue fs (str "Transfer-Encoding") with
  | some tv =>
    if decide (countOf fs (str "Content-Length") > 0) && ch.bothClTe == .reject then
      .error .bothClTe
    else
      match parseTransferEncoding tv with
      | none =>
        if ch.invalidTeUntilClose then .ok .untilCloseOpaque
        else .error .invalidTransferEncoding
      | some tcs =>
        if chunkedFinal tcs then .ok (.chunked tcs.dropLast)
        else .ok (.untilClose tcs)
  | none =>
    match contentLengthF ch fs with
    | .invalid => .error .invalidContentLength
    | .rejected => .error .repeatedClRejected
    | .value n => .ok (.length n)
    | .absent => .ok (.untilClose [])

/-- A response's framing: decided by the method and the status (items 1 and 2),
or by the fields. -/
theorem framingF_response (ch : Choices) (method : Bytes) (code : Nat) :
    (∃ r, ∀ fs', framingF ch ⟨false, method, code, fs'⟩ = r) ∨
      ∀ fs', framingF ch ⟨false, method, code, fs'⟩ = fieldsFraming ch fs' := by
  by_cases h1 : (method == str "HEAD" || isInformational code || code == 204 || code == 304) = true
  · left
    refine ⟨if code == 101 then .ok .switched
      else if method == str "CONNECT" && isSuccessful code then .ok .tunnel
      else .ok .none, fun fs' => ?_⟩
    unfold framingF
    simp only [Bool.not_false, Bool.true_and, h1, ↓reduceIte]
  · by_cases h2 : (method == str "CONNECT" && isSuccessful code) = true
    · left
      refine ⟨.ok .tunnel, fun fs' => ?_⟩
      unfold framingF
      simp only [Bool.not_false, Bool.true_and, h1, h2, ↓reduceIte, Bool.false_eq_true]
    · right
      intro fs'
      unfold framingF fieldsFraming
      simp only [Bool.not_false, Bool.true_and, h1, h2, ↓reduceIte, Bool.false_eq_true]
      rfl

theorem fieldsFraming_shape (ch : Choices) {fs fs' : List Field} (ha : FoldAgree fs fs') :
    resShape (fieldsFraming ch fs) = resShape (fieldsFraming ch fs') := by
  unfold fieldsFraming
  rw [countOf_agree ha (str "Content-Length")]
  rcases combinedValue_agree ha (str "Transfer-Encoding") with ⟨e1, e2⟩ | ⟨tv, tv', e1, e2, hsp⟩
  · rw [e1, e2]
    simp only
    have hcl : contentLengthF ch fs = contentLengthF ch fs' := by
      unfold contentLengthF
      rcases combinedValue_agree ha (str "Content-Length") with ⟨c1, c2⟩ | ⟨v, v', c1, c2, hv⟩
      · rw [c1, c2]
      · rw [c1, c2]
        exact contentLengthOf_spEq ch hv
    rw [hcl]
  · rw [e1, e2]
    simp only
    by_cases hb : (decide (countOf fs' (str "Content-Length") > 0) && ch.bothClTe == .reject) = true
    · simp only [hb, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hnone, hsome⟩ := parseTransferEncoding_spEq hsp
      cases hp : parseTransferEncoding tv with
      | none =>
        rw [hnone.mp hp]
      | some tcs =>
        cases hp' : parseTransferEncoding tv' with
        | none => rw [hnone.mpr hp'] at hp; cases hp
        | some tcs' =>
          simp only
          rw [hsome tcs tcs' hp hp']
          by_cases hc : chunkedFinal tcs = true
          · simp only [hc, ↓reduceIte, resShape, kindShape]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, resShape, kindShape]

/-- What two kinds of the same shape share. -/
theorem kindShape_agree {k k' : BodyKind} (h : kindShape k = kindShape k') :
    headOnly k' = headOnly k ∧ toClose k' = toClose k ∧
      (∀ n, k = .length n ↔ k' = .length n) ∧
      ((∃ o, k = .chunked o) ↔ ∃ o, k' = .chunked o) ∧
      (k = .tunnel ↔ k' = .tunnel) ∧ (k = .switched ↔ k' = .switched) := by
  cases k <;> cases k' <;> simp [kindShape] at h <;> simp [headOnly, toClose, h]

/-- Fields that agree frame the body alike, up to the coding parameters. -/
theorem framingF_shape (ch : Choices) (method : Bytes) (code : Nat) {fs fs' : List Field}
    (ha : FoldAgree fs fs') :
    resShape (framingF ch ⟨false, method, code, fs⟩) =
      resShape (framingF ch ⟨false, method, code, fs'⟩) := by
  rcases framingF_response ch method code with ⟨r, hr⟩ | hr
  · rw [hr fs, hr fs']
  · rw [hr fs, hr fs']
    exact fieldsFraming_shape ch ha

/-- Fields that agree frame the body alike. -/
theorem framingF_agree (ch : Choices) (method : Bytes) (code : Nat) {fs fs' : List Field}
    (ha : FoldAgree fs fs') :
    (∀ e, framingF ch ⟨false, method, code, fs⟩ = .error e ↔
      framingF ch ⟨false, method, code, fs'⟩ = .error e) ∧
    (∀ k k', framingF ch ⟨false, method, code, fs⟩ = .ok k →
      framingF ch ⟨false, method, code, fs'⟩ = .ok k' →
      headOnly k' = headOnly k ∧ toClose k' = toClose k ∧
        (∀ n, k = .length n ↔ k' = .length n) ∧
        ((∃ o, k = .chunked o) ↔ ∃ o, k' = .chunked o) ∧
        (k = .tunnel ↔ k' = .tunnel) ∧ (k = .switched ↔ k' = .switched)) := by
  have hs := framingF_shape ch method code ha
  constructor
  · intro e
    cases h1 : framingF ch ⟨false, method, code, fs⟩ <;>
      cases h2 : framingF ch ⟨false, method, code, fs'⟩ <;>
      simp [h1, h2, resShape] at hs ⊢ <;> simp [hs]
  · intro k k' h1 h2
    rw [h1, h2] at hs
    simp only [resShape, Except.ok.injEq] at hs
    exact kindShape_agree hs

end ClientFacts

end Http1Spec.Ref
