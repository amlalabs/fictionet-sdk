import Http1Reference.Coding
import Http1Reference.KnownFields
import Http1Reference.Target

import Http1Reference.Target.Theorems
/-!
# Message framing, Host and persistence as functions (RFC 9112 3.2, 6.3, 9.3)

The spec states the body length rules, the Host rules and persistence as
relations and propositions over the decoded fields. Each is a function of the
fields; this file computes it.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- Message body length, RFC 9112 6.3, in its order of precedence. -/
def framingF (ch : Choices) (c : FramingCtx) : Except FramingError BodyKind :=
  if !c.isRequest && (c.requestMethod == str "HEAD" || isInformational c.status ||
      c.status == 204 || c.status == 304) then
    -- item 1
    if c.status == 101 then .ok .switched
    else if c.requestMethod == str "CONNECT" && isSuccessful c.status then .ok .tunnel
    else .ok .none
  else if !c.isRequest && c.requestMethod == str "CONNECT" && isSuccessful c.status then
    -- item 2
    .ok .tunnel
  else
    match combinedValue c.fields (str "Transfer-Encoding") with
    | some tv =>
      -- item 3
      if decide (countOf c.fields (str "Content-Length") > 0) && ch.bothClTe == .reject then
        .error .bothClTe
      else
        match parseTransferEncoding tv with
        | none =>
          if !c.isRequest && ch.invalidTeUntilClose then .ok .untilCloseOpaque
          else .error .invalidTransferEncoding
        | some tcs =>
          -- item 4
          if chunkedFinal tcs then .ok (.chunked tcs.dropLast)
          else if c.isRequest then .error .teNotChunkedFinal
          else .ok (.untilClose tcs)
    | none =>
      match contentLengthF ch c.fields with
      | .invalid => .error .invalidContentLength        -- item 5
      | .rejected => .error .repeatedClRejected
      | .value n => .ok (.length n)                     -- item 6
      | .absent => if c.isRequest then .ok .none        -- item 7
                   else .ok (.untilClose [])            -- item 8

/-- A choice between two equations for `r` is one equation with the choice on
the right. -/
theorem ite_prop_eq {α : Type} (c : Prop) [Decidable c] (r a b : α) :
    (if c then r = a else r = b) ↔ r = if c then a else b := by
  by_cases h : c <;> simp [h]

theorem framingF_iff (ch : Choices) (c : FramingCtx) (r : Except FramingError BodyKind) :
    Framing ch c r ↔ r = framingF ch c := by
  obtain ⟨isReq, m, st, fs⟩ := c
  unfold Framing framingF
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq, or_assoc, and_assoc]
  by_cases h1 : isReq = false ∧
      (m = str "HEAD" ∨ isInformational st = true ∨ st = 204 ∨ st = 304)
  · simp only [h1, and_self, ↓reduceIte, ite_prop_eq]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : isReq = false ∧ m = str "CONNECT" ∧ isSuccessful st = true
    · simp only [h2, and_self, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      cases hte : combinedValue fs (str "Transfer-Encoding") with
      | none =>
        simp only [contentLengthF_iff, exists_eq_left]
        generalize contentLengthF ch fs = cl
        cases cl <;> simp only [ite_prop_eq]
      | some tv =>
        simp only []
        cases hp : parseTransferEncoding tv with
        | none =>
          have hno : ∀ tcs, ¬ TransferEncodingValue tv tcs := by
            intro tcs h
            rw [← parseTransferEncoding_iff, hp] at h
            cases h
          cases hb : ch.bothClTe <;>
            by_cases hcl : countOf fs (str "Content-Length") > 0 <;>
            simp [hcl, hno, ite_prop_eq]
        | some tcs =>
          have hex : ∀ P : List TransferCoding → Prop,
              (∃ t, TransferEncodingValue tv t ∧ P t) ↔ P tcs := by
            intro P
            constructor
            · rintro ⟨t, h, hP⟩
              rw [← parseTransferEncoding_iff, hp] at h
              cases h
              exact hP
            · intro hP
              exact ⟨tcs, (parseTransferEncoding_iff tv tcs).mp hp, hP⟩
          have hyes : ∃ t, TransferEncodingValue tv t :=
            ⟨tcs, (parseTransferEncoding_iff tv tcs).mp hp⟩
          rw [hex]
          cases hb : ch.bothClTe <;>
            by_cases hcl : countOf fs (str "Content-Length") > 0 <;>
            simp [hcl, hyes, ite_prop_eq]

/-- The Host rules a server enforces (RFC 9112 3.2). -/
def hostOkB (version : Version) (fields : List Field) : Bool :=
  (!version.atLeast11 || decide (countOf fields (str "Host") ≥ 1)) &&
    decide (countOf fields (str "Host") ≤ 1) &&
    (valuesOf fields (str "Host")).all hostValueB

theorem hostOkB_iff (version : Version) (fields : List Field) :
    hostOkB version fields = true ↔ HostOk version fields := by
  unfold hostOkB HostOk
  cases version.atLeast11 <;>
    simp [List.all_eq_true, hostValueB_iff, and_assoc]

/-- The connection persists after this message (RFC 9112 9.3). -/
def persistsB (ch : Choices) (version : Version) (fields : List Field) : Bool :=
  !hasConnOptB fields (str "close") &&
    (version.atLeast11 ||
      (version == http10 && hasConnOptB fields (str "keep-alive") && ch.honorKeepAlive))

theorem persistsB_iff (ch : Choices) (version : Version) (fields : List Field) :
    persistsB ch version fields = true ↔ persists ch version fields := by
  unfold persistsB persists
  rw [← hasConnOptB_iff, ← hasConnOptB_iff]
  cases hasConnOptB fields (str "close") <;>
    cases hasConnOptB fields (str "keep-alive") <;>
    cases version.atLeast11 <;> simp

/-- The server must close after responding to a request with this version and
these fields (RFC 9112 6.1, 9.3, 9.6). -/
def closeRequiredB (ch : Choices) (version : Version) (fields : List Field) : Bool :=
  (decide (countOf fields (str "Content-Length") > 0) &&
      decide (countOf fields (str "Transfer-Encoding") > 0)) ||
    (version == http10 && decide (countOf fields (str "Transfer-Encoding") > 0)) ||
    !persistsB ch version fields

theorem closeRequiredB_iff (ch : Choices) (version : Version) (fields : List Field) :
    closeRequiredB ch version fields = true ↔ closeRequired ch version fields := by
  unfold closeRequiredB closeRequired framingForbidsReuse
  rw [← persistsB_iff]
  cases persistsB ch version fields <;> simp

/-- A CONNECT target port is valid (RFC 9110 9.3.6). -/
def connectPortValidB (p : Bytes) : Bool := !p.isEmpty && decide (decValue p ≤ 65535)

theorem connectPortValidB_iff (p : Bytes) : connectPortValidB p = true ↔ connectPortValid p := by
  unfold connectPortValidB connectPortValid
  cases p <;> simp

/-- An http or https URI has an authority with a host (RFC 9110 4.2.1, 4.2.2). -/
def httpHostOkB (u : AbsUri) : Bool :=
  !u.isHttpOrHttps ||
    match u.authority with
    | some a => !a.host.isEmpty
    | none => false

theorem httpHostOkB_iff (u : AbsUri) : httpHostOkB u = true ↔ u.httpHostOk := by
  unfold httpHostOkB AbsUri.httpHostOk
  cases u.isHttpOrHttps <;> cases u.authority <;> simp

/-- The Transfer-Encoding codings of the fields, when the value parses. -/
def transferCodingsOf (fields : List Field) : Option (List TransferCoding) :=
  match combinedValue fields (str "Transfer-Encoding") with
  | some tv => parseTransferEncoding tv
  | none => none

/-- Some parsed Transfer-Encoding coding of the fields passes `p`. -/
theorem transferCodingsOf_any_iff (fields : List Field) (p : TransferCoding → Bool) :
    (match transferCodingsOf fields with
      | some tcs => tcs.any p
      | none => false) = true ↔
    ∃ tv tcs, combinedValue fields (str "Transfer-Encoding") = some tv ∧
      TransferEncodingValue tv tcs ∧ ∃ tc ∈ tcs, p tc = true := by
  unfold transferCodingsOf
  cases combinedValue fields (str "Transfer-Encoding") with
  | none => simp
  | some tv =>
    cases hp : parseTransferEncoding tv with
    | none =>
      simp only [hp, Bool.false_eq_true, false_iff]
      rintro ⟨tv', tcs, htv, h, -⟩
      cases htv
      rw [← parseTransferEncoding_iff, hp] at h
      cases h
    | some tcs =>
      simp only [hp, List.any_eq_true]
      constructor
      · intro h
        exact ⟨tv, tcs, rfl, (parseTransferEncoding_iff tv tcs).mp hp, h⟩
      · rintro ⟨tv', tcs', htv, h, hex⟩
        cases htv
        rw [← parseTransferEncoding_iff, hp] at h
        cases h
        exact hex

/-- The chunked coding has parameters (RFC 9112 7.1). -/
def chunkedHasParamsB (fields : List Field) : Bool :=
  match transferCodingsOf fields with
  | some tcs => tcs.any (fun tc => isChunked tc && !tc.params.isEmpty)
  | none => false

theorem chunkedHasParamsB_iff (fields : List Field) :
    chunkedHasParamsB fields = true ↔ chunkedHasParams fields := by
  unfold chunkedHasParamsB chunkedHasParams
  simp only [transferCodingsOf_any_iff, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]

/-- A compression coding has parameters (RFC 9112 7.2). -/
def compressionHasParamsB (fields : List Field) : Bool :=
  match transferCodingsOf fields with
  | some tcs => tcs.any (fun tc => isCompressionCoding tc && !tc.params.isEmpty)
  | none => false

theorem compressionHasParamsB_iff (fields : List Field) :
    compressionHasParamsB fields = true ↔ compressionHasParams fields := by
  unfold compressionHasParamsB compressionHasParams
  simp only [transferCodingsOf_any_iff, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]

end Http1Spec.Ref
