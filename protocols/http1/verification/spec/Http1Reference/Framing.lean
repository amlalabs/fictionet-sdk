import Http1Reference.Coding
import Http1Reference.KnownFields
import Http1Reference.Target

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

theorem framingF_iff (ch : Choices) (c : FramingCtx) (r : Except FramingError BodyKind) :
    Framing ch c r ↔ r = framingF ch c := by
  sorry

/-- The Host rules a server enforces (RFC 9112 3.2). -/
def hostOkB (version : Version) (fields : List Field) : Bool :=
  (!version.atLeast11 || decide (countOf fields (str "Host") ≥ 1)) &&
    decide (countOf fields (str "Host") ≤ 1) &&
    (valuesOf fields (str "Host")).all hostValueB

theorem hostOkB_iff (version : Version) (fields : List Field) :
    hostOkB version fields = true ↔ HostOk version fields := by
  sorry

/-- The connection persists after this message (RFC 9112 9.3). -/
def persistsB (ch : Choices) (version : Version) (fields : List Field) : Bool :=
  !hasConnOptB fields (str "close") &&
    (version.atLeast11 ||
      (version == http10 && hasConnOptB fields (str "keep-alive") && ch.honorKeepAlive))

theorem persistsB_iff (ch : Choices) (version : Version) (fields : List Field) :
    persistsB ch version fields = true ↔ persists ch version fields := by
  sorry

/-- The server must close after responding to a request with this version and
these fields (RFC 9112 6.1, 9.3, 9.6). -/
def closeRequiredB (ch : Choices) (version : Version) (fields : List Field) : Bool :=
  (decide (countOf fields (str "Content-Length") > 0) &&
      decide (countOf fields (str "Transfer-Encoding") > 0)) ||
    (version == http10 && decide (countOf fields (str "Transfer-Encoding") > 0)) ||
    !persistsB ch version fields

theorem closeRequiredB_iff (ch : Choices) (version : Version) (fields : List Field) :
    closeRequiredB ch version fields = true ↔ closeRequired ch version fields := by
  sorry

/-- A CONNECT target port is valid (RFC 9110 9.3.6). -/
def connectPortValidB (p : Bytes) : Bool := !p.isEmpty && decide (decValue p ≤ 65535)

theorem connectPortValidB_iff (p : Bytes) : connectPortValidB p = true ↔ connectPortValid p := by
  sorry

/-- An http or https URI has an authority with a host (RFC 9110 4.2.1, 4.2.2). -/
def httpHostOkB (u : AbsUri) : Bool :=
  !u.isHttpOrHttps ||
    match u.authority with
    | some a => !a.host.isEmpty
    | none => false

theorem httpHostOkB_iff (u : AbsUri) : httpHostOkB u = true ↔ u.httpHostOk := by
  sorry

/-- The Transfer-Encoding codings of the fields, when the value parses. -/
def transferCodingsOf (fields : List Field) : Option (List TransferCoding) :=
  match combinedValue fields (str "Transfer-Encoding") with
  | some tv => parseTransferEncoding tv
  | none => none

/-- The chunked coding has parameters (RFC 9112 7.1). -/
def chunkedHasParamsB (fields : List Field) : Bool :=
  match transferCodingsOf fields with
  | some tcs => tcs.any (fun tc => isChunked tc && !tc.params.isEmpty)
  | none => false

theorem chunkedHasParamsB_iff (fields : List Field) :
    chunkedHasParamsB fields = true ↔ chunkedHasParams fields := by
  sorry

/-- A compression coding has parameters (RFC 9112 7.2). -/
def compressionHasParamsB (fields : List Field) : Bool :=
  match transferCodingsOf fields with
  | some tcs => tcs.any (fun tc => isCompressionCoding tc && !tc.params.isEmpty)
  | none => false

theorem compressionHasParamsB_iff (fields : List Field) :
    compressionHasParamsB fields = true ↔ compressionHasParams fields := by
  sorry

end Http1Spec.Ref
