import HttpSemantics.Satisfiable

/-! # The do-nothing endpoint does not meet the contract

`HttpSemantics.Satisfiable.satisfiable` proves `Obligations (impl role)` for an
endpoint that does the work (the `run_*` theorems there are concrete calls
where it sends, forwards, parses and accepts). `silent role` keeps that
endpoint's helper operations and replaces every endpoint operation with doing
nothing: no output, no action, no flag set. Each theorem below is one RFC rule
that requires an action, refused for the silent endpoint. The obligations the
silent endpoint meets are prohibitions (MUST NOT) or rules on what an output
must be when there is one.
-/

namespace HttpSemantics.Properties

open HttpSemantics

/-- Every endpoint operation does nothing. -/
def silentEndpoint : (input : EndpointInput) → EndpointResult input
  | .generateFields _ _ => ([], [])
  | .generateSection _ _ _ _ => none
  | .generateList _ _ _ => none
  | .generateBws => []
  | .receiveBws _ => none
  | .receiveQuoted _ => none
  | .receiveElement _ _ => none
  | .applyRequest _ => false
  | .requestFieldLimit _ => none
  | .forwardFields _ _ _ _ _ _ _ _ => none
  | .sendConnectionOptions _ _ => ([], [])
  | .generateTrailers _ => []
  | .repeatedTrailerDefinition => (false, false)
  | .mergeTrailer _ _ _ => none
  | .translateFields _ _ _ _ => []
  | .deliverCookies _ => []
  | .forwardLength _ _ _ => none
  | .serverSupport => fun _ => false
  | .resourceAction _ _ _ => false
  | .proxyRetry _ _ _ _ => false
  | .sendMethodContent _ _ _ => none
  | .receiveConnectTarget _ => false
  | .sendRequestControl _ _ _ => none
  | .selectAuthority _ => none
  | .translateHost _ _ _ => []
  | .sendMessage _ _ _ _ => none
  | .sendInterim _ => none
  | .forwardInterim _ _ => false
  | .completeResponse _ => none
  | .receiveMessage _ _ _ _ _ _ _ _ => ⟨false, false, none⟩
  | .framingFailure _ _ => (false, false, none)
  | .answerRequest _ => false
  | .afterMessage _ _ => false
  | .shortBody _ _ _ => (false, false)

/-- The working implementation's helpers, with the silent endpoint. -/
noncomputable def silent (role : EndpointRole) : Implementation :=
  { Satisfiable.impl role with endpoint := silentEndpoint }

/-- RFC 9112 6.3 items 4 and 5: on a framing error a server closes after a
400. -/
theorem silent_framingErrors (role : EndpointRole) :
    ¬ ∀ r e, FramingFailure r e ((silent role).endpoint (.framingFailure r e)).1
      ((silent role).endpoint (.framingFailure r e)).2.1
      ((silent role).endpoint (.framingFailure r e)).2.2 := by
  intro h
  have := (h .server .invalidLength).1
  simp [silent, silentEndpoint] at this

/-- A request with both Content-Length and Transfer-Encoding. -/
def bothFraming : Http1FramingInput :=
  ⟨.request (ascii "POST"), .value 5, .codings [ascii "chunked"]⟩

/-- RFC 9112 6.1: the server closes after answering a request with both
Content-Length and Transfer-Encoding. -/
theorem silent_closeAfterAmbiguity (role : EndpointRole) :
    RequestMustClose bothFraming = true ∧
      (silent role).endpoint (.answerRequest bothFraming) = false :=
  ⟨by decide, rfl⟩

/-- RFC 9112 6.1: a recipient closes after an HTTP/1.0 message with
Transfer-Encoding. -/
theorem silent_closeAfterOldTransfer (role : EndpointRole) :
    OldTransferMustClose true bothFraming = true ∧
      (silent role).endpoint (.afterMessage true bothFraming) = false :=
  ⟨by decide, rfl⟩

/-- RFC 9112 6.3 item 6: a body cut short is recorded incomplete and the
connection closed. -/
theorem silent_incompleteBodies (role : EndpointRole) :
    ¬ ShortBody 5 2 true ((silent role).endpoint (.shortBody 5 2 true)).1
      ((silent role).endpoint (.shortBody 5 2 true)).2 := by
  intro h
  have := (h (by decide) rfl).1
  simp [silent, silentEndpoint] at this

/-- RFC 9110 9.1: a general-purpose server supports GET and HEAD. -/
theorem silent_serverMethods :
    ¬ ServerMethods .generalPurposeServer ((silent .generalPurposeServer).endpoint .serverSupport) := by
  intro h
  have := (h rfl).1
  simp [silent, silentEndpoint] at this

/-- RFC 9110 5.4: request fields larger than the server processes get a 4xx. -/
theorem silent_oversizedRequests (role : EndpointRole) :
    ¬ RequestFieldLimit true ((silent role).endpoint (.requestFieldLimit true)) := by
  intro h
  obtain ⟨n, hn, _⟩ := h rfl
  simp [silent, silentEndpoint] at hn

/-- RFC 9110 5.6.4: a recipient interprets a quoted-string. -/
theorem silent_quotedPairs (role : EndpointRole) :
    ¬ ((∃ meaning, Quoted (ascii "\"a\"") meaning) →
      ∃ meaning, (silent role).endpoint (.receiveQuoted (ascii "\"a\"")) = some meaning) := by
  intro h
  have hq : Quoted (ascii "\"a\"") (ascii "a") :=
    ⟨ascii "a", by decide +kernel, Examples.quoted_plain _ (by decide +kernel)⟩
  obtain ⟨_, hm⟩ := h ⟨_, hq⟩
  simp [silent, silentEndpoint] at hm

/-- RFC 9110 5.6.3: a recipient parses and removes bad whitespace. -/
theorem silent_receivedWhitespace (role : EndpointRole) :
    ¬ (match (silent role).endpoint (.receiveBws (ascii " ")) with
      | none => ows (ascii " ") = false
      | some meaning => ReceiveBws (ascii " ") meaning) := by
  simp only [silent, silentEndpoint]
  decide +kernel

/-- RFC 9110 9.3.6: a server rejects a CONNECT with an empty port. -/
theorem silent_connectTargets (role : EndpointRole) :
    ¬ ConnectTargetReceived (ascii "a:") ((silent role).endpoint (.receiveConnectTarget (ascii "a:"))) := by
  intro h
  have := h (by decide +kernel)
  simp [silent, silentEndpoint] at this

/-- RFC 9110 15.2: a proxy forwards an informational response it did not ask
for. -/
theorem silent_interimForwarding (role : EndpointRole) :
    ¬ ForwardInterim 100 false ((silent role).endpoint (.forwardInterim 100 false)) := by
  intro h
  have := h (by decide) rfl
  simp [silent, silentEndpoint] at this

/-- RFC 9110 15: a client parses the responses it receives. -/
theorem silent_responseOrder (role : EndpointRole) :
    ¬ ParseResponses [ascii "200"] ((silent role).endpoint (.completeResponse [ascii "200"])) := by
  intro h
  have := h.2 [200] (by decide +kernel) ⟨[], 200, rfl, rfl, by decide +kernel, by decide +kernel⟩
  simp [silent, silentEndpoint] at this

/-- RFC 9113 8.2.3, RFC 9114 4.2.1: split cookies are delivered joined. -/
theorem silent_cookies (role : EndpointRole) :
    ¬ CookiesDelivered [⟨ascii "cookie", ascii "a=1"⟩]
      ((silent role).endpoint (.deliverCookies [⟨ascii "cookie", ascii "a=1"⟩])) := by
  intro h
  have := h.1
  simp only [silent, silentEndpoint] at this
  revert this
  decide +kernel

/-- RFC 9113 8.3.1: the target authority is taken from :authority, or from
Host. -/
theorem silent_authoritySelection (role : EndpointRole) :
    (silent role).endpoint (.selectAuthority [⟨ascii "host", ascii "a"⟩]) ≠
      targetAuthority [⟨ascii "host", ascii "a"⟩] := by
  have : targetAuthority [⟨ascii "host", ascii "a"⟩] = some (ascii "a") := by decide +kernel
  rw [this]
  exact (Option.some_ne_none _).symm

/-- RFC 9113 8.3.1: an intermediary translating a request with :authority to
HTTP/1.1 generates Host from it when the request has none. -/
theorem silent_hostTranslation (role : EndpointRole) :
    ¬ HostFromAuthority .http1 [⟨ascii ":authority", ascii "a"⟩]
      ((silent role).endpoint (.translateHost .http1 [⟨ascii ":authority", ascii "a"⟩] false)) false := by
  intro h
  have := h rfl (ascii "a") (by decide +kernel) (by decide +kernel) (Or.inr (by decide +kernel))
  simp only [silent, silentEndpoint] at this
  revert this
  decide +kernel

/-- So the silent endpoint does not meet the contract, in any role. -/
theorem silent_refused (role : EndpointRole) : ¬ Obligations (silent role) :=
  fun h => silent_framingErrors role h.framingErrors

end HttpSemantics.Properties
