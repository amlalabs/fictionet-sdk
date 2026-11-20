import Http1EngineSpec

/-!
# The engine spec refines the protocol's connection rules (statement)

The protocol's connection rules of RFC 9112 Section 9 are the trace predicates
`Http1Spec.ClientTraceOk` and `Http1Spec.ServerTraceOk`
(`Http1EngineSpec/Connection.lean`). The engine spec states the same rules as
the machine `HttpSpec.Move` / `HttpSpec.Transition`. This file states that the
machine refines the predicates: every finite run from `initial` projects to an
event trace that satisfies them. The projection reads only the machine's own
inputs, states and outputs.

`ClientRefines` and `ServerRefines` are stated here as propositions. They are
not proved yet.

The two specs read Connection options with one reader: `HttpSpec.option` is
`Http1Spec.hasConnectionOption` (`option_iff`), and `HttpSpec.expects100` is
`Http1Spec.hasExpect100` (`expects100_iff`).
-/

namespace HttpSpec.SpecDone

open Http1Spec (ClientEvent ServerEvent Choices)

set_option autoImplicit false

/-! ## One reader for Connection options and Expect -/

/-- The engine reads a Connection option exactly as the protocol spec does
(RFC 9110 7.6.1). -/
theorem option_iff (fs : List Field) (name : String) :
    option fs name = true ↔ Http1Spec.hasConnectionOption fs (bytes name) :=
  decide_eq_true_iff

/-- The engine reads the 100-continue expectation exactly as the protocol spec
does (RFC 9110 10.1.1). -/
theorem expects100_iff (r : Request) :
    expects100 r = true ↔ Http1Spec.hasExpect100 r.headers :=
  decide_eq_true_iff

/-! ## Finite runs -/

/-- One transition of a run: the state before, the input, the observation and
the state after. -/
structure Step where
  before : State
  input : Input
  observation : Observation
  after : State

/-- A finite run of the engine machine from `s`: its transitions in order. -/
inductive Steps (cfg : Config) (facts : ApplicationFacts) : State → List Step → State → Prop where
  | nil (s : State) : Steps cfg facts s [] s
  | snoc {s t u : State} {xs : List Step} {i : Input} {o : Observation} :
      Steps cfg facts s xs t → Transition cfg facts t i o u →
      Steps cfg facts s (xs ++ [⟨t, i, o, u⟩]) u

/-- The first `n` transitions of an infinite run. -/
def runSteps {cfg : Config} {facts : ApplicationFacts} (r : Run cfg facts) : Nat → List Step
  | 0 => []
  | n + 1 => runSteps r n ++ [⟨r.state n, r.input n, r.observation n, r.state (n + 1)⟩]

/-! ## The projection to events -/

/-- The step ended the engine's sending direction: a half-close or a close
(RFC 9112 9.6; `halfClose`, `close`, `stopBody`). This is the `close` event of
both sides. -/
def Step.ends (x : Step) : Prop := x.before.write ≠ .ended ∧ x.after.write = .ended

instance (x : Step) : Decidable x.ends := inferInstanceAs (Decidable (_ ∧ _))

/-- The transport commands the step queued. -/
def Step.written (x : Step) : List TransportOut :=
  x.after.transport.drop x.before.transport.length

/-- The response heads among transport commands. -/
def responsesIn (outs : List TransportOut) : List Response :=
  outs.filterMap (fun out => match out with
    | .writeResponse r _ => some r
    | _ => none)

/-- What a client step is in the protocol's events:
* a request command: `sendRequest`, with whether the request carries "close";
* a response head: `recvResponse` for the oldest outstanding request, with the
  response's own version and fields, and whether its body runs to the close
  (`closeDelimited` of the framing the decoder gave). A response head taken
  with no request outstanding would be `deliverUnsolicited`;
* surplus octets with no request outstanding (`Input.extra`): `recvUnsolicited`;
* then `close` when the step ended the sending direction. -/
def clientEvents (x : Step) : List ClientEvent :=
  (match x.input with
    | .app (.request r _ _) | .app (.retry _ r _ _) =>
      [.sendRequest r.method (option r.headers "close")]
    | .responseHead r kind =>
      match x.before.pending with
      | e :: _ => [.recvResponse e.request.method r.status r.version r.headers (closeDelimited kind)]
      | [] => [.deliverUnsolicited]
    | .extra _ => [.recvUnsolicited]
    | _ => []) ++
  (if x.ends then [.close] else [])

/-- What a server step is in the protocol's events:
* the machine numbered a new request (`nextNumber` grew): `recvRequest` with
  the number, method, version and fields of the exchange it recorded. A head
  the decoder could not recover is recorded with its method only
  (`rejectedExchange`);
* `process` and `processed` commands: `process`, `finishProcessing`;
* each response head the step queued for the transport: `sendResponse` to the
  oldest pending request, with the status and "close" option of the head as
  written (after `withClose`). With no request pending the number is one no
  request has, so such a response fails `ServerTraceOk`;
* then `close` when the step ended the sending direction. -/
def serverEvents (x : Step) : List ServerEvent :=
  (if x.after.nextNumber = x.before.nextNumber + 1 then
    (x.after.pending.getLast?.map (fun e =>
      ServerEvent.recvRequest e.number e.request.method e.request.version e.request.headers)).toList
   else []) ++
  (match x.input with
    | .app (.process n) => [.process n]
    | .app (.processed n) => [.finishProcessing n]
    | _ => []) ++
  ((responsesIn x.written).map (fun r => ServerEvent.sendResponse
    ((x.before.pending.head?.map (·.number)).getD x.before.nextNumber) r.status
    (option r.headers "close"))) ++
  (if x.ends then [.close] else [])

/-! ## The recipient's keep-alive choice

`Persists` leaves keeping an HTTP/1.0 connection with "keep-alive" to the
engine, message by message. The protocol's `Choices.honorKeepAlive` is one
choice for the connection (RFC 9112 9.3: "the recipient wishes to honor the
HTTP/1.0 \"keep-alive\" mechanism"). A run is a run of a recipient with choice
`ch` when it keeps such a connection only if `ch` honors keep-alive. -/

/-- A client that reads no further response and sends no further request. -/
def ClientEnding (s : State) : Prop :=
  s.live = false ∨ (s.stopRequests = true ∧
    (s.read = .ended ∨ s.read = .discard ∨ s.read = .paused ∨
      ∃ rd, s.read = .body rd ∧ rd.closeAfter = true))

/-- The server kept no connection after a request below HTTP/1.1, unless `ch`
honors keep-alive. -/
def ServerHonors (ch : Choices) (xs : List Step) : Prop :=
  ch.honorKeepAlive = true ∨
    ∀ x ∈ xs, ∀ e ∈ x.after.pending, e.request.version.atLeast11 = false → e.persistent = false

/-- The client kept no connection after a response below HTTP/1.1, unless `ch`
honors keep-alive. -/
def ClientHonors (ch : Choices) (xs : List Step) : Prop :=
  ch.honorKeepAlive = true ∨
    ∀ x ∈ xs, ∀ r kind, x.input = .responseHead r kind → r.version.atLeast11 = false →
      ClientEnding x.after

/-! ## The property -/

/-- Every finite run of a client engine projects to a trace that satisfies the
protocol's client connection rules (RFC 9112 9.2, 9.3, 9.3.2, 9.6, 6.1). The
connection is one opened to retry a failed pipeline exactly when its recovery
record says so (`initial`); the engine supports persistent connections. -/
def ClientRefines : Prop :=
  ∀ (cfg : Config) (facts : ApplicationFacts) (ch : Choices) (recovery : Option Recovery)
    (xs : List Step) (t : State),
    Steps cfg facts (initial false recovery) xs t → ClientHonors ch xs →
    Http1Spec.ClientTraceOk ch (recovery.any (·.failedPipeline)) true (xs.flatMap clientEvents)

/-- Every finite run of a server engine projects to a trace that satisfies the
protocol's server connection rules (RFC 9112 9.3, 9.3.2, 9.6, 6.1; RFC 9110
7.8, 9.3.6, 15.2). `safe` is the method-level safety knowledge (RFC 9110
9.2.1); the application's per-request facts stay within it. -/
def ServerRefines : Prop :=
  ∀ (cfg : Config) (facts : ApplicationFacts) (ch : Choices) (safe : Bytes → Bool)
    (recovery : Option Recovery) (xs : List Step) (t : State),
    (∀ r, facts.safeRequest r → safe r.method = true) →
    Steps cfg facts (initial true recovery) xs t → ServerHonors ch xs →
    Http1Spec.ServerTraceOk ch true safe (xs.flatMap serverEvents)

/-- The engine spec refines the protocol spec's connection rules. The TLS rules
(`Http1Spec.TlsTraceOk`, RFC 9112 9.7, 9.8) are stated separately. -/
def Refines : Prop := ClientRefines ∧ ServerRefines

end HttpSpec.SpecDone
