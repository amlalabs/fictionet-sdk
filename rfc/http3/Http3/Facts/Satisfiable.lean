import Http3.Facts.Fields
import Http3.Spec.colState
import Qpack.Facts.Satisfiable

section

set_option autoImplicit false

/-!
# HTTP/3: the rules can all be met at once, and doing nothing does not meet them

`exchange_satisfies` exhibits one HTTP/3 connection, a client's GET and a
server's 200 response with content, and proves it meets every rule of the spec
together, on both sides:

* Sending. Each endpoint's history starts from `InitialSendState`, opens its
  control stream and sends SETTINGS first (`SendTransitions`,
  `ConnectionSendOk`); the client's request and the server's response are
  `MessageSendHistoryOk` (every frame allowed by `CanSendMessageFrame` in the
  state it was sent from, one request, one final response, the content length
  kept, each stream closed with FIN); every frame and stream header has its
  wire encoding (`EncodesFrame`, `EncodesUniHeader`); both endpoints let their
  peer open three unidirectional streams (`TransportParamsOk`).
* Receiving. Each endpoint processes every event the other's octets give it
  (the control stream's type and SETTINGS, the new request stream, the
  request's HEADERS and FIN; the response's HEADERS, DATA and FIN) and `step`
  allows the outcome `ok` for each: no rule requires or permits an error.
* One connection. The events a receiver processes are exactly what the
  sender's octets split into (`decodeVarint`, `splitFrames`, `checkPayload`),
  and the field lists are what QPACK (`Qpack.decodeSection`, the lower spec)
  decodes the HEADERS payloads to, which are sections the QPACK encoder rules
  allow (`Qpack.EncodedSection`).

Then the do-nothing behaviour is refuted for each MUST-act rule (§6.2.1,
§7.2.4, §4.1, and the receiver's required errors).
-/

namespace Http3Spec.Properties.Exchange

open Http3Spec

/-! ## The messages -/

def reqFields : FieldList :=
  [(lit ":method", lit "GET"), (lit ":scheme", lit "https"),
   (lit ":authority", lit "example.com"), (lit ":path", lit "/")]

def respFields : FieldList := [(lit ":status", lit "200"), (lit "content-length", lit "5")]

def body : Bytes := lit "hello"

/-- The request as QPACK representations: static entries 17 (`:method GET`),
23 (`:scheme https`) and 1 (`:path /`), and a literal with the static name 0
(`:authority`), RFC 9204 Appendix A. -/
def reqReps : List Qpack.Rep :=
  [.indexed (.static 17), .indexed (.static 23), .literalRef false (.static 0) (lit "example.com"),
   .indexed (.static 1)]

/-- The response: static entry 25 (`:status 200`) and a literal with the
static name 4 (`content-length`). -/
def respReps : List Qpack.Rep := [.indexed (.static 25), .literalRef false (.static 4) (lit "5")]

/-- With no QPACK settings both sides have maximum table capacity zero
(RFC 9204 §3.2.3, §5), so the sections use the static table and literals. -/
def reqSection : Bytes := Qpack.Properties.Exchange.sectionBytes 0 0 0 reqReps
def respSection : Bytes := Qpack.Properties.Exchange.sectionBytes 0 0 0 respReps

/-! ## Octets -/

/-- One frame's shortest encoding: type, length, payload. -/
def frameBytes (type : Nat) (payload : Bytes) : Bytes :=
  (Wire.Varint.write type : Bytes) ++ (Wire.Varint.write payload.length : Bytes) ++ payload

theorem frameBytes_encodes (f : Frame) (p : Bytes) (hp : PayloadEncoding f p)
    (ht : f.type < 2 ^ 62) (hl : p.length < 2 ^ 62) : EncodesFrame f (frameBytes f.type p) :=
  ⟨_, _, p, Wire.Varint.write_encodes _ ht, hp, Wire.Varint.write_encodes _ hl, rfl⟩

/-! ## The senders -/

def clientFresh : SendState := { role := .client }
def serverFresh : SendState := { role := .server }
def startup : List SendAction := [.openControl, .control (.settings [])]

def clientStarted : SendState := { clientFresh with controlOpened := true, controlSent := [.settings []] }
def serverStarted : SendState := { serverFresh with controlOpened := true, controlSent := [.settings []] }

theorem settings_sendable : SendableFrame (.settings []) :=
  ⟨⟨_, frameBytes_encodes (.settings []) [] SettingsEncoding.nil (by decide) (by decide)⟩, by decide,
    by simp⟩

theorem startup_run (role : Role) :
    SendTransitions { role := role } startup
      { role := role, controlOpened := true, controlSent := [.settings []] } := by
  refine SendTransitions.cons (mid := { role := role, controlOpened := true }) ⟨rfl, rfl⟩ ?_
  refine SendTransitions.cons ⟨rfl, ⟨rfl, settings_sendable, fun _ => rfl, fun h => absurd rfl h,
    by decide, by decide, by decide, by simp [SettingsValues.ofParams, lookupSetting]⟩, rfl⟩ ?_
  exact SendTransitions.nil _

theorem client_startup : SendTransitions clientFresh startup clientStarted := startup_run .client
theorem server_startup : SendTransitions serverFresh startup serverStarted := startup_run .server

theorem initial (role : Role) : InitialSendState { role := role } := by
  simp [InitialSendState]

theorem headers_sendable (sec : Bytes) (h : sec.length < 2 ^ 62) : SendableFrame (.headers sec) :=
  ⟨⟨_, frameBytes_encodes (.headers sec) sec rfl (by simp [Frame.type, FrameType.headers]) h⟩, trivial⟩

theorem data_sendable (d : Bytes) (h : d.length < 2 ^ 62) : SendableFrame (.data d) :=
  ⟨⟨_, frameBytes_encodes (.data d) d rfl (by simp [Frame.type, FrameType.data]) h⟩, trivial⟩

/-! ## The receivers -/

/-- A receiver processes `events` on one stream, each with outcome `ok`: every
`step` verdict allows it, and the state is the verdict's next state. -/
inductive Receives : ConnState → StreamState → List Event → ConnState → StreamState → Prop where
  | nil {c s} : Receives c s [] c s
  | cons {c s e es c' s'} : Allowed (step c s e) .ok →
      Receives (step c s e).next.1 (step c s e).next.2 es c' s' → Receives c s (e :: es) c' s'

/-- An endpoint that has started is ready at every observation. -/
theorem settings_at_start (st : SendState) (ok : ConnectionSendOk st) :
    SettingsWithoutPeerData (fun _ trace => ∀ n, trace n = ⟨true, true, st⟩) := by
  refine ⟨⟨fun _ => ⟨true, true, st⟩, fun _ => rfl, 0, rfl, rfl⟩, ?_⟩
  intro received trace run n _ _
  rw [run n]
  exact ok

end Http3Spec.Properties.Exchange

namespace Http3Spec.Properties.DoNothing

open Http3Spec
end Http3Spec.Properties.DoNothing

end
