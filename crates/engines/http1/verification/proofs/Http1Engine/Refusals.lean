import Http1Engine.StepActivity

/-! # Refused request heads on the server's application port

Only a decoder refusal while the server is taking a head counts. A broken
body, an application command the server declines, and a stream already
being discarded are different. The report belongs to the decision even
if the automatic response has to wait behind earlier exchanges. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1Timeout
open Http1EngineLengthBody (Pushed)
open fictionet_proto_http1.http1.head (RequestError)

set_option autoImplicit false

namespace Http1Reports

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

def refusals (es : List (Event B)) : List (U64 × U16 × fictionet_engine_http1.Error) :=
  es.filterMap fun e => match e with
    | .RequestRejected number status reason => some (number, status, reason)
    | _ => none

/-- Classify the HTTP decoder's answer before any event is queued. -/
def rejected : Option fictionet_proto_http1.http1.decoder.Event → Option RequestError
  | some (.RejectedHead err) => some err
  | _ => none

/-- Read only the unconsumed part of the segment, or the end of the
stream if it arrived in the middle of a head. -/
def inspect (s : Engine) : Result (Option RequestError) := do
  match s.segment with
  | none =>
    match s.below with
    | .Ended _ =>
      if s.reading.settled then ok none
      else if s.reading.started then
        let (answer, _) ← s.decoder.end
        ok (rejected answer.event)
      else ok none
    | _ => ok none
  | some held =>
    let n ← fictionet_core.byte_stream.octets.Octets.len aR held.bytes
    if held.at ≥ n ∧ s.reading.again = false then ok none
    else
      let reader ← if s.reading.started then ok s.decoder
        else fictionet_proto_http1.http1.decoder.Decoder.impl.request s.decoder
      let bytes ← fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes
      let tail ← fields.tail bytes held.at
      let (answer, _) ← reader.step tail
      ok (rejected answer.event)

/-- A read runs only after the transport failure and autonomous rules
have had their turn. The reference uses the input and the decoder,
independently of the application queue's new contents. -/
def decision (s : Engine) : Result (Option RequestError) := do
  if s.connection.live then
    match s.below with
    | .Failed => ok none
    | _ =>
      let (did, _) ← rules.Http1.drive aR aM cB hH kK cC s
      if did then ok none
      else
        let ready ← rules.Http1.readable aR aM cB hH kK cC s
        if ready then
          match s.read with
          | .Head => inspect aR s
          | _ => ok none
        else ok none
  else ok none

/-- The diagnosis and status for every request fault. The field and
chunk cases also cover decoder faults that normally arise later. -/
def reply : RequestError → fictionet_engine_http1.Error × U16
  -- RFC 9112 §5.1 requires 400 for whitespace before the colon.
  | .WsBeforeColon => (.Malformed, 400#u16)
  -- RFC 9112 §5.2. Reject folding instead of replacing it with spaces.
  | .ObsFold => (.Malformed, 400#u16)
  -- RFC 9112 §3.2 requires 400 for a missing, repeated or invalid Host.
  | .Host => (.BadHost, 400#u16)
  -- RFC 9110 §§4.2.1–4.2.2, 4.2.4. Reject an empty host and treat
  -- userinfo as an error, choosing 400 under §15.5.1.
  | .HttpEmptyHost | .Userinfo => (.BadHost, 400#u16)
  -- RFC 9110 §9.3.6. Reject the CONNECT port with the suggested 400.
  | .ConnectPort => (.BadTargetPort, 400#u16)
  -- RFC 9112 §3. Use the recommended 501 and the required 414.
  | .MethodTooLong => (.MethodTooLong, 501#u16)
  | .TargetTooLong => (.TargetTooLong, 414#u16)
  -- RFC 9110 §§5.4, 6.5. Choose 431 (RFC 6585 §5) for excess fields.
  | .HeaderTooLarge | .TrailerTooLarge => (.FieldsTooLarge, 431#u16)
  -- RFC 9112 §6.3, steps 4 and 5, require 400 for these framing errors.
  | .Framing .TeNotChunkedFinal => (.NonfinalChunked, 400#u16)
  | .Framing .InvalidContentLength => (.InvalidLength, 400#u16)
  -- RFC 9112 §§2.2, 6.1. Treat invalid transfer syntax as bad framing.
  | .Framing .InvalidTransferEncoding => (.NonfinalChunked, 400#u16)
  -- RFC 9112 §§6.1, 6.3. Choose 400 for a request with both fields.
  | .Framing .BothClTe => (.BothFraming, 400#u16)
  -- RFC 9110 §8.6. Choose 400 even for equal repeated lengths.
  | .Framing .RepeatedCl => (.RepeatedLength, 400#u16)
  -- RFC 9112 §6.1 recommends 501 for an unknown transfer coding.
  | .UnknownCoding => (.UnknownCoding, 501#u16)
  -- RFC 9112 §§7.1, 7.2. Reject parameters on these codings with 400.
  | .ChunkedParams | .CompressionParams => (.CodingParameters, 400#u16)
  -- RFC 9112 §§2.2, 7.1, 8. Choose 400 for broken chunk syntax.
  | .BadChunked => (.BrokenChunked, 400#u16)
  -- RFC 9112 §§2.2, 3. Choose 400, including for an invalid request line.
  | .BadRequestLine | .Malformed => (.Malformed, 400#u16)
  -- RFC 9110 §15.6.6. Choose 505 for an unsupported major version.
  | .VersionNotSupported => (.UnsupportedVersion, 505#u16)
  -- RFC 9110 §15.5.14. Choose 413 for content beyond the configured limit.
  | .ContentTooLarge => (.ContentTooLarge, 413#u16)

/-- Exactly one report, with the exchange number and the reason and
status of the automatic response, or no report at all. -/
def Reports (s next : Engine) (answer : Result (Option RequestError)) : Prop :=
  ∃ es, Pushed s.user next.user es ∧
    ((answer = ok none ∧ refusals es = []) ∨
      ∃ err, answer = ok (some err) ∧
        refusals es = [(s.rules.next_number, (reply err).2, (reply err).1)])

/-- At each move, including the first one after the program makes room,
the head has its turn if no transport failure or autonomous action takes
priority. A parked head must first be pulled. A new request needs a
free exchange. A head already started can finish at stream end. -/
structure HeadDue (s : Engine) : Prop where
  live : s.connection.live = true
  transport : s.below ≠ .Failed
  priority : rules.Http1.own_work aR aM cB hH kK cC s = ok none
  head : s.read = .Head
  pulled : s.parked = 0#usize
  events : s.user.len.val + max 6 (s.rules.pending.val + 2) ≤ USER.val
  writes : s.wire.len.val + 2 ≤ WIRE.val
  input :
    (∃ held n, s.segment = some held ∧
      fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok n ∧
      (held.at < n ∨ s.reading.again = true) ∧
      (s.reading.started = true ∨ s.rules.pending < PENDING)) ∨
    (s.segment = none ∧ (∃ ending, s.below = .Ended ending) ∧
      s.reading.settled = false ∧ s.reading.started = true)

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Whenever a head is due the move makes progress and runs the reader.
Check the report directly against the input, without a readability test. -/
def Rule (s next : Engine) : Prop :=
  s.server = true → Reports s next (decision aR aM cB hH kK cC s) ∧
    (HeadDue aR aM cB hH kK cC s →
      calls.advance s = ok (true, next) ∧
      rules.Http1.read_message aR aM cB hH kK cC s = ok (true, next) ∧
      Reports s next (inspect aR s))

/-- Each returned call accounts for its complete addition to the FIFO.
Every elementary move of a step or a transport delivery is checked,
including the quiet last move. The event port removes the oldest item. -/
def Accounted (s : Engine) (action : Call B H) (next : Engine) : Prop :=
  match action with
  | .step t did =>
    Turn calls (Rule aR aM cB hH kK cC calls) {s with now := max s.now t.micros} did next
  | .below t ev =>
    ∃ fed did, rules.Http1.receive_stream aR aM cB hH kK cC
        {s with now := max s.now t.micros} ev = ok fed ∧ fed.user = s.user ∧
      Turn calls (Rule aR aM cB hH kK cC calls) fed did next
  | .above .. => Reports s next (ok none)
  | .giveAbove out => fictionet_core.queue.Queue.pop s.user = ok (out, next.user)
  | _ => next.user = s.user

/-- Start empty. Every prefix reached by the public calls accounts for
the reports, whether the program drains immediately or lets them wait.
The pull law applies also to an isolated queue with a report at its front. -/
def RejectedHeads (diagnose : RequestError → Result fictionet_engine_http1.Error)
    (statusFor : fictionet_engine_http1.Error → Result U16) : Prop :=
  (∀ err, diagnose err = ok (reply err).1 ∧ statusFor (reply err).1 = ok (reply err).2) ∧
  (∀ opened cfg server knowledge clock s,
    calls.new opened cfg server knowledge clock = ok (some s) → s.user.len.val = 0) ∧
  (∀ cfg opened turns s, Run calls cfg opened turns s →
    ∀ action next, Returned calls s action next → Accounted aR aM cB hH kK cC calls s action next) ∧
  (∀ s q n status reason,
    fictionet_core.queue.Queue.pop s.user = ok (some (.RequestRejected n status reason), q) →
    ∃ next, calls.giveAbove s = ok (some (.RequestRejected n status reason), next) ∧ next.user = q)

end Http1Reports
