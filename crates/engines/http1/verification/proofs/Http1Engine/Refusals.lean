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

/-- Exactly one report, with the exchange number and the reason and
status of the automatic response, or no report at all. -/
def Reports (s next : Engine) (answer : Result (Option RequestError)) : Prop :=
  ∃ es, Pushed s.user next.user es ∧
    ((answer = ok none ∧ refusals es = []) ∨
      ∃ err reason status, answer = ok (some err) ∧ rules.error_for err = ok reason ∧
        rules.error_status reason = ok status ∧
        refusals es = [(s.rules.next_number, status, reason)])

def Rule (s next : Engine) : Prop :=
  s.server = true → Reports s next (decision aR aM cB hH kK cC s)

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Each returned call accounts for its complete addition to the FIFO.
Every elementary move of a step or a transport delivery is checked,
including the quiet last move. The event port removes the oldest item. -/
def Accounted (s : Engine) (action : Call B H) (next : Engine) : Prop :=
  match action with
  | .step t did =>
    Turn calls (Rule aR aM cB hH kK cC) {s with now := max s.now t} did next
  | .below t ev =>
    ∃ fed did, rules.Http1.receive_stream aR aM cB hH kK cC
        {s with now := max s.now t} ev = ok fed ∧ fed.user = s.user ∧
      Turn calls (Rule aR aM cB hH kK cC) fed did next
  | .above .. => Reports s next (ok none)
  | .giveAbove out => fictionet_core.queue.Queue.pop s.user = ok (out, next.user)
  | _ => next.user = s.user

/-- Start empty. Every prefix reached by the public calls accounts for
the reports, whether the program drains immediately or lets them wait.
The pull law applies also to an isolated queue with a report at its front. -/
def RejectedHeads : Prop :=
  (∀ opened cfg server knowledge clock s,
    calls.new opened cfg server knowledge clock = ok (some s) → s.user.len.val = 0) ∧
  (∀ cfg opened turns s, Run calls cfg opened turns s →
    ∀ action next, Returned calls s action next → Accounted aR aM cB hH kK cC calls s action next) ∧
  (∀ s q n status reason,
    fictionet_core.queue.Queue.pop s.user = ok (some (.RequestRejected n status reason), q) →
    ∃ next, calls.giveAbove s = ok (some (.RequestRejected n status reason), next) ∧ next.user = q)

end Http1Reports
