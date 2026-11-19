import Http1EngineSpec
import Machine

/-!
# The HTTP/1.1 machine

One HTTP/1.1 connection as core's two-way machine (`Machines.Spec`), built
with `Spec.ofTransitions`. Below it is the shared byte-stream service
(`ByteStream.Service.Event`, `Command`); above it the application's commands
and events.

The protocol content is the engine spec's: every change to the connection is
a `HttpSpec.Move`, every input read from the stream is one the codec offers
(`HttpSpec.Interface.Offered`) for the octets taken so far, and every write is
the octets the encoder gives for the transport output the move queued
(`Written`, which is `HttpSpec.Interface.Encodes` with the octets kept).

Around that is the shell: the two bounded queues as the stream and the
application see them, the one held segment, and the order of a step. Its
reservations (`Room`, `ReadRoom`, `CommandRoom`) are the engine's choices of
when to pull (RFC 9112 9.5 permits flow control); they decide `roomBelow`,
`roomAbove` and `wake`, which a neighbor reads, so they are stated here.

A step, as `Spec.ofTransitions` runs it:

* from below: for each stream event, with room, the clock moves to the
  caller's time, the event is kept (`Take`), and the engine does everything
  that is enabled with room (`Settles`);
* from above: for each command, with room, the clock moves and the command is
  carried out or refused (`Commands`);
* then the tick: the clock moves and the engine settles. The step answers that
  it did something when it took an input or the settle did something.

Two points where the machine is not the engine spec's `Transition` as written,
both recorded on the full-stack ledger:

* The clock. `HttpSpec.tick` moves the clock and ends the wait for 100 in one
  move. The engine moves its clock at the start of a step (`timed`) and ends
  the wait by a rule with room (`Work.tick`, the move `.tick 0`), so a command
  of the same step is carried out between the two.
* `Refused`. A command the engine pulled and did not carry out is answered by
  an event (`Up.refused`); the engine spec returns the call instead
  (`Submission.invalid`, `Submission.closed`).
-/

namespace Http1Machine

open Machines Aeneas.Std
open HttpSpec HttpSpec.Interface

set_option autoImplicit false

abbrev Octets := Http1Spec.Bytes
abbrev StreamEvent := HttpSpec.ByteStream.Event
abbrev StreamCommand := HttpSpec.ByteStream.Command
abbrev Span := HttpSpec.ByteStream.Range

/-! ## Items -/

/-- Why a command the engine pulled was not carried out. -/
inductive Refusal where
  | invalid
  | closed
  deriving DecidableEq, Repr

/-- What the application gets. A head is not in its event: the application
reads the current head through the engine. -/
inductive Up where
  | requestHead (number : Nat)
  | responseHead (number status effective : Nat)
  | interim (number status effective : Nat)
  | content (number : Nat) (span : Span)
  | endMessage (number trailers : Nat)
  | error (number : Nat) (reason : HttpSpec.Error)
  | bodyMayProceed (number : Nat)
  | stoppedBody (number : Nat)
  | handedOff (number : Nat) (tunnel : Bool)
  | recovery (first «until» : Nat) (wasPipelined failedPipeline explicitlyClosed : Bool)
  | repeatWithoutExpect (number : Nat)
  | closed
  | refused (why : Refusal)

/-- The event that shows an output of the engine spec to the application.
Surplus octets (`UserOut.extraData`) are not shown, so a move that queues them
is not one the machine makes. A recovery names the unanswered requests by the
range of their numbers. The number of a hand-over is not fixed here. -/
inductive Shows : UserOut → Up → Prop
  | requestHead (n : Nat) (r : Request) : Shows (.requestHead n r) (.requestHead n)
  | responseHead (n : Nat) (r : Response) (e : Nat) :
      Shows (.responseHead n r e) (.responseHead n r.status e)
  | interim (n : Nat) (r : Response) (e : Nat) : Shows (.interim n r e) (.interim n r.status e)
  | content (n : Nat) (span : Span) : Shows (.content n span.bytes) (.content n span)
  | endMessage (n : Nat) (trailers : List Field) :
      Shows (.endMessage n trailers) (.endMessage n trailers.length)
  | error (n : Nat) (reason : HttpSpec.Error) : Shows (.error n reason) (.error n reason)
  | bodyMayProceed (n : Nat) : Shows (.bodyMayProceed n) (.bodyMayProceed n)
  | stoppedBody (n : Nat) : Shows (.stoppedBody n) (.stoppedBody n)
  | upgraded (protocols : List Octets) (r : Request) (rd : ReadState) (wr : WriteState)
      (n : Nat) : Shows (.handedOff (.upgrade protocols r) rd wr) (.handedOff n false)
  | tunnel (r : Request) (rd : ReadState) (wr : WriteState) (n : Nat) :
      Shows (.handedOff (.tunnel r) rd wr) (.handedOff n true)
  | recovery (r : Recovery) (first «until» : Nat) :
      (∀ n, (first ≤ n ∧ n < «until») ↔ ∃ e ∈ r.unanswered, e.number = n) →
      Shows (.recovery r)
        (.recovery first «until» r.wasPipelined r.failedPipeline r.explicitlyClosed)
  | repeatWithoutExpect (n : Nat) (original : Request) :
      Shows (.repeatWithoutExpect n original) (.repeatWithoutExpect n)
  | closed : Shows .closed .closed

/-- The framing a command names for the body of its message. The codings
that stay on the content are in the head's fields. -/
inductive Framing where
  | none
  | tunnel
  | switched
  | chunked
  | untilClose
  | length (n : Nat)
  deriving DecidableEq, Repr

/-- The parts of a request command, before the encoder has read them. -/
structure RawRequest where
  method : Octets
  target : Octets
  version : Version
  fields : List Field
  kind : Framing
  wait : Bool
  targetUri : Octets
  toProxy : Bool
  serverWide : Bool
  rejectedHigher : Bool
  /-- Octets the buffer for the encoded head holds. -/
  room : Nat

/-- The parts of a response command. -/
structure RawResponse where
  version : Version
  status : Nat
  reason : Octets
  fields : List Field
  kind : Framing
  drain : Bool
  getLength : Option Nat
  acceptable : Octets
  needsDowngrade : Bool
  room : Nat

/-- What the application asks for. -/
inductive Cmd where
  | request (raw : RawRequest)
  | response (raw : RawResponse)
  | content (span : Span)
  | finish
  | finishWith (trailers : List Field) (room : Nat)
  | process (number : Nat)
  | processed (number : Nat)
  | close

/-- The buffer a command gives for the octets the encoder writes. -/
def Cmd.room : Cmd → Option Nat
  | .request raw => some raw.room
  | .response raw => some raw.room
  | .finishWith _ room => some room
  | _ => none

/-- One queued write, after the encoder: octets, counted against the octet
budget when they are content, or an end of writing. -/
inductive Entry where
  | octets (span : Span) (content : Bool)
  | finish
  | close

def Entry.bytes : Entry → Octets
  | .octets span _ => span.bytes
  | _ => []

/-- The content octets an entry holds. -/
def Entry.charge : Entry → Nat
  | .octets span true => span.bytes.length
  | _ => 0

def Entry.isContent : Entry → Bool
  | .octets _ true => true
  | _ => false

/-- The transport output an entry stands for when a move looks at the queue:
octets not yet given to the stream are what `cancelRequests` takes back, and
the two ends of writing stay. -/
def Entry.shadow : Entry → TransportOut
  | .octets span _ => .data span.bytes
  | .finish => .halfClose
  | .close => .close

def bytesOf (es : List Entry) : Octets := es.flatMap Entry.bytes

def contentOf (es : List Entry) : Octets := (es.filter Entry.isContent).flatMap Entry.bytes

/-- Entries that carry `bytes` and no content: a head or a trailer section. -/
def Plain (es : List Entry) (bytes : Octets) : Prop :=
  (∀ e ∈ es, ∃ span, e = .octets span false) ∧ bytesOf es = bytes

/-- Entries that carry the encoder's octets `out` for the content `data`: the
content is `data`, counted, and the rest is the coding around it. -/
def Carried (es : List Entry) (data out : Octets) : Prop :=
  (∀ e ∈ es, ∃ span c, e = .octets span c) ∧ bytesOf es = out ∧ contentOf es = data

/-! ## Configuration -/

/-- The engine's fixed capacities: exchanges, queued events, queued writes
beyond the one being given, content octets in each queue, the most octets of
one content command, and the largest range and backing buffer agreed with the
stream. The conditions are those of a configuration the engine accepts. -/
structure Limits where
  pending : Nat
  user : Nat
  wire : Nat
  userOctets : Nat
  wireOctets : Nat
  piece : Nat
  segment : Nat
  backing : Nat
  pendingRoom : 1 ≤ pending
  userRoom : pending + 5 ≤ user
  wireRoom : 6 ≤ wire
  userOctetsRoom : 1 ≤ userOctets
  pieceRoom : 1 ≤ piece
  pieceFits : piece ≤ wireOctets
  segmentRoom : 1 ≤ segment

/-- What a connection is set up with. `sf` holds the sender facts of the
messages the engine writes on its own (100 and error responses). `reads` and
`answers` say which request or response, framed how, the parts of a command
stand for, and `protocols` the list an Upgrade value names; the codec fixes
all three. -/
structure Setup (ε : Type) where
  cfg : Config
  facts : ApplicationFacts
  sf : SendFacts
  dcfg : Http1Spec.Interface.DecoderConfig
  dec : Http1Spec.Interface.Decoder
  enc : Http1Spec.Interface.Encoder ε
  lim : Limits
  server : Bool
  recovery : Option Recovery
  reads : RawRequest → Request → BodyKind → Prop
  answers : RawResponse → Response → BodyKind → Prop
  protocols : Octets → List Octets

/-! ## State -/

/-- The segment the engine holds, and how many of its octets the reader has
taken. -/
structure Held where
  span : Span
  read : Nat

def Held.unread (h : Held) : Octets := h.span.bytes.drop h.read

/-- How the stream below has ended, as the engine was told. -/
inductive Below where
  | «open»
  | ended (why : HttpSpec.ByteStream.ReceiveEnd)
  | failed

/-- Where the reader is: the lower layer's position in the octets it has
taken (`Interface.Wire`), the held segment, the end of the stream and whether
it was acted on, whether the taken octets are owed one more look, whether a
message is being read, and content the codec reported that the application
queue had no room for. -/
structure Reader where
  wire : Wire := ⟨[], .open, none, []⟩
  held : Option Held := none
  below : Below := .open
  settled : Bool := false
  again : Bool := false
  started : Bool := false
  carry : Octets := []

/-- The machine's state. `setup` is what the connection was set up with; no
step changes it. `core` is the engine spec's state with its two queues left
empty: the queues are `ups` and `downs`, in the form the application and the
stream are given them. `writing` is the encoder's state in the message being
written. -/
structure Conn (ε : Type) where
  setup : Setup ε
  core : State
  writing : Option ε := none
  ups : List Up := []
  downs : List Entry := []
  reader : Reader := {}
  trace : Trace StreamEvent Up Cmd StreamCommand := ⟨[], [], [], []⟩

variable {ε : Type}

/-- The engine spec's state a move starts from. -/
def Conn.http (a : Conn ε) : State :=
  { a.core with user := [], transport := a.downs.map Entry.shadow }

def Up.octets : Up → Nat
  | .content _ span => span.bytes.length
  | _ => 0

/-- Events whose head or trailer fields the application reads through the
engine. -/
def Up.parks : Up → Bool
  | .requestHead _ | .responseHead _ _ _ | .interim _ _ _ => true
  | .endMessage _ trailers => trailers != 0
  | _ => false

def userOctets (a : Conn ε) : Nat := (a.ups.map Up.octets).sum

def wireOctets (a : Conn ε) : Nat := (a.downs.map Entry.charge).sum

/-- Queued events whose head the reader is keeping for the application. -/
def parked (a : Conn ε) : Nat := (a.ups.filter Up.parks).length

/-- Queued writes beyond the one being given to the stream. -/
def wireLen (a : Conn ε) : Nat := a.downs.length - 1

/-- The machine holds no more than it was set up for. -/
def Fits (P : Setup ε) (a : Conn ε) : Prop :=
  a.ups.length ≤ P.lim.user ∧ wireLen a ≤ P.lim.wire ∧
    userOctets a ≤ P.lim.userOctets ∧ wireOctets a ≤ P.lim.wireOctets ∧
    a.core.pending.length ≤ P.lim.pending

/-- Free places: `user` in the application queue and `wire` in the write
queue. -/
def Room (P : Setup ε) (a : Conn ε) (user wire : Nat) : Prop :=
  a.ups.length + user ≤ P.lim.user ∧ wireLen a + wire ≤ P.lim.wire

/-- Room for a command: the events and writes of any rule and of the response
a read can cause, one content piece, and on a client that could start a
request a free exchange. -/
def CommandRoom (P : Setup ε) (a : Conn ε) : Prop :=
  Room P a 3 6 ∧ wireOctets a + P.lim.piece ≤ P.lim.wireOctets ∧
    ¬ (P.lim.pending ≤ a.core.pending.length ∧ a.core.server = false ∧ a.core.write = .ready)

/-- Whether a step takes the next command: with room while the connection is
HTTP, and afterwards whenever its refusal has a place. -/
def TakesCommand (P : Setup ε) (a : Conn ε) : Prop :=
  (a.core.live = true → CommandRoom P a) ∧ (a.core.live = false → Room P a 1 0)

/-- Whether a step takes the next stream event: the segment slot is free and
the connection was not handed over. -/
def RoomBelow (a : Conn ε) : Prop := a.core.handoff = none ∧ a.reader.held = none

/-! ## Moves of the engine spec, on the shell -/

/-- The octets written for the transport outputs a move queued: `Encodes`
with the entries. A head is encoded in the context the state gives; content
and the end of a body in the message's encoder state; the two ends of writing
are entries of their own. -/
inductive Written (P : Setup ε) (sf : SendFacts) (s : State) (wait : Bool) :
    Option ε → List TransportOut → List Entry → Option ε → Prop
  | nil (w : Option ε) : Written P sf s wait w [] [] w
  | request {r : Request} {kind : BodyKind} {ctx : Http1Spec.ClientSendCtx} {h : Octets}
      {w w' : Option ε} {outs : List TransportOut} {es rest : List Entry} :
      r.content = [] → r.trailers = [] → RequestCtxOk P.cfg sf s wait ctx →
      P.enc.request ctx r kind = some (h, w) → Plain es h →
      Written P sf s wait w outs rest w' →
      Written P sf s wait none (.writeRequest r kind :: outs) (es ++ rest) w'
  | response {e : Exchange} {others : List Exchange} {r : Response} {kind : BodyKind}
      {ctx : Http1Spec.ServerSendCtx} {h : Octets} {w w' : Option ε}
      {outs : List TransportOut} {es rest : List Entry} :
      s.pending = e :: others → r.content = [] → r.trailers = [] →
      ResponseCtxOk P.cfg P.facts sf s e ctx →
      P.enc.response ctx r kind (ResponseCloses e r kind) = some (h, w) → Plain es h →
      Written P sf s wait w outs rest w' →
      Written P sf s wait none (.writeResponse r kind :: outs) (es ++ rest) w'
  | data {st st' : ε} {data out : Octets} {w' : Option ε} {outs : List TransportOut}
      {es rest : List Entry} :
      P.enc.content st data = some (out, st') → Carried es data out →
      Written P sf s wait (some st') outs rest w' →
      Written P sf s wait (some st) (.data data :: outs) (es ++ rest) w'
  | finish {st : ε} {trailers : List Field} {out : Octets} {w' : Option ε}
      {outs : List TransportOut} {es rest : List Entry} :
      P.enc.finish st trailers = some out → Plain es out →
      Written P sf s wait none outs rest w' →
      Written P sf s wait (some st) (.finish trailers :: outs) (es ++ rest) w'
  | halfClose {w w' : Option ε} {outs : List TransportOut} {rest : List Entry} :
      Written P sf s wait none outs rest w' →
      Written P sf s wait w (.halfClose :: outs) (.finish :: rest) w'
  | close {w w' : Option ε} {outs : List TransportOut} {rest : List Entry} :
      Written P sf s wait none outs rest w' →
      Written P sf s wait w (.close :: outs) (.close :: rest) w'

/-- The shell follows the engine spec's state from `a.http` to `t`: the
application outputs `t` holds are queued as the events that show them; the
writes left in the queue stay (`kept`), and the ones queued (`NewWrites`)
follow as the entries `es` the encoder gives for them. -/
def Follows (P : Setup ε) (sf : SendFacts) (a : Conn ε) (wait : Bool) (t : State)
    (es : List Entry) (a' : Conn ε) : Prop :=
  ∃ us kept outs w',
    List.Forall₂ Shows t.user us ∧
    NewWrites a.http t outs ∧ t.transport = kept.map Entry.shadow ++ outs ∧
    kept.Sublist a.downs ∧
    Written P sf a.http wait a.writing outs es w' ∧
    a' = { a with
      core := { t with user := [], transport := [] }
      writing := w'
      ups := a.ups ++ us
      downs := kept ++ es }

/-- The shell makes one move of the engine spec on input `i`: the connection
is HTTP, and the shell follows the move. -/
def AppliesWith (P : Setup ε) (sf : SendFacts) (a : Conn ε) (i : Input) (es : List Entry)
    (a' : Conn ε) : Prop :=
  ∃ t, a.core.live = true ∧ Move P.cfg P.facts a.http i t ∧
    Follows P sf a (commandWait i) t es a'

/-- The lower layer gives the input the codec offers next for the octets
taken so far, and the shell makes its move. -/
def Lowers (P : Setup ε) (a : Conn ε) (i : Input) (a' : Conn ε) : Prop :=
  Offered P.dcfg P.dec a.http a.reader.wire i ∧ ∃ es a₁, AppliesWith P P.sf a i es a₁ ∧
    a' = { a₁ with reader := { a₁.reader with wire := { a.reader.wire with
      side := a.reader.wire.sideIn a.http
      taken := a.reader.wire.taken ++ [i] } } }

/-! ## Reading -/

/-- The reader takes `d` into the octets the codec has read. -/
def arrive (a : Conn ε) (d : Octets) : Conn ε :=
  { a with reader := { a.reader with wire := { a.reader.wire with
    input := a.reader.wire.input ++ d } } }

/-- `n` more octets of the held segment are read. -/
def consumed (a : Conn ε) (n : Nat) : Conn ε :=
  { a with reader := { a.reader with
    held := a.reader.held.map (fun h => { h with read := h.read + n }) } }

/-- The held segment goes back. -/
def released (a : Conn ε) : Conn ε :=
  { a with reader := { a.reader with held := none, again := false, carry := [] } }

/-- The reader acts on the end of the stream. -/
def ended (a : Conn ε) (why : HttpSpec.ByteStream.ReceiveEnd) : Conn ε :=
  { a with reader := { a.reader with
    settled := true
    started := false
    wire := { a.reader.wire with conn := HttpSpec.ByteStream.connectionEnd why } } }

/-- At most one input from the lower layer. -/
def UpTo (P : Setup ε) (a a' : Conn ε) : Prop := a' = a ∨ ∃ i, Lowers P a i a'

/-- What one look at the taken octets reports: nothing; an input that is not
content; or content `c`, of which the cut that fits is given to the
application now and the rest is kept (`carry`). The flag says whether
anything was reported. -/
inductive Reported (P : Setup ε) : Conn ε → Bool → Conn ε → Prop
  | nothing (a : Conn ε) : Reported P a false a
  | input {a a' : Conn ε} {i : Input} : (∀ c, i ≠ .content c) → Lowers P a i a' →
      Reported P a true a'
  | kept {a : Conn ε} {c : Octets} : c ≠ [] →
      Offered P.dcfg P.dec a.http a.reader.wire (.content c) →
      Reported P a true { a with reader := { a.reader with carry := c } }
  | content {a a₁ : Conn ε} {c cut : Octets} : cut ≠ [] → cut <+: c →
      Offered P.dcfg P.dec a.http a.reader.wire (.content c) →
      Lowers P a (.content cut) a₁ →
      Reported P a true { a₁ with reader := { a₁.reader with carry := c.drop cut.length } }

/-- The message's report ended at a boundary with every input given; the next
message starts at the octets after it (`Fed.next`). -/
def Nexts (P : Setup ε) (a a' : Conn ε) : Prop :=
  ∃ side rest, a.reader.wire.side = some side ∧ a.reader.wire.taken ≠ [] ∧
    (P.dec.read P.dcfg side a.reader.wire.input a.reader.wire.conn).stop = some (.next rest) ∧
    CodecFeeds P.dcfg P.dec a.core.server a.reader.wire.side a.reader.wire.input
      a.reader.wire.conn a.reader.wire.taken ∧
    a' = { a with reader := { a.reader with wire := { a.reader.wire with
      input := rest, taken := [] } } }

/-- One piece of reading.

* `release`: the held segment goes back once no queued event is a range of it
  and no head is waiting to be read, when the reader is done with it: reading
  is over, or every octet was taken and (unless the octets are only dropped)
  no look is owed.
* `eof`: the end of the stream, with nothing left to read before it (a paused
  connection leaves its octets to the next owner): the codec settles the
  message it was in, then the rule for the end.
* `carry`: a cut of the content kept earlier goes to the application.
* `discard`: after the closure barrier the held octets are read and dropped.
* `extra`: a client with no request outstanding looks at the octets and
  closes; they are not taken.
* `step`: the reader takes some of the held octets, the codec reports at most
  one thing, and a message that ended gives way to the next. In a body it
  runs only once the content kept earlier was given (`carry`). A step does
  something: it takes an octet, reports, or ends a message. -/
inductive Reads (P : Setup ε) : Conn ε → Conn ε → Prop
  | release {a : Conn ε} {h : Held} : a.reader.held = some h → userOctets a = 0 →
      parked a = 0 →
      (a.core.read = .ended ∨ (h.span.bytes.length ≤ h.read ∧
        (a.core.read = .discard ∨ a.reader.again = false))) →
      Reads P a (released a)
  | eof {a a₁ a' : Conn ε} {why : HttpSpec.ByteStream.ReceiveEnd} :
      a.reader.below = .ended why → a.reader.settled = false →
      (a.core.read = .paused ∨ a.reader.held = none) →
      UpTo P (ended a why) a₁ → UpTo P a₁ a' → Reads P a a'
  | carry {a a₁ : Conn ε} {rd : Receiving} {cut : Octets} : a.core.read = .body rd →
      cut ≠ [] → cut <+: a.reader.carry → Lowers P a (.content cut) a₁ →
      Reads P a { a₁ with reader := { a₁.reader with
        carry := a.reader.carry.drop cut.length } }
  | discard {a a₁ : Conn ε} {h : Held} : a.core.read = .discard → a.reader.held = some h →
      h.unread ≠ [] →
      Lowers P (consumed (arrive a h.unread) h.unread.length) (.content h.unread) a₁ →
      Reads P a { a₁ with reader := { a₁.reader with again := false, carry := [] } }
  | extra {a a' : Conn ε} {h : Held} {d : Octets} : a.core.server = false →
      a.core.pending = [] → a.reader.started = false → a.reader.held = some h →
      d ≠ [] → d <+: h.unread → Lowers P (arrive a d) (.extra d) a' → Reads P a a'
  | step {a a₁ a₂ : Conn ε} {h : Held} {d : Octets} {said again started : Bool} :
      (a.core.read = .head ∨ ∃ rd, a.core.read = .body rd) →
      (∀ rd, a.core.read = .body rd → a.reader.carry = []) → a.reader.held = some h →
      d <+: h.unread → Reported P (consumed (arrive a d) d.length) said a₁ →
      (a₂ = a₁ ∨ Nexts P a₁ a₂) → (again = true → said = true) →
      (d = [] → said = false → Nexts P a₁ a₂) →
      Reads P a { a₂ with reader := { a₂.reader with again := again, started := started } }

/-! ## What is enabled -/

/-- The held segment can go back whether or not it was read to its end. -/
def Releasable (a : Conn ε) : Prop :=
  a.reader.held ≠ none ∧ userOctets a = 0 ∧ parked a = 0

/-- The stream ended and its end has not been acted on. -/
def EndReady (a : Conn ε) : Prop :=
  (∃ why, a.reader.below = .ended why) ∧ a.reader.settled = false

/-- Room for everything one input from the codec or the end of the stream can
queue, and no head the application has yet to read. -/
def ReadRoom (P : Setup ε) (a : Conn ε) : Prop :=
  parked a = 0 ∧ Room P a (max 6 (a.core.pending.length + 2)) 2

/-- Whether reading a message does something. With no segment: the end of the
stream. With a segment that has octets to take or a look owed: unless a server
would start a request with every exchange in use, or the application queue
has no octet room for content (RFC 9112 9.5). With a segment read to its end:
when it can go back. -/
def MessageReady (P : Setup ε) (a : Conn ε) : Prop :=
  match a.reader.held with
  | none => EndReady a
  | some h =>
    ((h.read < h.span.bytes.length ∨ a.reader.again = true) →
      ¬ (a.reader.started = false ∧ a.core.server = true ∧
        P.lim.pending ≤ a.core.pending.length) ∧
      ¬ (∃ rd, a.core.read = .body rd ∧ rd.discardContent = false ∧
        P.lim.userOctets ≤ userOctets a)) ∧
    (¬ (h.read < h.span.bytes.length ∨ a.reader.again = true) →
      userOctets a = 0 ∧ parked a = 0)

/-- Whether reading does something. -/
def Readable (P : Setup ε) (a : Conn ε) : Prop :=
  ReadRoom P a ∧
  match a.core.read with
  | .ended => Releasable a
  | .paused => EndReady a
  | .discard =>
    match a.reader.held with
    | some h => h.read < h.span.bytes.length ∨ Releasable a
    | none => EndReady a
  | .head => MessageReady P a
  | .body rd =>
    (a.reader.carry ≠ [] → rd.discardContent = true ∨ userOctets a < P.lim.userOctets) ∧
    (a.reader.carry = [] → MessageReady P a)

/-- The kinds of work the engine does with no new input. -/
inductive Work where
  /-- A connection that is no longer HTTP gives its segment back. -/
  | release
  /-- The stream failed (`Move.transportFailed`). -/
  | failed
  /-- The wait for 100 is over (RFC 9110 10.1.1). -/
  | tick
  /-- An error response, a 100, the server's closure, or the idle timeout. -/
  | drive
  | read
  deriving DecidableEq

/-- Room for the engine's own work on a live connection whose stream has not
failed. -/
def Own (P : Setup ε) (a : Conn ε) : Prop :=
  a.core.live = true ∧ a.reader.below ≠ .failed ∧ Room P a 3 4

/-- When a kind of work is enabled and has room. -/
def Guard (P : Setup ε) (a : Conn ε) : Work → Prop
  | .release => a.core.live = false ∧ a.core.handoff = none ∧ Releasable a
  | .failed => a.core.live = true ∧ a.reader.below = .failed ∧ Room P a 3 0
  | .tick => Own P a ∧ ∃ w d, a.core.write = .body w ∧ w.waiting = some d ∧ d ≤ a.core.now
  | .drive => Own P a ∧
      ((a.core.server = true ∧ a.core.write = .ready ∧
        ((∃ e rest, a.core.pending = e :: rest ∧
            (e.error.isSome = true ∨ e.continueDue = true)) ∨
          (a.core.pending = [] ∧ (a.core.peerEnded = true ∨ a.core.read = .discard)))) ∨
        (TimedOut P.cfg a.core ∧ a.core.write ≠ .ended ∧ MayCloseLocally a.core))
  | .read => a.core.live = true ∧ a.reader.below ≠ .failed ∧ Readable P a

/-- A step now does something with no new input. -/
def Enabled (P : Setup ε) (a : Conn ε) : Prop := ∃ w, Guard P a w

/-- What a kind of work does. -/
def Does (P : Setup ε) (a : Conn ε) : Work → Conn ε → Prop
  | .release, a' => a' = released a
  | .failed, a' => ∃ es a₁, AppliesWith P P.sf a .transportFailed es a₁ ∧
      a' = { a₁ with reader := { a₁.reader with settled := true } }
  | .tick, a' => ∃ es, AppliesWith P P.sf a (.tick 0) es a'
  | .drive, a' => ∃ es, AppliesWith P P.sf a .drive es a'
  | .read, a' => Reads P a a'

/-- One piece of enabled work, within the machine's capacity. -/
def Step (P : Setup ε) (a a' : Conn ε) : Prop :=
  ∃ w, Guard P a w ∧ Does P a w a' ∧ Fits P a'

inductive Run (P : Setup ε) : Conn ε → Conn ε → Prop
  | rest (a : Conn ε) : Run P a a
  | step {a a₁ a' : Conn ε} : Step P a a₁ → Run P a₁ a' → Run P a a'

/-- The engine does everything that is enabled with room, and stops when
nothing is. -/
def Settles (P : Setup ε) (a a' : Conn ε) : Prop := Run P a a' ∧ ¬ Enabled P a'

/-! ## The step -/

/-- The clock reaches the caller's time. It never goes back. -/
def timed (a : Conn ε) (now : U64) : Conn ε :=
  { a with core := { a.core with now := max a.core.now now.val } }

/-- The engine keeps what the stream gave. A range arrives only into the free
segment slot and within the agreed sizes; anything else fails the stream, as
does a failure of either direction. Notices about the stream's own writes and
disposal change nothing. -/
def Take (P : Setup ε) (a : Conn ε) : StreamEvent → Conn ε
  | .data span =>
    if a.reader.held.isNone = true ∧ span.bytes.length ≤ P.lim.segment ∧
        span.backing ≤ P.lim.backing then
      { a with reader := { a.reader with held := some ⟨span, 0⟩ } }
    else { a with reader := { a.reader with below := .failed } }
  | .ended why =>
    match a.reader.below with
    | .open => { a with reader := { a.reader with below := .ended why } }
    | _ => a
  | .readFailed _ | .writeFailed _ | .failed _ =>
    { a with reader := { a.reader with below := .failed } }
  | .writeFinished | .closed => a

/-- The command of the engine spec a machine command stands for, and the
sender facts its head is encoded with: the connection's, with what the
command says of this message. Content is one piece of at least one octet and
at most the configured size. -/
inductive Asks (P : Setup ε) : Cmd → SendFacts → Command → Prop
  | request {raw : RawRequest} {r : Request} {kind : BodyKind} : P.reads raw r kind →
      Asks P (.request raw)
        { P.sf with toProxy := raw.toProxy, serverRejectedHigherVersion := raw.rejectedHigher }
        (.request r kind raw.wait)
  | response {raw : RawResponse} {r : Response} {kind : BodyKind} : P.answers raw r kind →
      Asks P (.response raw)
        { P.sf with
          getLength := fun _ => raw.getLength
          upgradeAcceptable := P.protocols raw.acceptable
          clientNeedsDowngrade := fun _ => raw.needsDowngrade }
        (.response r kind raw.drain)
  | content (span : Span) : 0 < span.bytes.length → span.bytes.length ≤ P.lim.piece →
      Asks P (.content span) P.sf (.content span.bytes)
  | finish : Asks P .finish P.sf (.finish [])
  | finishWith (trailers : List Field) (room : Nat) :
      Asks P (.finishWith trailers room) P.sf (.finish trailers)
  | process (n : Nat) : Asks P (.process n) P.sf (.process n)
  | processed (n : Nat) : Asks P (.processed n) P.sf (.processed n)
  | close : Asks P .close P.sf .close

/-- The octets written for a command fit the buffer it gave. -/
def HeadFits (c : Cmd) (es : List Entry) : Prop :=
  ∀ n, c.room = some n → (bytesOf es).length ≤ n

/-- A command the engine pulled. After the connection stopped being HTTP it is
refused as closed. Otherwise it is carried out as a move of the engine spec;
it may be refused as invalid only when no move for it fits the machine and
the buffer the command gave. A refusal queues its event and changes nothing
else. -/
def Commands (P : Setup ε) (b : Conn ε) (c : Cmd) (a' : Conn ε) : Prop :=
  Fits P a' ∧
  ((b.core.live = false ∧ a' = { b with ups := b.ups ++ [.refused .closed] }) ∨
   (∃ sf i es, Asks P c sf i ∧ AppliesWith P sf b (.app i) es a') ∨
   (b.core.live = true ∧
    (¬ ∃ sf i es a₁, Asks P c sf i ∧ AppliesWith P sf b (.app i) es a₁ ∧ HeadFits c es ∧
      Fits P a₁) ∧
    a' = { b with ups := b.ups ++ [.refused .invalid] }))

/-- The inputs of a step, each with the caller's time. -/
inductive In where
  | below (now : U64) (x : StreamEvent)
  | above (now : U64) (c : Cmd)

/-- One input taken: a stream event is kept and the engine settles; a command
is carried out or refused. -/
def Moves (P : Setup ε) (a : Conn ε) : In → List Unit → Conn ε → Prop
  | .below now x, _, a' => ∃ a₁, Settles P (Take P (timed a now) x) a₁ ∧
      a' = { a₁ with trace := { a₁.trace with below := a₁.trace.below ++ [x] } }
  | .above now c, _, a' => ∃ a₁, Commands P (timed a now) c a₁ ∧
      a' = { a₁ with trace := { a₁.trace with above := a₁.trace.above ++ [c] } }

/-- The end of a step: the clock moves and the engine settles. The flag says
whether it did anything. -/
def Tick (P : Setup ε) (a : Conn ε) (now : U64) (did : Bool) (a' : Conn ε) : Prop :=
  (did = true ∧ Enabled P (timed a now) ∧ Settles P (timed a now) a') ∨
  (did = false ∧ ¬ Enabled P (timed a now) ∧ a' = timed a now)

/-! ## Wake -/

/-- A deadline as a moment of the caller's clock; one past its last value
never comes. -/
def clockOf (d : Nat) : Option U64 :=
  if d < 2 ^ 64 then some ⟨BitVec.ofNat 64 d⟩ else none

/-- The end of the wait for 100. -/
def waitClock (a : Conn ε) : Option U64 :=
  match a.core.write with
  | .body w => w.waiting.bind clockOf
  | _ => none

/-- The idle timeout, while the connection still writes and may close by a
local choice. -/
noncomputable def idleClock (P : Setup ε) (a : Conn ε) : Option U64 := by
  classical
  exact if a.core.write = .ended ∨ ¬ MayCloseLocally a.core then none
    else P.cfg.idleTimeout.bind (fun d => clockOf (a.core.lastActivity + d))

/-- The earliest moment at which a step does something with no new input: the
first moment there is when work is enabled now; otherwise the end of the wait
for 100 or the idle timeout, when the rule they enable has room. -/
noncomputable def wake (P : Setup ε) (a : Conn ε) : Option U64 := by
  classical
  exact if Enabled P a then some 0#u64
    else if a.core.live = true ∧ Room P a 3 4 then earliest (waitClock a) (idleClock P a)
    else none

/-! ## Outlets -/

/-- A pull of the application's events, oldest first. -/
def upOut : Outlet (Conn ε) Up where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure a := a.ups.length
  give a o a' := o = a.ups.head? ∧
    a' = { a with ups := a.ups.drop 1, trace := { a.trace with up := a.trace.up ++ o.toList } }
  holds a := a.ups ≠ []
  some_lt := by
    rintro a _ x ⟨h, rfl⟩
    cases q : a.ups with
    | nil => simp [q] at h
    | cons y ys => simp
  some_holds := by
    rintro a _ x ⟨h, -⟩
    cases q : a.ups with
    | nil => simp [q] at h
    | cons y ys => simp
  none_same := by
    rintro ⟨setup, core, writing, ups, downs, reader, tr⟩ _ ⟨h, rfl⟩
    cases ups with
    | nil => simp
    | cons y ys => simp at h

/-- What a pull of the writes gives, and the queue it leaves. Octets go one
range at a time, cut to the agreed segment size; the ends of writing follow
the octets before them. -/
def giveDown (segment : Nat) : List Entry → Option StreamCommand × List Entry
  | [] => (none, [])
  | .octets span content :: rest =>
    if span.bytes.length ≤ segment then (some (.write span), rest)
    else (some (.write ⟨span.bytes.take segment, span.backing⟩),
      .octets ⟨span.bytes.drop segment, span.backing⟩ content :: rest)
  | .finish :: rest => (some .finishWrite, rest)
  | .close :: rest => (some .close, rest)

/-- Octets and entries still to give. -/
def downSize (es : List Entry) : Nat := (es.map (fun e => e.bytes.length + 1)).sum

theorem giveDown_lt {segment : Nat} (pos : 1 ≤ segment) {es rest : List Entry}
    {x : StreamCommand} (h : giveDown segment es = (some x, rest)) :
    downSize rest < downSize es := by
  cases es with
  | nil => simp [giveDown] at h
  | cons e tail =>
    cases e with
    | octets span content =>
      simp only [giveDown] at h
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj h
        simp [downSize]
      · rename_i long
        obtain ⟨-, rfl⟩ := Prod.mk.inj h
        simp only [downSize, List.map_cons, List.sum_cons, Entry.bytes, List.length_drop]
        omega
    | finish =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      simp [downSize]
    | close =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      simp [downSize]

theorem giveDown_none {segment : Nat} {es rest : List Entry}
    (h : giveDown segment es = (none, rest)) : es = [] ∧ rest = [] := by
  cases es with
  | nil => exact ⟨rfl, (Prod.mk.inj h).2.symm⟩
  | cons e tail =>
    cases e with
    | octets span content =>
      simp only [giveDown] at h
      split at h <;> simp at h
    | finish => simp [giveDown] at h
    | close => simp [giveDown] at h

/-- A pull of the writes for the stream. -/
def downOut : Outlet (Conn ε) StreamCommand where
  K := Nat
  rank := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure a := downSize a.downs
  give a o a' := o = (giveDown a.setup.lim.segment a.downs).1 ∧
    a' = { a with
      downs := (giveDown a.setup.lim.segment a.downs).2
      trace := { a.trace with down := a.trace.down ++ o.toList } }
  holds a := a.downs ≠ []
  some_lt := by
    rintro a _ x ⟨h, rfl⟩
    exact giveDown_lt a.setup.lim.segmentRoom (Prod.ext h.symm rfl)
  some_holds := by
    rintro a _ x ⟨h, -⟩ empty
    rw [empty] at h
    simp [giveDown] at h
  none_same := by
    rintro ⟨setup, core, writing, ups, downs, reader, tr⟩ _ ⟨h, rfl⟩
    obtain ⟨e₁, e₂⟩ :=
      giveDown_none (Prod.ext h.symm rfl : giveDown setup.lim.segment downs = (none, _))
    subst e₁
    simp [giveDown]

/-! ## The machine -/

/-- A connection just established (RFC 9112 9.1). -/
def start (P : Setup ε) : Conn ε := { setup := P, core := initial P.server P.recovery }

/-- What the machine promises of each event it gives the application:
content is within the octet budget of the application queue. -/
def Up.Promised (P : Setup ε) : Up → Prop
  | .content _ span => span.bytes.length ≤ P.lim.userOctets
  | _ => True

/-- What the machine promises of each command it gives the stream: a write is
within the agreed segment size, and the machine never aborts. -/
def Promised (P : Setup ε) : StreamCommand → Prop
  | .write span => span.bytes.length ≤ P.lim.segment
  | .abort => False
  | _ => True

/-- Every reachable state has the setup it started with, is within the
machine's capacity, and has given only what was promised. -/
def Inv (P : Setup ε) (a : Conn ε) : Prop :=
  a.setup = P ∧ Fits P a ∧ (∀ u ∈ a.trace.up, u.Promised P) ∧
    (∀ d ∈ a.trace.down, Promised P d)

/-- The HTTP/1.1 machine set up with `P`. Each step, room and wake reads the
setup from the state, which starts as `P` and never changes, so one relation
to a translated engine serves every setup. A handed-over connection takes
nothing more from the stream, for good (`spent`); its queued events stay
drainable. -/
noncomputable def spec (P : Setup ε) :
    Machines.Spec (Conn ε) StreamEvent Up Cmd StreamCommand :=
  Spec.ofTransitions (fun a => Moves a.setup a) In.below In.above (fun a => Tick a.setup a)
    (fun a => a = start P) (Inv P) RoomBelow (fun a => TakesCommand a.setup a)
    (fun a => wake a.setup a) (fun a => a.core.handoff ≠ none) upOut downOut
    (fun a => a.trace) (fun _ => True) (fun _ => True)
    (fun us => ∀ u ∈ us, u.Promised P) (fun ds => ∀ d ∈ ds, Promised P d)

end Http1Machine
