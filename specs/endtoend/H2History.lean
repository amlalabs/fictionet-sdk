import H2Model
import HttpHistory
import Http2EngineSpec.Progress

/-! # The HTTP/2 release target

One connected HTTP/2 client/server pair over the same link, IPv4, TCP,
owned byte stream and routed medium as the HTTP/1 control. Every lower-layer
call is the HTTP/1 history's call of the same name (`Call.lower`), so the
HTTP/1 TCP relation, FIFO transfers and edge history are reused unchanged.
Above the byte stream each socket runs one HTTP/2 endpoint: the engine
(`Http2Spec.Interface`), its frame reader and its two HPACK contexts. -/

namespace EndToEnd.Http2
open Composition
open Hpack (Ctx)
open Http2Spec.Interface

open Http (Side TcpCall)

/-- A call on one HTTP/2 endpoint (RFC 9113 §3.4, §4, §6; the engine's
`Interface.Engine` API):
* `read buffer result`: the reader's result on the octets it holds;
* `step input accepted`: one input other than `drainWire` and `drainEvent`,
  and whether the engine accepted it;
* `write out accepted`: `poll`, then the `drainWire` that removes what it gave;
* `event notice`: the next notice for the application, and when there is
  one, the `drainEvent` that removes it. The application consumes each
  notice by the call that hands it over, so a notice cannot be read twice
  or removed unread. -/
inductive H2Call where
  | read (buffer : Bytes) (result : Option (Input × Nat))
  | step (input : Input) (accepted : Bool)
  | write (out : Outgoing) (accepted : Bool)
  | event (notice : Option Notice)
  deriving DecidableEq

inductive Call where
  | ingress (frames : List Bytes)
  | network (e : NetworkSpec.VisibleEntry)
  | writeExternal (port : Nat) (bytes : Bytes)
  | link (side : Side) (input : LinkEngineSpec.Action) (output : Option LinkEngineSpec.Output)
  | receiveFrame (side : Side) (wire : Bytes)
  | ip (side : Side) (input : IpSpec.Message) (received : List IpSpec.Output) (sent : List IpSpec.Frame)
  | tcp (side : Side) (call : TcpCall)
  | stream (side : Side) (connection : Nat) (action : ByteStream.Service.Input)
      (result : ByteStream.Service.Output)
  | h2 (side : Side) (connection : Nat) (call : H2Call)

/-- The same call in the HTTP/1 history's alphabet, for every layer below
HTTP. -/
def Call.lower : Call → Option Http.Call
  | .ingress fs => some (.ingress fs)
  | .network e => some (.network e)
  | .writeExternal p b => some (.writeExternal p b)
  | .link s i o => some (.link s i o)
  | .receiveFrame s w => some (.receiveFrame s w)
  | .ip s i r t => some (.ip s i r t)
  | .tcp s c => some (.tcp s c)
  | .stream s n a r => some (.stream s n a r)
  | .h2 .. => none

structure Event where
  time : Nat
  call : Call

def Event.lower (e : Event) : Option Http.Event := e.call.lower.map (⟨e.time, ·⟩)

def lowered (h : List Event) : List Http.Event := h.filterMap Event.lower

/-- The persisted log: every raw frame the agent offers, and every request
head the server application consumes, with its connection and stream. -/
inductive Entry where
  | attempt (time : Nat) (frame : Bytes)
  | request (time connection stream : Nat) (fields : List Field)
  deriving DecidableEq

def capture (e : Event) : List Entry :=
  match e.call with
  | .ingress frames => frames.map (.attempt e.time)
  | .h2 .server id (.event (some ⟨.request n, some fs, _⟩)) => [.request e.time id n fs]
  | _ => []

def project {T : Type} (h : List Event) (f : Call → Option T) :=
  h.filterMap fun e => f e.call

def h2Obs (side : Side) (id : Nat) : Call → Option H2Call
  | .h2 ep n c => if ep = side ∧ n = id then some c else none
  | _ => none

/-! ## One HTTP/2 endpoint as the spec sees it -/

/-- RFC 9113 §3.4, §4.1, §4.2, §4.3, §5.4.1: the inputs only the frame reader
produces (`FrameInput`, `violationInput`, a rejected client magic). A received
frame, a frame size error or a connection decoding error reaches the engine
only as the result of a read of the socket's own octets. -/
def readerInput : Input → Bool
  | .receive .. | .frameSizeError .. | .decoderError _ => true
  | _ => false

/-- The spec state of an endpoint and its HPACK decoding and encoding
contexts (RFC 7541 §2.2, RFC 9113 §4.3), and the result of a read not yet
submitted: the input the reader made of the octets, and the decoding context
after the field block it decoded. -/
structure Socket where
  view : State
  dec : Ctx
  enc : Ctx
  held : Option (Input × Ctx) := none

/-- The spec state a configuration starts in. -/
def Socket.start (cfg : Config) (s : State) : Socket :=
  ⟨s, Ctx.initial Http2.defaultHeaderTableSize, Layers.encoderInitial cfg.encoderLimit, none⟩

/-- The read result a socket holds after a call, or none for a call the
binding between the reader and the engine forbids. A read starts only when
no result is held, and holds its input. The next step must submit exactly
that input, and releases it when accepted; a refusal keeps it. No write and
no notice comes between a read and its submission. An input only the reader
produces is never submitted without its read. -/
def heldNext (held : Option Input) : H2Call → Option (Option Input)
  | .read _ r => if held = none then some (r.map Prod.fst) else none
  | .step input accepted =>
    match held with
    | some p => if input = p then some (if accepted then none else held) else none
    | none => if readerInput input then none else some none
  | .write .. => if held = none then some none else none
  | .event none => some held
  | .event (some _) => if held = none then some none else none

/-- RFC 7541 §3.2, §4.2 and RFC 9113 §4.3: the decoding context after a step
moves only by the table size notices it queued, after the instructions of a
received field block when it decompressed one. -/
def DecodedAfter (cfg : Config) (s t : Socket) : Input → Prop
  | .receive f d => ∃ ctx, (ctx = s.dec ∨ ∃ fields,
      Hpack.Decodes cfg.hpack false s.dec (Layers.blockBytes s.view f) fields ctx) ∧
      t.dec = (newNotices s.view t.view (.receive f d)).foldl Layers.decoderAfter ctx
  | input => t.dec = (newNotices s.view t.view input).foldl Layers.decoderAfter s.dec

/-- RFC 9113 §3.4, §4.1, §4.2, §4.3, §6 and RFC 7541 §3.2, §4.2: one call on an
endpoint as the engine's obligations state it. A read starts with no result
held: on a server that expects the client magic and cannot be given it, a
connection PROTOCOL_ERROR; a wait only while no complete frame follows the
expected magic; otherwise one frame read under the receive limit and turned
into its input, its field block decoded in the current context. The socket
then holds that input and the context after it. A step is a `Submission`; it
moves the decoding context only by the table size notices it queued, after
decompressing a received block. While a read result is held the step submits
exactly that input, and an accepted one leaves the decoding context the read
reached; with nothing held it submits no input only the reader produces. A
write is what `Pending` gives for the wire queue, then its drain. A notice
call hands over the head of the notice queue and drains it. -/
def H2Move (cfg : Config) (s : Socket) : H2Call → Socket → Prop
  | .read bs none, t => t = s ∧ s.held = none ∧ MagicRejected s.view bs = false ∧
      Http2.splitFrame (bs.drop (magicLength s.view)) = none
  | .read bs (some (input, n)), t => s.held = none ∧ ∃ ctx, t = { s with held := some (input, ctx) } ∧
      (MagicRejected s.view bs = true →
        input = .decoderError .protocolError ∧ n = min bs.length Http2.clientMagic.length ∧
          ctx = s.dec) ∧
      (MagicRejected s.view bs = false → ∃ h d,
        ReadWire (Http2Spec.ReceiveLimits s.view.engine).maxFrameSize (magicLength s.view) bs h d n ∧
        FrameInput cfg.hpack s.dec s.view h d input ctx)
  | .step input accepted, t => input ≠ .drainWire ∧ input ≠ .drainEvent ∧
      Submission s.view input accepted t.view ∧
      DecodedAfter cfg s t input ∧
      t.enc = (newNotices s.view t.view input).foldl (Layers.encoderAfter cfg.encoderLimit) s.enc ∧
      (match s.held with
       | some (p, ctx) => input = p ∧ t.held = (if accepted then none else s.held) ∧
           (accepted = true → t.dec = (newNotices s.view t.view input).foldl Layers.decoderAfter ctx)
       | none => readerInput input = false ∧ t.held = none)
  | .write out accepted, t => s.held = none ∧ t.held = none ∧ Pending s.view s.enc out t.enc ∧
      Submission s.view .drainWire accepted t.view ∧
      t.dec = (newNotices s.view t.view .drainWire).foldl Layers.decoderAfter s.dec
  | .event none, t => t = s ∧ s.view.events.head? = none
  | .event (some n), t => s.held = none ∧ t.held = none ∧ s.view.events.head? = some n ∧
      Submission s.view .drainEvent true t.view ∧
      t.dec = (newNotices s.view t.view .drainEvent).foldl Layers.decoderAfter s.dec ∧
      t.enc = (newNotices s.view t.view .drainEvent).foldl (Layers.encoderAfter cfg.encoderLimit) s.enc

/-! ## What the moves rule out -/

/-- A notice call removes exactly the notice it hands over from the queue. -/
theorem event_consumes {cfg : Config} {s t : Socket} {n : Notice}
    (move : H2Move cfg s (.event (some n)) t) : s.view.events = n :: t.view.events := by
  obtain ⟨-, -, head, ⟨o, -, advanced⟩, -⟩ := move
  have drained : t.view.events = s.view.events.drop 1 := by
    rw [← advanced, (Progress.drainEvent_step o s.view).2]
    rfl
  rw [drained]
  cases q : s.view.events with
  | nil => rw [q] at head; cases head
  | cons x xs =>
    rw [q] at head
    cases head
    rfl

/-- No step drains a notice: only the call that hands it over does. -/
theorem drain_needs_event {cfg : Config} {s t : Socket} {accepted : Bool} :
    ¬ H2Move cfg s (.step .drainEvent accepted) t := fun move => move.2.1 rfl

/-- A notice is handed over once: the call after it sees the next one. -/
theorem notice_once {cfg : Config} {s u t : Socket} {n : Notice} (single : s.view.events = [n])
    (first : H2Move cfg s (.event (some n)) u) : ¬ H2Move cfg u (.event (some n)) t := by
  intro second
  have rest := event_consumes first
  rw [single] at rest
  have again := event_consumes second
  rw [← (List.cons.inj rest).2] at again
  cases again

/-- While a read result is held, no other input can be submitted. -/
theorem substitution_refused {cfg : Config} {s t : Socket} {p input : Input} {ctx : Ctx}
    {accepted : Bool} (held : s.held = some (p, ctx)) (other : input ≠ p) :
    ¬ H2Move cfg s (.step input accepted) t := by
  intro move
  have binding := move.2.2.2.2.2
  rw [held] at binding
  exact other binding.1

/-- An input only the reader produces is not submitted without its read. -/
theorem unread_refused {cfg : Config} {s t : Socket} {input : Input} {accepted : Bool}
    (none_held : s.held = none) (wire : readerInput input = true) :
    ¬ H2Move cfg s (.step input accepted) t := by
  intro move
  have binding := move.2.2.2.2.2
  rw [none_held] at binding
  rw [binding.1] at wire
  cases wire

/-- A held result is consumed once: after its accepted submission, the same
reader input cannot be submitted again. -/
theorem resubmission_refused {cfg : Config} {s u t : Socket} {p : Input} {ctx : Ctx}
    {accepted : Bool} (held : s.held = some (p, ctx)) (wire : readerInput p = true)
    (first : H2Move cfg s (.step p true) u) : ¬ H2Move cfg u (.step p accepted) t := by
  have binding := first.2.2.2.2.2
  rw [held] at binding
  have released : u.held = none := by simpa using binding.2.1
  exact unread_refused released wire

/-- A reader input is admitted exactly when it keeps its stream's 64-bit
content count below 2^64 (owner decision 1, `Input.countsFit`). Only a
received DATA frame counts content, so the engine refuses no other reader
input; a DATA frame that would bring its stream's count to 2^64 it refuses. -/
theorem reader_admitted {v v' : State} {input : Input} {accepted : Bool}
    (sub : Submission v input accepted v') (wire : readerInput input = true) :
    accepted = true ↔ input.countsFit v := by
  obtain ⟨o, admits, -⟩ := sub
  have notLocal : input.localSubmission = false := by
    cases input <;> first | rfl | simp [readerInput] at wire
  have inside : input.supported v = true ↔ input.countsFit v := by
    cases input
    case receive f d => exact Input.supported_receive v f d
    all_goals first
      | (simp [Input.countsFit]; done)
      | simp [readerInput] at wire
  rw [← admits]
  exact ⟨fun yes => inside.mp (admitted_supported o v input yes),
    fun fit => admitted_of_not_local o v input (inside.mpr fit) notLocal⟩

/-- A reader input an engine accepted kept its stream's content count below
2^64. -/
theorem accepted_fits {σ : Type} {e : Engine σ} (ob : Obligations e) {cfg : Config} {s t : σ}
    {input : Input} (reach : e.Reachable cfg s) (stepped : e.step s input = (true, t))
    (wire : readerInput input = true) : input.countsFit (e.view s) := by
  obtain ⟨options, admits, advanced⟩ := ob.step cfg s input reach
  rw [stepped] at admits advanced
  exact (reader_admitted ⟨options, admits, advanced⟩ wire).mp rfl

/-- Every input the reader makes of a frame is a reader input. -/
theorem frameInput_reader {L : Hpack.Limits} {ctx ctx' : Ctx} {s : State} {h : Http2.FrameHeader}
    {d : Except Http2.Violation Frame} {input : Input} (frame : FrameInput L ctx s h d input ctx') :
    readerInput input = true := by
  cases d with
  | error v =>
    obtain ⟨rfl, -⟩ := frame
    unfold violationInput
    split <;> rfl
  | ok f =>
    rcases frame with ⟨-, rfl, -⟩ | ⟨decoded, rfl, -⟩ <;> rfl

/-! ## One HTTP/2 endpoint as an implementation runs it -/

/-- A call on an implementation `e` of the engine API. -/
def EngineCall {σ : Type} (e : Engine σ) (s : σ) : H2Call → σ → Prop
  | .read bs r, t => e.read s bs = r ∧ t = s
  | .step input accepted, t => input ≠ .drainWire ∧ input ≠ .drainEvent ∧ e.step s input = (accepted, t)
  | .write out accepted, t => e.poll s = out ∧ e.step s .drainWire = (accepted, t)
  | .event none, t => e.event s = none ∧ t = s
  | .event (some n), t => e.event s = some n ∧ e.step s .drainEvent = (true, t)

/-- An implementation state seen as a socket, with the read result it holds. -/
def socketAt {σ : Type} (e : Engine σ) (s : σ) (g : Option (Input × Ctx)) : Socket :=
  ⟨e.view s, e.decoder s, e.encoder s, g⟩

/-- A held read result agrees with the implementation: it is the input the
driver holds, a reader input, and its context is the one the engine's decoder
starts from when it takes that input. -/
def HeldAgrees {σ : Type} (e : Engine σ) (s : σ) (held : Option Input) (g : Option (Input × Ctx)) :
    Prop :=
  g.map Prod.fst = held ∧ ∀ p ctx, g = some (p, ctx) → readerInput p = true ∧
    e.decoder (e.step s p).2 = (newNotices (e.view s) (e.view (e.step s p).2) p).foldl Layers.decoderAfter ctx

theorem heldAgrees_none {σ : Type} {e : Engine σ} {s : σ} : HeldAgrees e s none none :=
  ⟨rfl, fun _ _ h => by cases h⟩

/-- The decoding context after a step, as `H2Move` states it, from the
engine's obligations. -/
theorem decoder_clause {σ : Type} {e : Engine σ} {cfg : Config} {s t : σ} {input : Input}
    {accepted : Bool} {g g' : Option (Input × Ctx)} (ob : Obligations e) (reach : e.Reachable cfg s)
    (stepped : e.step s input = (accepted, t)) :
    DecodedAfter cfg (socketAt e s g) (socketAt e t g') input := by
  by_cases received : ∃ f d, input = .receive f d
  · obtain ⟨f, d, rfl⟩ := received
    obtain ⟨ctx, source, after⟩ := ob.decoderReceive cfg s f d reach
    rw [stepped] at after
    exact ⟨ctx, source, after⟩
  · have := ob.decoder cfg s input reach (fun f d h => received ⟨f, d, h⟩)
    rw [stepped] at this
    cases input
    all_goals first
      | exact absurd ⟨_, _, rfl⟩ received
      | exact this

/-- An engine that meets its obligations, driven under the binding between the
reader and the engine (`heldNext`), makes only spec moves and stays reachable;
the read result it holds keeps agreeing with the implementation. A reader
input the call submits keeps its stream's content count below 2^64 (`fit`,
owner decision 1's run hypothesis, as `Reading.read_admitted` takes it):
the engine then accepts the held read result (`reader_admitted`). -/
theorem engine_move {σ : Type} {e : Engine σ} (ob : Obligations e) {cfg : Config} {s t : σ}
    {c : H2Call} {held held' : Option Input} {g : Option (Input × Ctx)}
    (reach : e.Reachable cfg s) (agrees : HeldAgrees e s held g) (bound : heldNext held c = some held')
    (call : EngineCall e s c t)
    (fit : ∀ p accepted, c = .step p accepted → readerInput p = true → p.countsFit (e.view s)) :
    ∃ g', H2Move cfg (socketAt e s g) c (socketAt e t g') ∧ HeldAgrees e t held' g' ∧
      e.Reachable cfg t := by
  have empty (none_held : held = none) : g = none := by
    have := agrees.1
    rw [none_held] at this
    cases g with
    | none => rfl
    | some _ => cases this
  cases c with
  | read bs r =>
    obtain ⟨hr, ht⟩ := call
    rw [ht]
    by_cases free : held = none
    · simp only [heldNext, free, ↓reduceIte, Option.some.injEq] at bound
      subst bound
      have gn := empty free
      subst gn
      cases out : r with
      | none =>
        subst out
        obtain ⟨magic, split⟩ := ob.readMore cfg s bs reach hr
        exact ⟨none, ⟨rfl, rfl, magic, split⟩, heldAgrees_none, reach⟩
      | some x =>
        subst out
        obtain ⟨input, n⟩ := x
        by_cases rejected : MagicRejected (e.view s) bs = true
        · have read := ob.magic cfg s bs reach rejected
          rw [hr] at read
          simp only [Option.some.injEq, Prod.mk.injEq] at read
          obtain ⟨rfl, rfl⟩ := read
          refine ⟨some (.decoderError .protocolError, e.decoder s),
            ⟨rfl, e.decoder s, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun no => by cases rejected.symm.trans no⟩,
            ⟨rfl, ?_⟩, reach⟩
          intro p ctx h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, ob.decoder cfg s _ reach (fun _ _ h => by cases h)⟩
        · have accepted : MagicRejected (e.view s) bs = false := by simpa using rejected
          obtain ⟨h, d, ctx, wire, frame, after⟩ := ob.read cfg s bs input n reach accepted hr
          refine ⟨some (input, ctx),
            ⟨rfl, ctx, rfl, fun yes => absurd yes rejected, fun _ => ⟨h, d, wire, frame⟩⟩,
            ⟨rfl, ?_⟩, reach⟩
          intro p c' eq
          simp only [Option.some.injEq, Prod.mk.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          exact ⟨frameInput_reader frame, after⟩
    · simp [heldNext, free] at bound
  | step input accepted =>
    obtain ⟨notWire, notEvent, stepped⟩ := call
    have next : e.Reachable cfg t := by
      have := Engine.Reachable.step s input reach
      rw [stepped] at this
      exact this
    obtain ⟨options, admitted, advanced⟩ := ob.step cfg s input reach
    rw [stepped] at admitted advanced
    have submission : Submission (e.view s) input accepted (e.view t) := ⟨options, admitted, advanced⟩
    have decoderClause := decoder_clause (g := g) (g' := none) ob reach stepped
    have encoderClause := ob.encoder cfg s input reach notWire
    rw [stepped] at encoderClause
    cases g with
    | some x =>
      obtain ⟨p, ctx⟩ := x
      have heldIs : held = some p := agrees.1.symm
      subst heldIs
      obtain ⟨wire, decodes⟩ := agrees.2 p ctx rfl
      by_cases same : input = p
      · subst same
        have yes : accepted = true :=
          (reader_admitted submission wire).mpr (fit _ _ rfl wire)
        subst yes
        simp only [heldNext, ↓reduceIte, Option.some.injEq] at bound
        subst bound
        rw [stepped] at decodes
        exact ⟨none, ⟨notWire, notEvent, submission, decoderClause, encoderClause, rfl, rfl,
          fun _ => decodes⟩, heldAgrees_none, next⟩
      · simp [heldNext, same] at bound
    | none =>
      have heldIs : held = none := agrees.1.symm
      subst heldIs
      by_cases wire : readerInput input = true
      · simp [heldNext, wire] at bound
      · simp only [heldNext, wire, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at bound
        subst bound
        exact ⟨none, ⟨notWire, notEvent, submission, decoderClause, encoderClause,
          by simpa using wire, rfl⟩, heldAgrees_none, next⟩
  | write out accepted =>
    obtain ⟨polled, stepped⟩ := call
    by_cases free : held = none
    · simp only [heldNext, free, ↓reduceIte, Option.some.injEq] at bound
      subst bound
      have gn := empty free
      subst gn
      have next : e.Reachable cfg t := by
        have := Engine.Reachable.step s .drainWire reach
        rw [stepped] at this
        exact this
      refine ⟨none, ⟨rfl, rfl, ?_, ?_, ?_⟩, heldAgrees_none, next⟩
      · have := ob.poll cfg s reach
        rw [polled, stepped] at this
        exact this
      · obtain ⟨options, admitted, advanced⟩ := ob.step cfg s .drainWire reach
        rw [stepped] at admitted advanced
        exact ⟨options, admitted, advanced⟩
      · have := ob.decoder cfg s .drainWire reach (by intro _ _ h; cases h)
        rw [stepped] at this
        exact this
    · simp [heldNext, free] at bound
  | event n =>
    cases n with
    | none =>
      obtain ⟨hn, ht⟩ := call
      rw [ht]
      simp only [heldNext, Option.some.injEq] at bound
      subst bound
      refine ⟨g, ⟨rfl, ?_⟩, agrees, reach⟩
      exact (ob.event cfg s reach).symm.trans hn
    | some n =>
      obtain ⟨hn, stepped⟩ := call
      by_cases free : held = none
      · simp only [heldNext, free, ↓reduceIte, Option.some.injEq] at bound
        subst bound
        have gn := empty free
        subst gn
        have next : e.Reachable cfg t := by
          have := Engine.Reachable.step s .drainEvent reach
          rw [stepped] at this
          exact this
        refine ⟨none, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, heldAgrees_none, next⟩
        · exact (ob.event cfg s reach).symm.trans hn
        · obtain ⟨options, admitted, advanced⟩ := ob.step cfg s .drainEvent reach
          rw [stepped] at admitted advanced
          exact ⟨options, admitted, advanced⟩
        · have := ob.decoder cfg s .drainEvent reach (by intro _ _ h; cases h)
          rw [stepped] at this
          exact this
        · have := ob.encoder cfg s .drainEvent reach (by intro h; cases h)
          rw [stepped] at this
          exact this
      · simp [heldNext, free] at bound

end EndToEnd.Http2
