import Http2EngineSpec

/-! # The engine refines the connection-level protocol specification

`Http2.Conn` (`Http2EngineSpec/Framing.lean`) states RFC 9113 for one endpoint
of a connection over the frames it receives and sends: which responses a
received frame allows (`Http2.ReceiveAllowed`), which frames may be sent
(`Http2.SendValid`), and how the state changes (`Http2.Conn.Step`).
`Http2Spec.Interface` (`Http2EngineSpec.lean`) states the engine: typed
inputs, queued transmissions, notices and budgets.

This file states that the two agree, as two properties. They are statements;
their proofs are not in this file.

* `HpackDecodersAgree`: the decoder the framing rules use
  (`Http2.hpackBlock`, `Http2.hpackHistory`) and the decoder relation of the
  HPACK specification (`Hpack.Decodes`, strict) accept the same field blocks,
  with the same field lists and the same contexts.
* `RefinesProtocol`: every step of the engine is a run of `Http2.Conn` that
  receives the frame the engine received and sends the frames the engine
  committed, in the same order.

## What "sent" means

The engine queues transmissions (`Interface.State.wire`) and a driver writes
them in order. A transmission is sent, in the sense of `Http2.Conn`, when the
engine commits it to that queue (`Interface.enqueue`: "queued transmissions
are committed sends in transport order"). The octets reach the transport
later, in the same order, so each direction of the connection carries the
frames in the order of the `Http2.Conn` run. A transmission the engine drops
from the queue when the connection fails or the transport is lost
(`Interface.enqueue`) is never written; the run still counts it as sent
before the failure.

## What the codec supplies

The engine takes each received frame already decoded, with the field list of
a completed field block (`Interface.Input.receive`). `InputFaithful` says
what a codec that follows `Layers.DecoderReports` supplies: the frame is the
decoding of its own octets, and the field list is the strict HPACK decoding
of the reassembled block in the connection's decoding context, under the
engine's integer limits (RFC 7541 §5.1). `RefinesProtocol` covers the steps
whose input is faithful; `Interface.Obligations.read` is what makes an
implementation's inputs so. -/

namespace Http2Spec.Refinement

open Http2Spec

abbrev Bytes := Interface.Bytes

/-! ## The two HPACK decoders -/

/-- The framing decoder's context as the HPACK specification's: the entries,
the size the encoder declared, the acknowledged maximum, and the reduction
the next block must signal. -/
def hpackCtx (x : Http2.HpackContext) : Hpack.Ctx :=
  { table := x.entries.map (fun e => ⟨e.1, e.2⟩)
    maxSize := x.capacity
    limit := x.maximum
    pendingMin := x.reducedMaximum }

/-- RFC 7541 §§2 to 6, RFC 9113 §4.3 and §4.3.1: the framing decoder and the
HPACK decoder relation agree.

* A block the framing decoder accepts decodes under the strict relation, for
  integer limits large enough, to the same fields and the same next context.
* A block that decodes under the strict relation, for any integer limits, is
  accepted by the framing decoder with the same fields and next context. So
  a block the framing decoder rejects decodes under no limits.
* An acknowledged SETTINGS_HEADER_TABLE_SIZE value below 2^32 moves the
  framing context as `Hpack.Ctx.setLimit` moves the HPACK one. -/
def HpackDecodersAgree : Prop :=
  (∀ (x next : Http2.HpackContext) (block : Bytes) (fields : List Hpack.Decoded),
    Http2.hpackBlock x block = some (next, fields) →
      ∃ L, Hpack.Decodes L true (hpackCtx x) block fields (hpackCtx next)) ∧
  (∀ (L : Hpack.Limits) (x : Http2.HpackContext) (block : Bytes)
      (fields : List Hpack.Decoded) (ctx : Hpack.Ctx),
    Hpack.Decodes L true (hpackCtx x) block fields ctx →
      ∃ next, Http2.hpackBlock x block = some (next, fields) ∧ hpackCtx next = ctx) ∧
  (∀ (x : Http2.HpackContext) (n : Nat) (rest : List Http2.HpackEvent), n < 2 ^ 32 →
    ∃ x', hpackCtx x' = (hpackCtx x).setLimit n ∧
      Http2.hpackHistory x (.maxSize n :: rest) = Http2.hpackHistory x' rest)

/-! ## What the receiver judges -/

/-- The engine has neither failed nor lost its transport. -/
def live (s : Interface.State) : Prop :=
  s.engine.failure = none ∧ s.engine.transportClosed = false

/-- RFC 7541 §5.1: the field block that `frame` completes, in the decoding
context of `c`, decodes without integer limits and does not decode under the
engine's limits `L`: an integer in it exceeds them. -/
def LimitRejects (L : Hpack.Limits) (c : Http2.Conn) (frame : Bytes) : Prop :=
  ∃ h p f fragment x, Http2.parseHeader frame = some (h, p) ∧
    Http2.decodeFrame h p = some f ∧ f.fragment = some fragment ∧ f.endsBlock = true ∧
    Http2.hpackHistory {} c.decoderLog = some x ∧
    (Http2.hpackBlock x (c.recvPrefix f ++ fragment)).isSome = true ∧
    ¬ ∃ fields ctx, Hpack.Decodes L true (hpackCtx x) (c.recvPrefix f ++ fragment) fields ctx

/-- The judgements `Http2.Env` leaves to the receiver, as this engine makes
them in state `s`, for the event `e` from the connection state `c`.

* RFC 9113 §6.9 ("unless the receiver is unable to assign resources to
  handling the frame"): the engine never refuses a frame for that reason. Its
  budgets close the connection with ENHANCE_YOUR_CALM instead (§10.5).
* §6.5.3: an acknowledgement is overdue only when the settings timer has run
  out (`Interface.settingsTimer`).
* §5.4.2: more than a round-trip time has passed since the RST_STREAM this
  endpoint sent on a stream only when the engine's clock says so.
* RFC 7541 §5.1: an integer limit is exceeded exactly when the configured
  limits reject a block that decodes without them. -/
def EnvOf (L : Hpack.Limits) (s : Interface.State) (env : Http2.Env) (c : Http2.Conn)
    (e : Http2.Event) : Prop :=
  env.resourcesExhausted = false ∧
  (env.settingsAckOverdue = true → Interface.settingsTimer s.engine = some 0) ∧
  (∀ id, env.rttSinceReset id = true →
    (Lookup s.engine id).resetAt.any (fun sent => decide (sent + s.engine.rtt < s.engine.now)) = true) ∧
  (match e with
   | .recv frame _ _ => (env.integerLimitExceeded = true ↔ LimitRejects L c frame)
   | _ => env.integerLimitExceeded = false)

/-- A run of `Http2.Conn` over a list of events, with the framing decoder and
the engine's judgements. -/
inductive ConnRun (L : Hpack.Limits) (s : Interface.State) :
    Http2.Conn → List Http2.Event → Http2.Conn → Prop
  | nil (c : Http2.Conn) : ConnRun L s c [] c
  | cons {c c' c'' : Http2.Conn} {env : Http2.Env} {e : Http2.Event} {es : List Http2.Event} :
      EnvOf L s env c e → Http2.Conn.Step Http2.rfcHpackDecoder env c e c' →
      ConnRun L s c' es c'' → ConnRun L s c (e :: es) c''

/-! ## What the codec supplies -/

/-- The input is one a codec that follows the engine's boundary supplies in
the connection state `c` (see the head of this file). On a failed or closed
connection nothing is decoded any more (`Layers.DecoderReports`). A frame
size error for DATA is reported only for a frame longer than the engine's
receive limit (RFC 9113 §4.2). -/
def InputFaithful (L : Hpack.Limits) (s : Interface.State) (c : Http2.Conn) :
    Interface.Input → Prop
  | .receive f decoded =>
    ¬ live s ∨
    (Http2.decodeFrame f.header f.payload = some f ∧
      match f.fragment, f.endsBlock with
      | some fragment, true =>
        ∃ x, Http2.hpackHistory {} c.decoderLog = some x ∧
          match decoded with
          | some fs => ∃ fields ctx,
              Hpack.Decodes L true (hpackCtx x) (c.recvPrefix f ++ fragment) fields ctx ∧
              fields.map (·.field) = fs
          | none => ¬ ∃ fields ctx,
              Hpack.Decodes L true (hpackCtx x) (c.recvPrefix f ++ fragment) fields ctx
      | _, _ => decoded = none)
  | .frameSizeError _ (.data n) => (ReceiveLimits s.engine).maxFrameSize < n
  | _ => True

/-! ## The frames a step commits -/

/-- The transmissions a step from `s` to `t` on `input` committed: the wire
queue of `t` after the part `Interface.enqueue` kept from `s`. -/
def commits (s : Interface.State) (input : Interface.Input) (t : Interface.State) :
    List Interface.Transmission :=
  t.wire.drop (Interface.enqueue s input t.engine []).length

/-- RFC 9113 §4.3, §6: the frames that carry a list of committed
transmissions, in order. A frame is itself. A field section is a HEADERS or
PUSH_PROMISE frame and its CONTINUATION frames (`Interface.BlockFrames`).
Closing the transport is no frame. -/
def FramesOf : List Interface.Transmission → List Http2.Frame → Prop
  | [], frames => frames = []
  | .frame f :: rest, frames => ∃ more, frames = f :: more ∧ FramesOf rest more
  | .closeTransport :: rest, frames => FramesOf rest frames
  | t :: rest, frames =>
    ∃ block here more, frames = here ++ more ∧ Interface.BlockFrames t block here ∧
      FramesOf rest more

/-- The field section a transmission carries. -/
def sectionOf : Interface.Transmission → Option (List Interface.Field)
  | .headers _ _ fields | .pushPromise _ _ fields => some fields
  | _ => none

/-- The fields a block decodes to in the peer's decoding context after the
history `log` (`Http2.Conn.encoderLog`). -/
def blockFields (log : List Http2.HpackEvent) (block : Bytes) : Option (List Interface.Field) :=
  (Http2.hpackHistory {} log).bind fun x =>
    (Http2.hpackBlock x block).map fun result => result.2.map (·.field)

/-- RFC 9113 §4.3: the field blocks added to the peer's decoding history
(`added`, after `log`) decode, each in the context it was sent in, to exactly
the field sections committed, in order. -/
def FieldsWritten : List Http2.HpackEvent → List Http2.HpackEvent →
    List (List Interface.Field) → Prop
  | _, [], sections => sections = []
  | log, .maxSize n :: added, sections => FieldsWritten (log ++ [.maxSize n]) added sections
  | log, .block b :: added, sections =>
    ∃ fields more, sections = fields :: more ∧ blockFields log b = some fields ∧
      FieldsWritten (log ++ [.block b]) added more

/-- The event receives a frame. -/
def isRecv : Http2.Event → Bool
  | .recv .. => true
  | _ => false

/-- The events of `Http2.Conn` that one engine step from `s` to `t` on
`input` stands for, from connection state `c` to `c'`.

* `frames`: the frames the events send, in order, are the frames of the
  transmissions the step committed.
* `fields`: the field blocks among them decode to the field sections
  committed.
* `closes`: a committed transport close leaves the connection closed.
* `received`: a received frame is one `recv` event with that frame's octets;
  a frame size error is one `recv` event of a DATA frame of the reported
  length, or of a PRIORITY frame, on the reported stream; a codec or
  transport error report is at most one; any other input receives nothing. -/
structure StepEvents (s : Interface.State) (input : Interface.Input) (t : Interface.State)
    (c : Http2.Conn) (es : List Http2.Event) (c' : Http2.Conn) : Prop where
  frames : FramesOf (commits s input t) (es.flatMap Http2.Event.sentFrames)
  fields : FieldsWritten c.encoderLog (c'.encoderLog.drop c.encoderLog.length)
    ((commits s input t).filterMap sectionOf)
  closes : Interface.Transmission.closeTransport ∈ commits s input t → c'.closed = true
  received :
    match input with
    | .receive f _ => live s →
      ∃ pre r out post, es = pre ++ Http2.Event.recv (Http2.encode f) r out :: post ∧
        pre.all (fun e => !isRecv e) = true ∧ post.all (fun e => !isRecv e) = true
    | .frameSizeError id fault => live s →
      ∃ pre frame h p r out post, es = pre ++ Http2.Event.recv frame r out :: post ∧
        Http2.parseHeader frame = some (h, p) ∧ h.streamId = id ∧
        (match fault with
         | .data n => Http2.FrameType.ofNat h.type = .data ∧ h.length = n
         | .priority => Http2.FrameType.ofNat h.type = .priority) ∧
        pre.all (fun e => !isRecv e) = true ∧ post.all (fun e => !isRecv e) = true
    | .decoderError _ | .compressionFailure => (es.filter isRecv).length ≤ 1
    | _ => es.all (fun e => !isRecv e) = true

/-! ## The refinement -/

/-- What an engine state and the connection state it stands for agree on.

* `role`: the same endpoint.
* `closed`: the connection is closed exactly when the engine has failed or
  its transport is closed (RFC 9113 §5.4.1).
* `processed`: a stream whose frames the engine passed to the application
  (`Stream.passed`) is recorded as processed, so the §6.8 and §8.7 rules on
  GOAWAY and REFUSED_STREAM bind the engine.
* `peerSaw`: the connection state holds that the peer saw a stream close only
  when the engine has its evidence (`Seen`, §5.1), so the engine takes none of
  the liberties that knowledge gives without it. -/
structure Agree (s : Interface.State) (c : Http2.Conn) : Prop where
  role : c.role = s.engine.role
  closed : c.closed = true ↔ (s.engine.failure.isSome = true ∨ s.engine.transportClosed = true)
  processed : ∀ id, (Lookup s.engine id).passed = true → id ∈ c.processedStreams
  peerSaw : ∀ id by_ sent, c.streamState id = .closed by_ sent true → Seen s.engine id = true

/-- The engine refines `Http2.Conn`, for engines configured with the HPACK
integer limits `L`: a forward simulation `R`.

* Start: the state a configuration starts in is related to a connection state
  reached from `Http2.Conn.init` by sending the transmissions it queued (the
  preface SETTINGS, §3.4).
* Related states agree (`Agree`).
* Step: from related states, every engine step on a faithful input is matched
  by a run of `Http2.Conn` (`ConnRun`, with the engine's judgements) over
  events that stand for it (`StepEvents`), ending in related states. -/
def RefinesProtocol (L : Hpack.Limits) : Prop :=
  ∃ R : Interface.State → Http2.Conn → Prop,
    (∀ (cfg : Interface.Config) (s : Interface.State), cfg.hpack = L → cfg.start = some s →
      ∃ es c, ConnRun L s (Http2.Conn.init cfg.role) es c ∧
        FramesOf s.wire (es.flatMap Http2.Event.sentFrames) ∧
        es.all (fun e => !isRecv e) = true ∧ R s c) ∧
    (∀ s c, R s c → Agree s c) ∧
    (∀ s c input t, R s c → InputFaithful L s c input → Interface.Step s input t →
      ∃ es c', ConnRun L s c es c' ∧ StepEvents s input t c es c' ∧ R t c')

end Http2Spec.Refinement
