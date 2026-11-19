import Http3EngineSpec
import Http3Streaming
import Http3Payload
import Http3EngineSpec.Instructions
import Http3EngineSpec.Scalars
import Http3EngineSpec.Ingress
import Http3EngineSpec.Sections

/-!
Bridges from actual incremental parser schedules to the HTTP engine's batch
reference. RFC 9114 sections 4.1 and 7.1; RFC 9204 section 4.5.
CompletedRun stores proof history. The live frame reader holds only a partial
integer, remaining length, and one bounded result. The live QPACK reader holds
one element. Neither bridge requires an implementation to concatenate input.
-/

namespace Http3Engine.Interface

theorem streamed_frame_read {chunk : Nat} {bytes : Bytes} {raw : Http3Spec.RawFrame}
    (run : Http3Spec.Streaming.FrameReader.CompletedRun chunk bytes raw)
    (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream)
    (found : s.streams id = some r) (reading : r.receivingOpen = true)
    (framed : r.kind.framed = true) (future : Bytes) :
    readNext a c s id (bytes ++ future) = .input (frameInput a c s id r raw) future := by
  have split := run.meaning future
  cases source : bytes ++ future with
  | nil => simp [source, Http3Spec.splitFrame, Http3Spec.decodeVarint, Wire.Varint.decode] at split
  | cons first rest =>
    cases kind : r.kind <;> simp_all [Kind.framed, readNext]

/-- Streaming QPACK prefix and representation calls yield exactly the field
section used by the engine, including receiver policy and current table epoch. -/
theorem streamed_section_input {length : Nat} {header : Qpack.Interface.Prefix}
    {values : List Qpack.Rep} {bytes : Bytes} (a : Adapter) (c : Config)
    (run : Qpack.Streaming.Section.CompletedRun (a.sectionLimits c) length header values bytes)
    (s : Connection) (id : Nat) (r : Stream) (frame : Frame)
    (message : r.kind.message = true) (reading : r.receivingOpen = true)
    (placed : placementError c s r frame = none) :
    fieldInput a c s id r frame bytes =
      .frame id (frame.withSection (sectionOf (settingsValues c.localSettings).table
        s.qpack.decoding.insertCount header values))
        a.policy.rejectDuplicates a.policy.rejectExcess a.policy.repair := by
  have meaning := run.meaning
  simp [fieldInput, message, reading, placed, meaning]

/-- Parser chunking cannot change the next complete engine event or its exact
unconsumed suffix. Partial DATA observations precede this ghost completion. -/
theorem streamed_frame_chunking {firstChunk secondChunk : Nat} {bytes : Bytes}
    {firstRaw secondRaw : Http3Spec.RawFrame}
    (first : Http3Spec.Streaming.FrameReader.CompletedRun firstChunk bytes firstRaw)
    (second : Http3Spec.Streaming.FrameReader.CompletedRun secondChunk bytes secondRaw)
    (a : Adapter) (c : Config) (s : Connection) (id : Nat) (r : Stream) :
    frameInput a c s id r firstRaw = frameInput a c s id r secondRaw := by
  rw [first.chunking second]

namespace DataIngress

open Http3Spec.Streaming

/-- One active frame, with no retained payload history. The stream provider
owns the offered lease. A returned suffix is still owned by that lease; a
successful DATA transfer moves its prefix to the engine's reserved upper
outlet. Credit is not renewed by this interface. -/
structure State (σ : Type) where
  engine : σ
  stream : Nat
  epoch : Nat
  chunk : Nat
  parser : FrameReader
  ended : Bool := false

abbrev Cursor := State Unit

def State.withEngine {σ τ : Type} (state : State σ) (engine : τ) : State τ :=
  ⟨engine, state.stream, state.epoch, state.chunk, state.parser, state.ended⟩

/-- The checked frame header supplies the extent. Processing the header as
an empty DATA observation validates ordering even for an empty DATA frame.
Nonempty observations that follow are provisional content, not completion.
RFC 9114 sections 4.1, 4.1.2, 7.1 and 7.2.1 require a later truncated FIN to
remain a frame error even when a prefix was delivered to the application. -/
noncomputable def start {σ : Type} (impl : Engine σ) (state : σ) (stream chunk : Nat)
    (parser : FrameReader) : Option (State σ) := by
  classical
  exact match parser.phase, parser.pending with
  | .payload 0 remaining, some (.header 0 declared) =>
    if parser.failed || remaining != declared || !(declared < 2 ^ 62) then none
    else if ¬ DataReady (impl.view state) stream then none
    else (impl.step state (.dataChunk stream [])).map fun next =>
      ⟨next, stream, (impl.view state).epoch, chunk, parser.take.2, false⟩
  | _, _ => none

structure Result (σ : Type) where
  state : State σ
  rest : Bytes
  delivered : Option Event := none

/-- Speculative parsing borrows the offered input. If the complete effects
cannot be reserved, neither cursor nor source advances. A QPACK dependency
also stops consumption; no DATA payload is copied to Stream.pending. -/
noncomputable def feed {σ : Type} (impl : Engine σ) (state : State σ) (input : Bytes) : Result σ := by
  classical
  exact if state.ended || state.epoch != (impl.view state.engine).epoch then ⟨state, input, none⟩
  else if ¬ DataReady (impl.view state.engine) state.stream then ⟨state, input, none⟩
  else
    let parsed := FrameReader.feed state.chunk state.parser input
    match parsed.1.pending with
    | some (.payload bytes) =>
      match impl.step state.engine (.dataChunk state.stream bytes) with
      | none => ⟨state, input, none⟩
      | some next => ⟨{ state with engine := next, parser := parsed.1.take.2 }, parsed.2,
          some (.dataChunk state.stream bytes)⟩
    | some .endFrame => ⟨{ state with parser := parsed.1.take.2 }, parsed.2, none⟩
    | _ => ⟨state, input, none⟩

/-- FIN is offered only at actual transport end, not at a chunk boundary.
The frame parser determines truncation. Mandatory error output is reserved
before the terminal notification is consumed. RESET uses the separate reset
event and does not synthesize a clean FIN. -/
def finish {σ : Type} (impl : Engine σ) (state : State σ) : Option (State σ) :=
  if state.ended || state.epoch != (impl.view state.engine).epoch then none
  else
    let event : Option Event := match state.parser.finish.1 with
      | .blocked => none
      | .boundary => some (.finish state.stream)
      | .frameError => some (.malformed state.stream ⟨.frame, .connection⟩)
    event.bind fun event => (impl.step state.engine event).map fun next =>
      { state with engine := next, parser := state.parser.finish.2, ended := true }

theorem feed_source {σ : Type} (impl : Engine σ) (state : State σ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed impl state input).rest := by
  unfold feed
  split
  · exact ⟨[], rfl⟩
  · split
    · exact ⟨[], rfl⟩
    · dsimp only
      split
      · split
        · exact ⟨[], rfl⟩
        · exact FrameReader.feed_source _ _ _
      · exact FrameReader.feed_source _ _ _
      · exact ⟨[], rfl⟩

theorem feed_bounded {σ : Type} (impl : Engine σ) (state : State σ) (input : Bytes)
    (bounded : FrameReader.Bounded state.chunk state.parser) :
    FrameReader.Bounded state.chunk (feed impl state input).state.parser := by
  unfold feed
  split
  · exact bounded
  · split
    · exact bounded
    · dsimp only
      split
      · split
        · exact bounded
        · exact FrameReader.take_bounded (FrameReader.feed_bounded bounded input)
      · exact FrameReader.take_bounded (FrameReader.feed_bounded bounded input)
      · exact bounded

/-- A successful chunk is an actual reserved engine step. This theorem is
about calls, not a hypothesis asserting that the resulting state is valid. -/
theorem delivered_step {σ : Type} {impl : Engine σ} {state : State σ} {input : Bytes} {event : Event}
    (delivered : (feed impl state input).delivered = some event) :
    impl.step state.engine event = some (feed impl state input).state.engine := by
  unfold feed at delivered
  split at delivered
  · cases delivered
  · rename_i active
    split at delivered
    · cases delivered
    · rename_i ready
      dsimp only at delivered
      split at delivered
      · rename_i bytes parsed
        split at delivered
        · cases delivered
        · rename_i next taken
          cases delivered
          simp only [feed, ite_eq_right active, ite_eq_right ready, parsed, taken]
      · cases delivered
      · cases delivered

theorem delivered_refines {σ : Type} {impl : Engine σ} {trust : SetupTrust}
    (ob : Obligations trust impl) (config : Config) (state : State σ) (input : Bytes)
    (event : Event) (valid : ConfigValid config) (reachable : impl.Reachable trust config state.engine)
    (delivered : (feed impl state input).delivered = some event) :
    Step config (impl.view state.engine) event (impl.view (feed impl state input).state.engine) :=
  ob.stepSound config _ event _ valid reachable (delivered_step delivered)

theorem blocked_retains {σ : Type} (impl : Engine σ) (state : State σ) (input : Bytes)
    (blocked : ¬ DataReady (impl.view state.engine) state.stream) :
    (feed impl state input).state = state ∧ (feed impl state input).rest = input := by
  simp [feed, blocked]

theorem stale_retains {σ : Type} (impl : Engine σ) (state : State σ) (input : Bytes)
    (stale : state.epoch ≠ (impl.view state.engine).epoch) :
    (feed impl state input).state = state ∧ (feed impl state input).rest = input := by
  simp [feed, stale]

theorem successful_payload {σ : Type} (impl : Engine σ) (state : State σ)
    (input rest consumed : Bytes) (remaining nextRemaining : Nat) (parsed : FrameReader) (next : σ)
    (active : state.ended = false) (current : state.epoch = (impl.view state.engine).epoch)
    (ready : DataReady (impl.view state.engine) state.stream)
    (cursor : state.parser = FrameReader.payloadState 0 remaining)
    (called : FrameReader.feed state.chunk state.parser input = (parsed, rest))
    (source : input = consumed ++ rest) (nonempty : consumed ≠ [])
    (taken : parsed.take.2 = FrameReader.payloadState 0 nextRemaining)
    (accepted : impl.step state.engine (.dataChunk state.stream consumed) = some next) :
    (feed impl state input).rest = rest ∧
    (feed impl state input).state.engine = next ∧
    (feed impl state input).delivered = some (.dataChunk state.stream consumed) ∧
    consumed.length + nextRemaining = remaining := by
  have parserCall : FrameReader.feed state.chunk (FrameReader.payloadState 0 remaining) input =
      (parsed, rest) := cursor ▸ called
  have payload := FrameReader.payload_delivered parserCall source nonempty
  change parsed.pending = some (.payload consumed) at payload
  have extent := FrameReader.payload_extent parserCall source taken
  simpa only [feed, active, current, bne_self_eq_false, Bool.false_or, Bool.false_eq_true,
    ite_false, not_not, ready, not_true_eq_false, called, payload, accepted,
    and_self, true_and] using extent

end DataIngress

/-- Runtime cursors may use spans and finite scalar fields. The view is the
live cursor, not a byte transcript. Start accepts an actual completed DATA
header; feed reports exactly which borrowed prefix it transferred. -/
structure DataReader (σ δ : Type) where
  start : σ → Nat → Nat → Http3Spec.Streaming.FrameReader → Option (Ingress.Start σ δ)
  feed : σ → δ → Bytes → Ingress.Read σ δ
  finish : σ → δ → Option (Ingress.Start σ δ)
  view : δ → DataIngress.Cursor

structure DataReadObligations {σ δ : Type} (impl : Engine σ) (reader : DataReader σ δ) : Prop where
  start : ∀ state stream chunk parser,
    (reader.start state stream chunk parser).map (fun actual => (actual.engine, reader.view actual.cursor)) =
      (DataIngress.start impl state stream chunk parser).map (fun expected => (expected.engine, expected.withEngine ()))
  feed : ∀ engine state input,
    let actual := reader.feed engine state input
    let expected := DataIngress.feed impl ((reader.view state).withEngine engine) input
    actual.engine = expected.state.engine ∧ reader.view actual.cursor = expected.state.withEngine () ∧
      actual.rest = expected.rest ∧ actual.delivered = expected.delivered
  finish : ∀ engine state,
    (reader.finish engine state).map (fun actual => (actual.engine, reader.view actual.cursor)) =
      (DataIngress.finish impl ((reader.view state).withEngine engine)).map
        (fun expected => (expected.engine, expected.withEngine ()))

noncomputable def referenceDataReader {σ : Type} (impl : Engine σ) : DataReader σ DataIngress.Cursor where
  start := fun engine stream chunk parser => (DataIngress.start impl engine stream chunk parser).map fun result =>
    ⟨result.engine, result.withEngine ()⟩
  feed := fun engine state input =>
    let result := DataIngress.feed impl (state.withEngine engine) input
    ⟨result.state.engine, result.state.withEngine (), result.rest, result.delivered⟩
  finish := fun engine state => (DataIngress.finish impl (state.withEngine engine)).map fun result =>
    ⟨result.engine, result.withEngine ()⟩
  view := id

theorem referenceDataReader_meets {σ : Type} (impl : Engine σ) :
    DataReadObligations impl (referenceDataReader impl) := by
  constructor
  · intro state stream chunk parser
    simp [referenceDataReader, Function.comp_def]
  · intro engine state input
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro engine state
    simp [referenceDataReader, Function.comp_def]

/-- The byte-facing implementation contract replaces whole-buffer runtime
read/finish methods. Each parser exposes its live continuation and occupied
result. Limits are fixed for a QPACK element or section. DATA has the admission
and truncation contract above; completed typed frame meanings are given by
streamed_frame_read and streamed_section_input. Routing and provider ownership
must be discharged by the enclosing driver, not inferred from these codecs. -/
structure StreamingEngine (σ φ π χ ψ δ : Type) where
  transitions : Engine σ
  frames : Http3Spec.Streaming.FrameReader.Implementation φ
  payloads : Http3Spec.Streaming.Payload.Implementation π
  elements : Qpack.Streaming.Reader χ
  sections : Qpack.Streaming.Section.Reader ψ
  data : DataReader σ δ

def StreamingEngine.startData {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (stream chunk : Nat)
    (parser : Http3Spec.Streaming.FrameReader) : Option (Ingress.Start σ δ) :=
  impl.data.start engine stream chunk parser

def StreamingEngine.readData {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (cursor : δ) (input : Bytes) : Ingress.Read σ δ :=
  impl.data.feed engine cursor input

def StreamingEngine.finishData {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (cursor : δ) : Option (Ingress.Start σ δ) :=
  impl.data.finish engine cursor

noncomputable def StreamingEngine.startHeaders {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (adapter : Adapter) (config : Config)
    (engine : σ) (stream : Nat) (framed : φ) : Option (Ingress.Start σ (Sections.Cursor φ ψ)) :=
  (Sections.start impl.transitions impl.frames impl.sections adapter config engine stream framed).map fun cursor =>
    ⟨engine, cursor⟩

noncomputable def StreamingEngine.readHeaders {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (config : Config) (policy : Policy)
    (engine : σ) (cursor : Sections.Cursor φ ψ) (input : Bytes) : Ingress.Read σ (Sections.Cursor φ ψ) :=
  Sections.feed impl.transitions impl.frames impl.sections config policy engine cursor input

def StreamingEngine.finishHeaders {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (config : Config)
    (engine : σ) (cursor : Sections.Cursor φ ψ) : Option (Ingress.Start σ (Sections.Cursor φ ψ)) :=
  Sections.finish impl.transitions impl.sections config engine cursor

/-- QPACK instruction ingress is an actual derived operation of the byte
interface. It calls this implementation's element reader and transition gate;
its inputs are not independently fabricated whole-instruction events. -/
def StreamingEngine.startInstructions {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (adapter : Adapter) (config : Config)
    (state : σ) (stream : Nat) : Option (Ingress.Start σ (Instructions.Cursor χ)) :=
  (Instructions.start impl.transitions impl.elements adapter config state stream).map fun result =>
    ⟨result.engine, result.withEngine ()⟩

def StreamingEngine.readInstruction {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (state : Instructions.Cursor χ) (input : Bytes) :
    Ingress.Read σ (Instructions.Cursor χ) :=
  let result := Instructions.feed impl.transitions impl.elements (state.withEngine engine) input
  ⟨result.state.engine, result.state.withEngine (), result.rest, result.delivered⟩

def StreamingEngine.finishInstructions {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (state : Instructions.Cursor χ) :
    Option (Ingress.Start σ (Instructions.Cursor χ)) :=
  (Instructions.finish impl.transitions impl.elements (state.withEngine engine)).map fun result =>
    ⟨result.engine, result.withEngine ()⟩

def StreamingEngine.startScalar {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (stream : Nat) (parser : φ) :
    Option (Ingress.Start σ (Scalars.Cursor φ π)) :=
  (Scalars.start impl.transitions impl.frames impl.payloads engine stream parser).map fun result =>
    ⟨result.engine, result.withEngine ()⟩

def StreamingEngine.readScalar {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (state : Scalars.Cursor φ π) (input : Bytes) :
    Ingress.Read σ (Scalars.Cursor φ π) :=
  let result := Scalars.feed impl.transitions impl.frames impl.payloads (state.withEngine engine) input
  ⟨result.state.engine, result.state.withEngine (), result.rest, result.delivered⟩

def StreamingEngine.finishScalar {σ φ π χ ψ δ : Type}
    (impl : StreamingEngine σ φ π χ ψ δ) (engine : σ) (state : Scalars.Cursor φ π) :
    Option (Ingress.Start σ (Scalars.Cursor φ π)) :=
  (Scalars.finish impl.transitions (state.withEngine engine)).map fun result =>
    ⟨result.engine, result.withEngine ()⟩

structure StreamingObligations {σ φ π χ ψ δ : Type} (trust : SetupTrust)
    (impl : StreamingEngine σ φ π χ ψ δ) : Prop where
  transitions : Obligations trust impl.transitions
  frames : Http3Spec.Streaming.FrameReader.Obligations impl.frames
  payloads : Http3Spec.Streaming.Payload.Obligations impl.payloads
  elements : Qpack.Streaming.ReaderObligations impl.elements
  sections : Qpack.Streaming.Section.Obligations impl.sections
  data : DataReadObligations impl.transitions impl.data

theorem StreamingObligations.headers_source {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (_correct : StreamingObligations trust impl)
    (config : Config) (policy : Policy) (engine : σ) (cursor : Sections.Cursor φ ψ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (impl.readHeaders config policy engine cursor input).rest :=
  Sections.feed_source _ _ _ _ _ _ _ _

theorem StreamingObligations.headers_step {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (config : Config) (policy : Policy) (engine : σ) (cursor : Sections.Cursor φ ψ) (input : Bytes) (event : Event)
    (valid : ConfigValid config) (reachable : impl.transitions.Reachable trust config engine)
    (taken : (impl.readHeaders config policy engine cursor input).delivered = some event) :
    Step config (impl.transitions.view engine)
      event (impl.transitions.view (impl.readHeaders config policy engine cursor input).engine) :=
  Sections.delivered_refines correct.transitions _ _ _ _ _ _ _ _ valid reachable taken

theorem StreamingObligations.headers_bounded {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (config : Config) (policy : Policy) (engine : σ) (cursor : Sections.Cursor φ ψ) (input : Bytes)
    (framed : Sections.FrameSafe impl.frames cursor)
    (payload : Sections.PayloadSafe impl.sections config.fieldMax cursor) :
    Sections.FrameSafe impl.frames (impl.readHeaders config policy engine cursor input).cursor ∧
      Sections.PayloadSafe impl.sections config.fieldMax (impl.readHeaders config policy engine cursor input).cursor :=
  ⟨Sections.feed_frame_safe _ _ correct.frames _ _ _ _ _ _ framed,
    Sections.feed_payload_safe _ _ _ correct.sections _ _ _ _ _ payload⟩

theorem StreamingObligations.scalar_source {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (engine : σ) (state : Scalars.Cursor φ π) (input : Bytes) :
    ∃ consumed, input = consumed ++ (impl.readScalar engine state input).rest :=
  Scalars.feed_source _ _ _ correct.frames (state.withEngine engine) input

theorem StreamingObligations.scalar_step {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (config : Config) (engine : σ) (state : Scalars.Cursor φ π) (input : Bytes) (event : Event)
    (valid : ConfigValid config) (reachable : impl.transitions.Reachable trust config engine)
    (taken : (impl.readScalar engine state input).delivered = some event) :
    Step config (impl.transitions.view engine) event
      (impl.transitions.view (impl.readScalar engine state input).engine) :=
  Scalars.delivered_refines correct.transitions _ _ config (state.withEngine engine) input event valid reachable taken

theorem StreamingObligations.scalar_bounded {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (engine : σ) (state : Scalars.Cursor φ π) (input : Bytes) (safe : Scalars.Safe impl.frames impl.payloads state) :
    Scalars.Safe impl.frames impl.payloads (impl.readScalar engine state input).cursor :=
  Scalars.feed_safe _ _ _ correct.frames correct.payloads (state.withEngine engine) input safe

theorem StreamingObligations.instruction_source {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (engine : σ) (state : Instructions.Cursor χ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (impl.readInstruction engine state input).rest :=
  Instructions.feed_source _ _ correct.elements (state.withEngine engine) input

theorem StreamingObligations.instruction_step {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (config : Config) (engine : σ) (state : Instructions.Cursor χ) (input : Bytes) (delivered : Event)
    (valid : ConfigValid config) (reachable : impl.transitions.Reachable trust config engine)
    (taken : (impl.readInstruction engine state input).delivered = some delivered) :
    Step config (impl.transitions.view engine) delivered
      (impl.transitions.view (impl.readInstruction engine state input).engine) :=
  Instructions.delivered_refines correct.transitions config (state.withEngine engine) input delivered valid reachable taken

theorem StreamingObligations.instruction_bounded {σ φ π χ ψ δ : Type} {trust : SetupTrust}
    {impl : StreamingEngine σ φ π χ ψ δ} (correct : StreamingObligations trust impl)
    (engine : σ) (state : Instructions.Cursor χ) (input : Bytes)
    (safe : Qpack.Streaming.Bounded state.limits (impl.elements.view state.parser)) :
    Qpack.Streaming.Bounded state.limits
      (impl.elements.view (impl.readInstruction engine state input).cursor.parser) :=
  Instructions.feed_bounded _ _ correct.elements (state.withEngine engine) input safe

theorem data_read_source {σ δ : Type} {impl : Engine σ} {reader : DataReader σ δ}
    (correct : DataReadObligations impl reader) (engine : σ) (state : δ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (reader.feed engine state input).rest := by
  rw [(correct.feed engine state input).2.2.1]
  exact DataIngress.feed_source _ _ _

theorem data_read_step {σ δ : Type} {impl : Engine σ} {reader : DataReader σ δ}
    (correct : DataReadObligations impl reader) (engine : σ) (state : δ) (input : Bytes) (event : Event)
    (delivered : (reader.feed engine state input).delivered = some event) :
    impl.step engine event = some (reader.feed engine state input).engine := by
  rw [(correct.feed engine state input).2.2.2] at delivered
  rw [(correct.feed engine state input).1]
  exact DataIngress.delivered_step delivered

namespace StreamingExamples

def request : Stream := { kind := .request, isLocal := false }
def state : Connection := putStream Examples.fresh 0 request

def bodyRow : Stream :=
  { kind := .request, isLocal := true,
    receiving := { phase := .body }, requestFields := [⟨ascii ":method", ascii "GET", false⟩] }
def bodyState : Connection := putStream Examples.fresh 0 bodyRow

/-- The transition fragment uses the actual semantic receive operations.
It exercises byte admission and truncation; it is not a complete engine. -/
noncomputable def receiveFragment (state : Connection) : Event → Option Connection
  | .dataChunk id bytes => some (receiveFrame Examples.config state id (.data bytes) false false false)
  | .malformed id fault => some (faultResult Examples.config state id fault false)
  | .finish id => some (receiveFinish Examples.config state id)
  | _ => none

noncomputable def receiver (upperRoom : Nat) : Engine Connection where
  start := initial
  supports _ := True
  capacity := fun _ => ⟨10, upperRoom, 0, 10, 10, upperRoom⟩
  prepare := fun state event => (receiveFragment state event).map fun next =>
    { lowerAdded := next.lower.drop state.lower.length,
      upperAdded := next.upper.drop state.upper.length }
  commit := fun state event => (receiveFragment state event).getD state
  write := fun _ _ => .unencodable
  drive := fun _ _ _ => none
  view := id

def cursor : DataIngress.State Connection :=
  ⟨bodyState, 0, 0, 1, Http3Spec.Streaming.FrameReader.payloadState 0 3, false⟩

theorem body_ready : DataReady bodyState 0 := by
  simp [DataReady, bodyState, putStream, bodyRow, PushReady]

theorem body_chunk (bytes : Bytes) : receiveFrame Examples.config bodyState 0 (.data bytes) false false false =
    emit (putStream bodyState 0 { bodyRow with receiving := { bodyRow.receiving with content := bytes.length } })
      [] [.data 0 bytes] := by
  simp [receiveFrame, bodyState, putStream, bodyRow, placementError, Frame.sec,
    PushReady, processFrame, messageData, LengthApplies]

example : (DataIngress.feed (receiver 2) cursor [11, 22, 33, 7]).rest = [22, 33, 7] ∧
    (DataIngress.feed (receiver 2) cursor [11, 22, 33, 7]).state.engine.upper = [.data 0 [11]] ∧
    (DataIngress.feed (receiver 2) cursor [11, 22, 33, 7]).state.parser =
      Http3Spec.Streaming.FrameReader.payloadState 0 2 := by
  simp only [DataIngress.feed, cursor, receiver, id_eq, body_ready, not_true_eq_false, ite_false]
  simp only [Engine.step, Engine.submit, receiveFragment, body_chunk]
  simp [Output.reserve, Output.applicationItems, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.Mandatory, Output.upper,
    Output.deferred, outstandingStorage, bodyState, putStream, Examples.fresh,
    initial, Http3Spec.Streaming.FrameReader.feed, Http3Spec.Streaming.FrameReader.payloadState,
    Http3Spec.Streaming.FrameReader.take, Http3Spec.Streaming.keepsPayload, Http3Spec.FrameType.data, emit]

/-- One output unit cannot own a descriptor plus one data byte. The byte
prefix and parser cursor both stay at the provider on this failed reservation. -/
theorem noRoom_retains : (DataIngress.feed (receiver 1) cursor [11, 22, 33]).state = cursor ∧
    (DataIngress.feed (receiver 1) cursor [11, 22, 33]).rest = [11, 22, 33] := by
  simp only [DataIngress.feed, cursor, receiver, id_eq, body_ready, not_true_eq_false, ite_false]
  simp only [Engine.step, Engine.submit, receiveFragment, body_chunk]
  simp [Output.reserve, Output.applicationItems, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.Mandatory, Output.upper,
    Output.deferred, outstandingStorage, bodyState, putStream, Examples.fresh,
    initial, Http3Spec.Streaming.FrameReader.feed, Http3Spec.Streaming.FrameReader.payloadState,
    Http3Spec.Streaming.keepsPayload, Http3Spec.FrameType.data, emit]

example : DataReadObligations (receiver 1) (referenceDataReader (receiver 1)) :=
  referenceDataReader_meets _

/-- Another stream or world turn may change the connection between reads.
The cursor must neither restore an old outlet nor lose that intervening work. -/
def intervening : Connection := { bodyState with upper := [.complete 4] }

example : ((referenceDataReader (receiver 3)).feed intervening (cursor.withEngine ()) [11]).engine.upper =
    [.complete 4, .data 0 [11]] := by
  simp [referenceDataReader, DataIngress.State.withEngine, DataIngress.feed, receiver,
    Engine.step, Engine.submit, receiveFragment, cursor, intervening, bodyState,
    bodyRow, DataReady, PushReady, putStream, receiveFrame, placementError, Frame.sec,
    processFrame, messageData, LengthApplies, emit, Output.reserve, Output.applicationItems, Output.upper,
    Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.Mandatory, Output.deferred,
    outstandingStorage, Examples.fresh, initial,
    Http3Spec.Streaming.FrameReader.feed, Http3Spec.Streaming.FrameReader.payloadState,
    Http3Spec.Streaming.FrameReader.take, Http3Spec.Streaming.keepsPayload, Http3Spec.FrameType.data]

/-- Epoch checks inspect the current global state, even when a cursor was
created before an early-data rollback. No offered byte or new state is lost. -/
example : let current := { intervening with epoch := 1 }
    let result := (referenceDataReader (receiver 3)).feed current (cursor.withEngine ()) [11]
    result.engine = current ∧ result.rest = [11] ∧ result.cursor = cursor.withEngine () := by
  simp [referenceDataReader, DataIngress.feed, DataIngress.State.withEngine, cursor,
    receiver, intervening, bodyState, Examples.fresh, initial]

/-- Incorrectly consuming a backpressured offer does not satisfy the byte
contract, even when the parser and semantic state appear unchanged. -/
noncomputable def losesOffer : DataReader Connection DataIngress.Cursor :=
  { referenceDataReader (receiver 1) with feed := fun engine state _ => ⟨engine, state, [], none⟩ }

example : ¬ DataReadObligations (receiver 1) losesOffer := by
  intro correct
  have rest := (correct.feed bodyState (cursor.withEngine ()) [11, 22, 33]).2.2.1
  change [] = (DataIngress.feed (receiver 1) cursor [11, 22, 33]).rest at rest
  rw [noRoom_retains.2] at rest
  cases rest

example : (DataIngress.start (receiver 1) bodyState 0 1
    (Http3Spec.Streaming.FrameReader.headerDone (some 0) 3)).map
      (fun state => (state.parser, state.engine.upper)) =
    some (Http3Spec.Streaming.FrameReader.payloadState 0 3, [.data 0 []]) := by
  simp only [DataIngress.start, Http3Spec.Streaming.FrameReader.headerDone, receiver,
    id_eq, body_ready, Engine.step, Engine.submit, receiveFragment, body_chunk]
  simp [Output.reserve, Output.applicationItems, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.Mandatory, Output.upper, Output.deferred, outstandingStorage,
    bodyState, putStream, Examples.fresh, initial, emit, Http3Spec.Streaming.FrameReader.take,
    Http3Spec.Streaming.FrameReader.payloadState]

/-- A completed prefix remains provisional. FIN with two payload bytes
missing is H3_FRAME_ERROR, and that mandatory error can itself be backpressured. -/
noncomputable def receivedPrefix : DataIngress.State Connection :=
  (DataIngress.feed (receiver 2) cursor [11, 22, 33]).state

example : (DataIngress.finish (receiver 4) receivedPrefix).map (fun state => state.engine.closed) = some true := by
  simp only [receivedPrefix, DataIngress.feed, cursor, receiver, id_eq, body_ready,
    not_true_eq_false, ite_false]
  simp only [Engine.step, Engine.submit, receiveFragment, body_chunk]
  simp [DataIngress.finish, Engine.step, Engine.submit,
    Output.reserve, Output.applicationItems, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.Mandatory, List.filter_cons, Output.lower, Output.upper, Output.deferred, outstandingStorage,
    bodyState, putStream, Examples.fresh, initial, Http3Spec.Streaming.FrameReader.feed,
    Http3Spec.Streaming.FrameReader.payloadState, Http3Spec.Streaming.FrameReader.take,
    Http3Spec.Streaming.FrameReader.finish, Http3Spec.Streaming.keepsPayload,
    Http3Spec.FrameType.data, emit, faultResult, connectionError]

example : DataIngress.finish (receiver 2) receivedPrefix = none := by
  simp only [receivedPrefix, DataIngress.feed, cursor, receiver, id_eq, body_ready,
    not_true_eq_false, ite_false]
  simp only [Engine.step, Engine.submit, receiveFragment, body_chunk]
  simp [DataIngress.finish, Engine.step, Engine.submit,
    Output.reserve, Output.applicationItems, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.Mandatory, List.filter_cons, Output.lower, Output.upper, Output.deferred, outstandingStorage,
    bodyState, putStream, Examples.fresh, initial, Http3Spec.Streaming.FrameReader.feed,
    Http3Spec.Streaming.FrameReader.payloadState, Http3Spec.Streaming.FrameReader.take,
    Http3Spec.Streaming.FrameReader.finish, Http3Spec.Streaming.keepsPayload,
    Http3Spec.FrameType.data, emit, faultResult, connectionError]

def blockedCursor : DataIngress.State Connection :=
  { cursor with engine := putStream Examples.fresh 0 { bodyRow with pending := [.frame (.headers unread)] } }

example : (DataIngress.feed (receiver 100) blockedCursor [11]).rest = [11] ∧
    (DataIngress.feed (receiver 100) blockedCursor [11]).state = blockedCursor := by
  have blocked : ¬ DataReady ((receiver 100).view blockedCursor.engine) blockedCursor.stream := by
    simp [DataReady, blockedCursor, receiver, cursor, putStream]
  exact (DataIngress.blocked_retains _ _ _ blocked).symm

example : (DataIngress.feed (receiver 100) { cursor with epoch := 1 } [11]).rest = [11] :=
  (DataIngress.stale_retains _ _ _ (by decide)).2

example : readNext ⟨Qpack.floorLimits, keepAll⟩ Examples.config state 0
    [0x40, 0, 0x40, 3, 11, 22, 33, 7] =
      .input (frameInput ⟨Qpack.floorLimits, keepAll⟩ Examples.config state 0 request
        ⟨0, [11, 22, 33]⟩) [7] := by
  exact streamed_frame_read Http3Spec.Streaming.FrameReader.Examples.dataRun _ _ _ _ _
    (by simp [state, putStream]) rfl rfl [7]

/-- A truncated DATA body has no complete frame witness, while the incremental
reader may already have delivered a prefix. FIN still reports H3_FRAME_ERROR. -/
example : readNext ⟨Qpack.floorLimits, keepAll⟩ Examples.config state 0 [0, 3, 11] = .more := by
  rfl

example : finishInput state 0 [0, 3, 11] = .malformed 0 ⟨.frame, .connection⟩ := by
  rfl

example : ¬ Nonempty (Http3Spec.Streaming.FrameReader.CompletedRun 2 [0, 3, 11] ⟨0, [11]⟩) := by
  rintro ⟨run⟩
  have impossible := run.meaning []
  change (none : Option (Http3Spec.RawFrame × Bytes)) = some _ at impossible
  cases impossible

end StreamingExamples

#print axioms streamed_frame_read
#print axioms streamed_section_input
#print axioms streamed_frame_chunking
#print axioms DataIngress.feed_source
#print axioms DataIngress.feed_bounded
#print axioms DataIngress.delivered_refines
#print axioms DataIngress.successful_payload
#print axioms referenceDataReader_meets
#print axioms data_read_source
#print axioms data_read_step

end Http3Engine.Interface
