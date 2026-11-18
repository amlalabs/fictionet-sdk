import Http3EngineSpec

/-!
Actual incremental QPACK instruction admission. RFC 9204 sections 2.1.3,
4.2, 4.3 and 4.4; RFC 9114 section 6.2.

The reader's strings use the allowance derived from advertised table capacity.
Partial instructions occupy its one bounded workspace. Completion borrows the
last input prefix until the engine reserves every mandatory effect. A failed
reservation transfers neither that prefix nor its parser continuation. Credit
remains the stream provider's responsibility.
-/

namespace Http3Engine.Interface.Instructions

def mode : Qpack.CriticalStream → Qpack.Streaming.Mode
  | .encoder => .encoder
  | .decoder => .decoder

def fault : Qpack.CriticalStream → Fault
  | .encoder => ⟨.encoderStream, .connection⟩
  | .decoder => ⟨.decoderStream, .connection⟩

structure State (σ χ : Type) where
  engine : σ
  stream : Nat
  epoch : Nat
  direction : Qpack.CriticalStream
  limits : Qpack.Limits
  parser : χ
  boundary : Bool := true
  ended : Bool := false

/-- The unit engine field is erased from the runtime cursor. The bundled
state remains a convenient reference for the component proofs below. -/
abbrev Cursor (χ : Type) := State Unit χ

def State.withEngine {σ τ χ : Type} (state : State σ χ) (engine : τ) : State τ χ :=
  ⟨engine, state.stream, state.epoch, state.direction, state.limits, state.parser, state.boundary, state.ended⟩

def start {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (adapter : Adapter) (config : Config) (engine : σ) (stream : Nat) : Option (State σ χ) := do
  if (impl.view engine).closed || (impl.view engine).restartPending.isSome then none else
  let row ← (impl.view engine).streams stream
  if !row.receivingOpen then none else
  let direction ← match row.kind with
    | .encoder => some Qpack.CriticalStream.encoder
    | .decoder => some Qpack.CriticalStream.decoder
    | _ => none
  let limits := match direction with
    | .encoder => adapter.encoderLimits config
    | .decoder => adapter.decoderLimits
  some ⟨engine, stream, (impl.view engine).epoch, direction, limits,
    reader.start (mode direction), true, false⟩

structure Result (σ χ : Type) where
  state : State σ χ
  rest : Bytes
  delivered : Option Event := none

def event (stream : Nat) (direction : Qpack.CriticalStream) (out : Qpack.Streaming.Output) : Event :=
  match direction, out with
  | .encoder, .encoder instruction => .encoder stream instruction
  | .decoder, .decoder instruction => .decoder stream instruction
  | _, _ => .malformed stream (fault direction)

/-- Complete results go through the same gate as every other engine event.
On backpressure the caller retains the whole offered suffix, including the
bytes which would have completed the instruction. This is not a peer refusal. -/
def offer {σ χ : Type} (impl : Engine σ) (state : State σ χ) (input rest : Bytes)
    (parser : χ) (terminal : Bool) (nextEvent : Event) : Result σ χ :=
  match impl.step state.engine nextEvent with
  | none => ⟨state, input, none⟩
  | some next => ⟨{ state with engine := next, parser, boundary := !terminal, ended := terminal },
      rest, some nextEvent⟩

def consume {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input : Bytes) (parsed : χ × Bytes) :
    Except Qpack.Fail Qpack.Streaming.Output → Result σ χ
    | .error .truncated =>
      ⟨{ state with parser := parsed.1, boundary := state.boundary && (input.length == parsed.2.length) },
        parsed.2, none⟩
    | .error _ => offer impl state input parsed.2 parsed.1 true (.malformed state.stream (fault state.direction))
    | .ok out =>
      offer impl state input parsed.2 (reader.start (mode state.direction)) false
        (event state.stream state.direction out)

def feed {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input : Bytes) : Result σ χ :=
  if state.ended || state.epoch != (impl.view state.engine).epoch || (impl.view state.engine).closed ||
      (impl.view state.engine).restartPending.isSome then
    ⟨state, input, none⟩
  else
    let parsed := reader.feed state.limits state.parser input
    consume impl reader state input parsed (reader.finish parsed.1)

theorem offer_context {σ χ : Type} (impl : Engine σ) (state : State σ χ) (input rest : Bytes)
    (parser : χ) (terminal : Bool) (nextEvent : Event) :
    let next := (offer impl state input rest parser terminal nextEvent).state
    (next.stream, next.epoch, next.direction, next.limits) =
      (state.stream, state.epoch, state.direction, state.limits) := by
  unfold offer
  split <;> rfl

theorem consume_context {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input : Bytes) (parsed : χ × Bytes)
    (observed : Except Qpack.Fail Qpack.Streaming.Output) :
    let next := (consume impl reader state input parsed observed).state
    (next.stream, next.epoch, next.direction, next.limits) =
      (state.stream, state.epoch, state.direction, state.limits) := by
  cases observed with
  | error failure =>
    cases failure <;> first | rfl | exact offer_context _ _ _ _ _ _ _
  | ok out => exact offer_context _ _ _ _ _ _ _

theorem feed_context {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input : Bytes) :
    let next := (feed impl reader state input).state
    (next.stream, next.epoch, next.direction, next.limits) =
      (state.stream, state.epoch, state.direction, state.limits) := by
  unfold feed
  split
  · rfl
  · exact consume_context _ _ _ _ _ _

/-- The driver offers FIN after earlier source suffixes have been consumed
or abandoned; a backpressured suffix still precedes FIN. At an instruction
boundary FIN closes a critical stream. Inside an instruction it detects a
QPACK stream error. Both have connection scope. A completed result must be
admitted before FIN, so FIN cannot overwrite an occupied result slot. -/
def finish {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) : Option (State σ χ) :=
  if state.ended || state.epoch != (impl.view state.engine).epoch || (impl.view state.engine).closed ||
      (impl.view state.engine).restartPending.isSome then none else
  match reader.finish state.parser with
  | .ok _ => none
  | .error _ =>
    let nextEvent := if state.boundary then Event.finish state.stream
      else .malformed state.stream (fault state.direction)
    (impl.step state.engine nextEvent).map fun next => { state with engine := next, ended := true }

theorem finish_step {σ χ : Type} {impl : Engine σ} {reader : Qpack.Streaming.Reader χ}
    {state next : State σ χ} (taken : finish impl reader state = some next) :
    impl.step state.engine (if state.boundary then Event.finish state.stream
      else .malformed state.stream (fault state.direction)) = some next.engine ∧ next.ended = true := by
  unfold finish at taken
  split at taken
  · cases taken
  · cases observed : reader.finish state.parser with
    | ok out => simp [observed] at taken
    | error failure =>
      simp only [observed] at taken
      cases stepped : impl.step state.engine (if state.boundary then Event.finish state.stream
        else .malformed state.stream (fault state.direction)) with
      | none => simp [stepped] at taken
      | some after =>
        simp only [stepped, Option.map_some, Option.some.injEq] at taken
        subst next
        exact ⟨rfl, rfl⟩

theorem offer_step {σ χ : Type} {impl : Engine σ} {state : State σ χ}
    {input rest : Bytes} {parser : χ} {terminal : Bool} {nextEvent delivered : Event}
    (taken : (offer impl state input rest parser terminal nextEvent).delivered = some delivered) :
    impl.step state.engine delivered =
      some (offer impl state input rest parser terminal nextEvent).state.engine := by
  unfold offer at taken
  cases stepped : impl.step state.engine nextEvent with
  | none => simp [stepped] at taken
  | some next =>
    simp only [stepped, Option.some.injEq] at taken
    subst delivered
    simp [offer, stepped]

theorem consume_step {σ χ : Type} {impl : Engine σ} {reader : Qpack.Streaming.Reader χ}
    {state : State σ χ} {input : Bytes} {parsed : χ × Bytes}
    {observed : Except Qpack.Fail Qpack.Streaming.Output} {delivered : Event}
    (taken : (consume impl reader state input parsed observed).delivered = some delivered) :
    impl.step state.engine delivered = some (consume impl reader state input parsed observed).state.engine := by
  cases observed with
  | error failure =>
    cases failure <;> first | cases taken | exact offer_step taken
  | ok out => exact offer_step taken

theorem delivered_step {σ χ : Type} {impl : Engine σ} {reader : Qpack.Streaming.Reader χ}
    {state : State σ χ} {input : Bytes} {delivered : Event}
    (taken : (feed impl reader state input).delivered = some delivered) :
    impl.step state.engine delivered = some (feed impl reader state input).state.engine := by
  unfold feed at taken ⊢
  split at taken
  · cases taken
  · rename_i active
    rw [ite_eq_right active]
    exact consume_step taken

theorem offer_source {σ χ : Type} (impl : Engine σ) (state : State σ χ) (input rest : Bytes)
    (parser : χ) (terminal : Bool) (nextEvent : Event)
    (source : ∃ consumed, input = consumed ++ rest) :
    ∃ consumed, input = consumed ++ (offer impl state input rest parser terminal nextEvent).rest := by
  cases stepped : impl.step state.engine nextEvent with
  | none => simp only [offer, stepped]; exact ⟨[], rfl⟩
  | some next => simp only [offer, stepped]; exact source

theorem consume_source {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input : Bytes) (parsed : χ × Bytes)
    (observed : Except Qpack.Fail Qpack.Streaming.Output)
    (source : ∃ consumed, input = consumed ++ parsed.2) :
    ∃ consumed, input = consumed ++ (consume impl reader state input parsed observed).rest := by
  cases observed with
  | error failure =>
    cases failure <;> simp only [consume]
    all_goals first | exact source | exact offer_source _ _ _ _ _ _ _ source
  | ok out => exact offer_source _ _ _ _ _ _ _ source

theorem feed_source {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed impl reader state input).rest := by
  have source : ∃ consumed, input = consumed ++ (reader.feed state.limits state.parser input).2 := by
    rw [(correct.feed _ _ _).2]
    exact Qpack.Streaming.feed_suffix _ _ _
  unfold feed
  split
  · exact ⟨[], rfl⟩
  · exact consume_source _ _ _ _ _ _ source

theorem offer_retains {σ χ : Type} {impl : Engine σ} {state : State σ χ}
    {input rest : Bytes} {parser : χ} {terminal : Bool} {nextEvent : Event}
    (blocked : impl.step state.engine nextEvent = none) :
    offer impl state input rest parser terminal nextEvent = ⟨state, input, none⟩ := by
  simp [offer, blocked]

theorem stale_retains {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input : Bytes) (stale : state.epoch ≠ (impl.view state.engine).epoch) :
    feed impl reader state input = ⟨state, input, none⟩ := by
  simp [feed, stale]

theorem restart_retains {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input : Bytes)
    (barrier : (impl.view state.engine).restartPending.isSome = true) :
    feed impl reader state input = ⟨state, input, none⟩ := by
  simp [feed, barrier]

theorem delivered_refines {σ χ : Type} {impl : Engine σ} {reader : Qpack.Streaming.Reader χ}
    {trust : SetupTrust} (ob : Obligations trust impl) (config : Config) (state : State σ χ)
    (input : Bytes) (delivered : Event) (valid : ConfigValid config)
    (reachable : impl.Reachable trust config state.engine)
    (taken : (feed impl reader state input).delivered = some delivered) :
    Step config (impl.view state.engine) delivered (impl.view (feed impl reader state input).state.engine) :=
  ob.stepSound config _ delivered _ valid reachable (delivered_step taken)

theorem offer_bounded {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (state : State σ χ) (input rest : Bytes) (parser : χ) (terminal : Bool) (nextEvent : Event)
    (old : Qpack.Streaming.Bounded state.limits (reader.view state.parser))
    (new : Qpack.Streaming.Bounded state.limits (reader.view parser)) :
    Qpack.Streaming.Bounded state.limits
      (reader.view (offer impl state input rest parser terminal nextEvent).state.parser) := by
  cases stepped : impl.step state.engine nextEvent with
  | none => simpa only [offer, stepped] using old
  | some next => simpa only [offer, stepped] using new

theorem feed_bounded {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input : Bytes)
    (safe : Qpack.Streaming.Bounded state.limits (reader.view state.parser)) :
    Qpack.Streaming.Bounded state.limits (reader.view (feed impl reader state input).state.parser) := by
  have parsedSafe : Qpack.Streaming.Bounded state.limits
      (reader.view (reader.feed state.limits state.parser input).1) := by
    rw [(correct.feed _ _ _).1]
    exact Qpack.Streaming.feed_bounded _ _ _ safe
  have resetSafe : Qpack.Streaming.Bounded state.limits (reader.view (reader.start (mode state.direction))) := by
    rw [correct.start]
    exact ⟨trivial, trivial, trivial⟩
  unfold feed
  split
  · exact safe
  · dsimp only
    cases observed : reader.finish (reader.feed state.limits state.parser input).1 with
    | error failure =>
      cases failure <;> simp only [consume]
      all_goals first | exact parsedSafe | exact offer_bounded _ _ _ _ _ _ _ _ safe parsedSafe
    | ok out => exact offer_bounded _ _ _ _ _ _ _ _ safe resetSafe

/-- A call that has not delivered an instruction extends the exact parser
continuation, or retains it unchanged under admission backpressure. This is
the induction law for fragmented input; the consumed bytes are ghost data. -/
theorem feed_trace {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input : Bytes)
    (waiting : (feed impl reader state input).delivered = none) :
    ∃ consumed, input = consumed ++ (feed impl reader state input).rest ∧
      ∀ future, Qpack.Streaming.resume state.limits (reader.view state.parser) (consumed ++ future) =
        Qpack.Streaming.resume state.limits (reader.view (feed impl reader state input).state.parser) future := by
  unfold feed at waiting ⊢
  split at waiting
  · rename_i inactive
    simp only [ite_eq_left inactive]
    exact ⟨[], rfl, fun _ => rfl⟩
  · rename_i active
    simp only [ite_eq_right active]
    dsimp only at waiting ⊢
    cases observed : reader.finish (reader.feed state.limits state.parser input).1 with
    | error failure =>
      cases failure
      case truncated =>
        simp only [observed, consume] at waiting ⊢
        rw [(correct.feed _ _ _).1, (correct.feed _ _ _).2]
        exact Qpack.Streaming.feed_trace _ _ _
      all_goals
        simp only [observed, consume, offer] at waiting ⊢
        cases stepped : impl.step state.engine (.malformed state.stream (fault state.direction)) with
        | none => exact ⟨[], rfl, fun _ => rfl⟩
        | some next => simp [stepped] at waiting
    | ok out =>
      simp only [observed, consume, offer] at waiting ⊢
      cases stepped : impl.step state.engine (event state.stream state.direction out) with
      | none => exact ⟨[], rfl, fun _ => rfl⟩
      | some next => simp [stepped] at waiting

/-- The logical history is used only to relate a live cursor to the batch
parser. It is not part of State and cannot grow the runtime workspace. -/
def PrefixMeaning (limits : Qpack.Limits) (direction : Qpack.CriticalStream)
    (history : Bytes) (parser : Qpack.Streaming.State) : Prop :=
  ∀ future, Qpack.Streaming.resume limits (.head (mode direction)) (history ++ future) =
    Qpack.Streaming.resume limits parser future

theorem prefix_empty (limits : Qpack.Limits) (direction : Qpack.CriticalStream) :
    PrefixMeaning limits direction [] (.head (mode direction)) := fun _ => rfl

theorem start_cursor {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (adapter : Adapter) (config : Config)
    (engine : σ) (stream : Nat) (state : State σ χ)
    (started : start impl reader adapter config engine stream = some state) :
    reader.view state.parser = .head (mode state.direction) := by
  unfold start at started
  split at started
  · cases started
  · cases found : (impl.view engine).streams stream with
    | none => simp [found] at started
    | some row =>
      cases reading : row.receivingOpen with
      | false => simp [found, reading] at started
      | true =>
        cases typed : row.kind <;> simp [found, reading, typed] at started
        all_goals cases started; exact correct.start _

theorem start_bounded {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (adapter : Adapter) (config : Config)
    (engine : σ) (stream : Nat) (state : State σ χ)
    (started : start impl reader adapter config engine stream = some state) :
    Qpack.Streaming.Bounded state.limits (reader.view state.parser) := by
  rw [start_cursor impl reader correct adapter config engine stream state started]
  exact ⟨trivial, trivial, trivial⟩

theorem feed_prefix {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input history : Bytes)
    (meaning : PrefixMeaning state.limits state.direction history (reader.view state.parser))
    (waiting : (feed impl reader state input).delivered = none) :
    ∃ consumed, input = consumed ++ (feed impl reader state input).rest ∧
      PrefixMeaning state.limits state.direction (history ++ consumed)
        (reader.view (feed impl reader state input).state.parser) := by
  obtain ⟨consumed, source, trace⟩ := feed_trace impl reader correct state input waiting
  refine ⟨consumed, source, ?_⟩
  intro future
  rw [List.append_assoc, meaning]
  exact trace future

/-- Ghost history of actual instruction-ingress calls. It records the exact
transferred prefix; it neither asserts a parser meaning nor constrains an
implementation's future result. Backpressured calls can add only the empty
prefix because their returned suffix is the entire offer. -/
inductive Reading {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (origin : State σ χ) : Bytes → State σ χ → Prop where
  | initial (cursor : reader.view origin.parser = .head (mode origin.direction)) :
      Reading impl reader origin [] origin
  | more {history state input consumed}
      (previous : Reading impl reader origin history state)
      (waiting : (feed impl reader state input).delivered = none)
      (source : input = consumed ++ (feed impl reader state input).rest) :
      Reading impl reader origin (history ++ consumed) (feed impl reader state input).state

theorem Reading.meaning {σ χ : Type} {impl : Engine σ} {reader : Qpack.Streaming.Reader χ}
    (correct : Qpack.Streaming.ReaderObligations reader) {origin state : State σ χ} {history : Bytes}
    (run : Reading impl reader origin history state) :
    origin.limits = state.limits ∧ origin.direction = state.direction ∧
      PrefixMeaning origin.limits origin.direction history (reader.view state.parser) := by
  induction run with
  | initial cursor =>
    refine ⟨rfl, rfl, ?_⟩
    rw [cursor]
    exact prefix_empty _ _
  | @more history state input consumed previous waiting source ih =>
    have current : PrefixMeaning state.limits state.direction history (reader.view state.parser) := by
      simpa only [← ih.1, ← ih.2.1] using ih.2.2
    obtain ⟨actual, actualSource, meaning⟩ := feed_prefix impl reader correct state input history current waiting
    have equal : actual = consumed := List.append_cancel_right (actualSource.symm.trans source)
    subst actual
    have context := feed_context impl reader state input
    have limits := congrArg (fun value => value.2.2.2) context
    have direction := congrArg (fun value => value.2.2.1) context
    refine ⟨ih.1.trans limits.symm, ih.2.1.trans direction.symm, ?_⟩
    simpa only [← ih.1, ← ih.2.1] using meaning

theorem complete_meaning {σ χ : Type} (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input history : Bytes)
    (meaning : PrefixMeaning state.limits state.direction history (reader.view state.parser))
    (out : Qpack.Streaming.Output)
    (complete : reader.finish (reader.feed state.limits state.parser input).1 = .ok out) :
    ∃ consumed, input = consumed ++ (reader.feed state.limits state.parser input).2 ∧
      ∀ future, Qpack.Streaming.read state.limits (mode state.direction)
          (history ++ consumed ++ future) = .ok (out, future) := by
  obtain ⟨consumed, source, trace⟩ := Qpack.Streaming.feed_trace state.limits (reader.view state.parser) input
  rw [← (correct.feed _ _ _).2] at source
  have done : reader.view (reader.feed state.limits state.parser input).1 = .done out := by
    rw [correct.finish] at complete
    cases parser : reader.view (reader.feed state.limits state.parser input).1 <;>
      simp [parser, Qpack.Streaming.finish] at complete
    subst out
    rfl
  refine ⟨consumed, source, ?_⟩
  intro future
  unfold Qpack.Streaming.read
  rw [← Qpack.Streaming.feed_observe]
  rw [List.append_assoc, meaning, trace, ← (correct.feed _ _ _).1, done]
  rfl

theorem Reading.complete {σ χ : Type} {impl : Engine σ} {reader : Qpack.Streaming.Reader χ}
    (correct : Qpack.Streaming.ReaderObligations reader) {origin state : State σ χ} {history input : Bytes}
    (run : Reading impl reader origin history state) (out : Qpack.Streaming.Output)
    (complete : reader.finish (reader.feed state.limits state.parser input).1 = .ok out) :
    ∃ consumed, input = consumed ++ (reader.feed state.limits state.parser input).2 ∧
      ∀ future, Qpack.Streaming.read origin.limits (mode origin.direction)
        (history ++ consumed ++ future) = .ok (out, future) := by
  obtain ⟨limits, direction, meaning⟩ := run.meaning correct
  have current : PrefixMeaning state.limits state.direction history (reader.view state.parser) := by
    simpa only [limits, direction] using meaning
  simpa only [limits, direction] using complete_meaning reader correct state input history current out complete

theorem encoder_read {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input history : Bytes)
    (adapter : Adapter) (config : Config) (row : Stream) (instruction : EncoderInstr)
    (direction : state.direction = .encoder) (limits : state.limits = adapter.encoderLimits config)
    (found : (impl.view state.engine).streams state.stream = some row)
    (reading : row.receivingOpen = true) (typed : row.kind = .encoder)
    (meaning : PrefixMeaning state.limits state.direction history (reader.view state.parser))
    (complete : reader.finish (reader.feed state.limits state.parser input).1 = .ok (.encoder instruction)) :
    ∃ consumed, input = consumed ++ (reader.feed state.limits state.parser input).2 ∧
      ∀ future, readNext adapter config (impl.view state.engine) state.stream (history ++ consumed ++ future) =
        .input (.encoder state.stream instruction) future := by
  obtain ⟨consumed, source, parse⟩ := complete_meaning reader correct state input history meaning _ complete
  refine ⟨consumed, source, ?_⟩
  intro future
  have decoded := parse future
  rw [direction, limits] at decoded
  simp only [mode, Qpack.Streaming.read_encoder] at decoded
  have actual : Qpack.parseEncoderInstr (adapter.encoderLimits config) (history ++ consumed ++ future) =
      .ok (instruction, future) := by
    cases parsed : Qpack.parseEncoderInstr (adapter.encoderLimits config) (history ++ consumed ++ future) with
    | error failure =>
      simp only [Qpack.Streaming.mapResult, parsed] at decoded
      cases decoded
    | ok pair =>
      rcases pair with ⟨value, rest⟩
      simp only [parsed, Qpack.Streaming.mapResult, Except.ok.injEq, Prod.mk.injEq,
        Qpack.Streaming.Output.encoder.injEq] at decoded
      rcases decoded with ⟨rfl, rfl⟩
      rfl
  cases bytes : history ++ consumed ++ future with
  | nil => simp [bytes, Qpack.parseEncoderInstr] at actual
  | cons first rest =>
    rw [bytes] at actual
    simp [readNext, found, reading, typed, actual]

theorem decoder_read {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input history : Bytes)
    (adapter : Adapter) (config : Config) (row : Stream) (instruction : DecoderInstr)
    (direction : state.direction = .decoder) (limits : state.limits = adapter.decoderLimits)
    (found : (impl.view state.engine).streams state.stream = some row)
    (reading : row.receivingOpen = true) (typed : row.kind = .decoder)
    (meaning : PrefixMeaning state.limits state.direction history (reader.view state.parser))
    (complete : reader.finish (reader.feed state.limits state.parser input).1 = .ok (.decoder instruction)) :
    ∃ consumed, input = consumed ++ (reader.feed state.limits state.parser input).2 ∧
      ∀ future, readNext adapter config (impl.view state.engine) state.stream (history ++ consumed ++ future) =
        .input (.decoder state.stream instruction) future := by
  obtain ⟨consumed, source, parse⟩ := complete_meaning reader correct state input history meaning _ complete
  refine ⟨consumed, source, ?_⟩
  intro future
  have decoded := parse future
  rw [direction, limits] at decoded
  simp only [mode, Qpack.Streaming.read_decoder] at decoded
  have actual : Qpack.parseDecoderInstr adapter.decoderLimits (history ++ consumed ++ future) =
      .ok (instruction, future) := by
    cases parsed : Qpack.parseDecoderInstr adapter.decoderLimits (history ++ consumed ++ future) with
    | error failure =>
      simp only [Qpack.Streaming.mapResult, parsed] at decoded
      cases decoded
    | ok pair =>
      rcases pair with ⟨value, rest⟩
      simp only [parsed, Qpack.Streaming.mapResult, Except.ok.injEq, Prod.mk.injEq,
        Qpack.Streaming.Output.decoder.injEq] at decoded
      rcases decoded with ⟨rfl, rfl⟩
      rfl
  cases bytes : history ++ consumed ++ future with
  | nil => simp [bytes, Qpack.parseDecoderInstr] at actual
  | cons first rest =>
    rw [bytes] at actual
    simp [readNext, found, reading, typed, actual]

/-- Every decoder instruction the incremental reader completes is in the
machine domain (`InDomain`): it is exactly what `readNext` would deliver for
the same octets (`decoder_read`), and `readNext` delivers only events in the
domain (`readNext_inDomain`). -/
theorem decoder_read_inDomain {σ χ : Type} (impl : Engine σ) (reader : Qpack.Streaming.Reader χ)
    (correct : Qpack.Streaming.ReaderObligations reader) (state : State σ χ) (input history : Bytes)
    (adapter : Adapter) (config : Config) (row : Stream) (instruction : DecoderInstr)
    (direction : state.direction = .decoder) (limits : state.limits = adapter.decoderLimits)
    (found : (impl.view state.engine).streams state.stream = some row)
    (reading : row.receivingOpen = true) (typed : row.kind = .decoder)
    (meaning : PrefixMeaning state.limits state.direction history (reader.view state.parser))
    (complete : reader.finish (reader.feed state.limits state.parser input).1 = .ok (.decoder instruction)) :
    InDomain (.decoder state.stream instruction) := by
  obtain ⟨_, _, read⟩ := decoder_read impl reader correct state input history adapter config row instruction
    direction limits found reading typed meaning complete
  exact readNext_inDomain (read [])

namespace Examples

def connection : Connection :=
  putStream (putStream { Http3Engine.Examples.fresh with peerEncoder := some 3, peerDecoder := some 7 }
    3 { kind := .encoder, isLocal := false, sendingOpen := false })
    7 { kind := .decoder, isLocal := false, sendingOpen := false }

noncomputable def next (state : Connection) : Event → Option Connection
  | .encoder id instruction => some (receiveEncoder Http3Engine.Examples.tableConfig state id instruction)
  | .decoder id instruction => some (receiveDecoder state id instruction)
  | .malformed id error => some (faultResult Http3Engine.Examples.tableConfig state id error false)
  | .finish id => some (receiveFinish Http3Engine.Examples.tableConfig state id)
  | _ => none

/-- This fixture implements the actual receive transitions used by these
instruction runs. The full engine witness remains in the separate module. -/
noncomputable def engine (upperRoom : Nat) : Engine Connection where
  start := initial
  supports _ := True
  capacity := fun _ => ⟨0, upperRoom, 0, 10, 0, upperRoom⟩
  prepare := fun state event => (next state event).map fun after =>
    { lowerTaken := state.lower.length, lowerAdded := after.lower,
      upperTaken := state.upper.length, upperAdded := after.upper,
      sectionsReleased := outstandingStorage state.qpack.outstanding,
      sectionsAdded := outstandingStorage after.qpack.outstanding,
      deferredReleased := Output.deferred state, deferredAdded := Output.deferred after }
  commit := fun state event => (next state event).getD state
  write := fun _ _ => .unencodable
  drive := fun _ _ _ => none
  view := id

def adapter : Adapter := ⟨Qpack.floorLimits, ⟨false, false, false, false⟩⟩

def encoder : State Connection Qpack.Streaming.State :=
  ⟨connection, 3, 0, .encoder, adapter.encoderLimits Http3Engine.Examples.tableConfig,
    .head .encoder, true, false⟩

def decoder : State Connection Qpack.Streaming.State :=
  ⟨connection, 7, 0, .decoder, adapter.decoderLimits, .head .decoder, true, false⟩

noncomputable def prefixRead : State Connection Qpack.Streaming.State :=
  (feed (engine 8) Qpack.Streaming.referenceReader encoder [0x3f]).state

noncomputable def capacitySet : State Connection Qpack.Streaming.State :=
  (feed (engine 8) Qpack.Streaming.referenceReader prefixRead [3, 99]).state

example : (start (engine 8) Qpack.Streaming.referenceReader adapter Http3Engine.Examples.tableConfig
    connection 3).map (fun state => state.parser) = some (.head .encoder) := by decide +kernel

example : start (engine 8) Qpack.Streaming.referenceReader adapter Http3Engine.Examples.tableConfig
    connection 0 = none := rfl

example : (feed (engine 8) Qpack.Streaming.referenceReader encoder [0x3f]).rest = [] ∧
    (feed (engine 8) Qpack.Streaming.referenceReader encoder [0x3f]).delivered = none ∧
    prefixRead.engine.qpack.decoding.capacity = 0 ∧ prefixRead.boundary = false := by decide +kernel

example : (feed (engine 8) Qpack.Streaming.referenceReader prefixRead [3, 99]).rest = [99] ∧
    (feed (engine 8) Qpack.Streaming.referenceReader prefixRead [3, 99]).delivered =
      some (.encoder 3 (.setCapacity 34)) ∧
    capacitySet.engine.qpack.decoding.capacity = 34 ∧ capacitySet.parser = .head .encoder := ⟨rfl, rfl, rfl, rfl⟩

noncomputable def literal : State Connection Qpack.Streaming.State :=
  (feed (engine 8) Qpack.Streaming.referenceReader capacitySet [0x41, 120, 1]).state

example : (feed (engine 8) Qpack.Streaming.referenceReader literal [121, 99]).rest = [99] ∧
    (feed (engine 8) Qpack.Streaming.referenceReader literal [121, 99]).delivered =
      some (.encoder 3 (.insertLiteral [120] [121])) ∧
    (feed (engine 8) Qpack.Streaming.referenceReader literal [121, 99]).state.engine.qpack.decoding.size = 34 :=
  ⟨rfl, rfl, rfl⟩

/-- The invalid ACK needs a mandatory connection-error notification. With
no upper room the byte and cursor stay put; with room the same byte closes
the connection with QPACK_DECODER_STREAM_ERROR. -/
example : (feed (engine 0) Qpack.Streaming.referenceReader decoder [0x80, 7]).rest = [0x80, 7] ∧
    (feed (engine 0) Qpack.Streaming.referenceReader decoder [0x80, 7]).state.parser = .head .decoder ∧
    (feed (engine 0) Qpack.Streaming.referenceReader decoder [0x80, 7]).delivered = none := by decide +kernel

example : (feed (engine 8) Qpack.Streaming.referenceReader decoder [0x80, 7]).rest = [7] ∧
    (feed (engine 8) Qpack.Streaming.referenceReader decoder [0x80, 7]).state.engine.lower =
      [.close .decoderStream] := by decide +kernel

example : (finish (engine 8) Qpack.Streaming.referenceReader encoder).map (fun state => state.engine.lower) =
    some [.close .closedCritical] := by decide +kernel

example : (finish (engine 8) Qpack.Streaming.referenceReader prefixRead).map (fun state => state.engine.lower) =
    some [.close .encoderStream] := by decide +kernel

example : (feed (engine 8) Qpack.Streaming.referenceReader { encoder with epoch := 1 } [0x3f]).rest = [0x3f] :=
  congrArg Result.rest (stale_retains _ _ _ _ (by decide))

example : (feed (engine 8) Qpack.Streaming.referenceReader
    { encoder with engine := { connection with restartPending := some 1 } } [0x3f]).rest = [0x3f] ∧
    (feed (engine 8) Qpack.Streaming.referenceReader
      { encoder with engine := { connection with restartPending := some 1 } } [0x3f]).state.parser = .head .encoder := by
  decide +kernel

/-- Reader limits wider than 64 bits: integers up to 2^70, twelve octets. -/
def wideAdapter : Adapter :=
  ⟨⟨fun _ => 2 ^ 70, fun _ => 12, 4096, fun _ => by decide, fun _ => by decide⟩,
    ⟨false, false, false, false⟩⟩

/-- `decoderLimits` still stops at 2^64 - 1: a Section Acknowledgment of
stream 2^64 on the peer's decoder stream `7` is read as a decoder-stream
error, and one of stream 2^64 - 1 is delivered. -/
example : readNext wideAdapter Http3Engine.Examples.tableConfig connection 7
    (Qpack.DecoderInstr.sectionAck (2 ^ 64)).encode = .input (.malformed 7 ⟨.decoderStream, .connection⟩) [] := by
  have parsed : Qpack.parseDecoderInstr wideAdapter.decoderLimits (Qpack.DecoderInstr.sectionAck (2 ^ 64)).encode =
      .error .overLimit := by decide +kernel
  have encoded : ∃ b bs, (Qpack.DecoderInstr.sectionAck (2 ^ 64)).encode = b :: bs := ⟨_, _, rfl⟩
  obtain ⟨b, bs, hb⟩ := encoded
  rw [hb] at parsed ⊢
  exact decoder_limits_read (r := { kind := .decoder, isLocal := false, sendingOpen := false })
    (by simp [connection, putStream]) rfl rfl parsed (by decide)

example : Qpack.parseDecoderInstr wideAdapter.decoderLimits (Qpack.DecoderInstr.sectionAck (2 ^ 64 - 1)).encode =
    .ok (.sectionAck (2 ^ 64 - 1), []) := by decide +kernel

end Examples

#print axioms feed_trace
#print axioms Reading.meaning
#print axioms Reading.complete
#print axioms finish_step
#print axioms delivered_refines
#print axioms feed_bounded
#print axioms encoder_read
#print axioms decoder_read
#print axioms decoder_read_inDomain

end Http3Engine.Interface.Instructions
