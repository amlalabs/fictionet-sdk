import Http3EngineSpec.Ingress
import Http3EngineSpec.SectionSize
import Http3EngineSpec.SectionPrefix
import Http3Streaming

/-!
Actual HEADERS payload admission, RFC 9114 sections 4.1, 4.2.2 and 7.1;
RFC 9204 sections 2.2.1, 2.2.2 and 4.5.

The frame header has been parsed by the actual frame reader. Its source and
header-error admission are duties of the enclosing frame driver. This adapter
owns the payload continuation: it pauses at RIC, waits for dependencies before
Delta Base, and builds representations only within the advertised field limit.
Every semantic completion, error and size refusal uses the actual engine gate.
It does not cache the engine or a payload transcript. Provider leases and
discard after stream cancellation remain owned by the enclosing driver.
-/

noncomputable section

namespace Http3Engine.Interface.Sections

inductive Phase where
  | required | prefix | lines | complete | abandoned
  deriving DecidableEq, Repr

def Phase.stopped : Phase → Bool
  | .complete | .abandoned => true
  | _ => false

structure Cursor (φ ψ : Type) where
  stream : Nat
  epoch : Nat
  extent : Nat
  framed : φ
  parser : ψ
  phase : Phase := .required
  encoded : Nat := 0
  builder : SectionSize.Builder := {}

inductive Prepared (δ : Type) where
  | wait
  | advance (cursor : δ) (consumed : Nat)
  | deliver (cursor : δ) (consumed : Nat) (event : Event)

/-- Source transfer is a prefix of this exact offer. A failed semantic
reservation commits neither the speculative parser nor any offered octet. -/
def apply {σ δ : Type} (impl : Engine σ) (engine : σ) (cursor : δ) (input : Bytes) :
    Prepared δ → Ingress.Read σ δ
  | .wait => ⟨engine, cursor, input, none⟩
  | .advance next consumed => ⟨engine, next, input.drop consumed, none⟩
  | .deliver next consumed event =>
    match impl.step engine event with
    | none => ⟨engine, cursor, input, none⟩
    | some after => ⟨after, next, input.drop consumed, some event⟩

def lineHead (state : Connection) (stream encoded : Nat) : Option StartedSection := by
  classical
  exact do
    let row ← state.streams stream
    if !row.receivingOpen then none else
    match row.pending with
    | [.started head] =>
      if head.wire.encodedRequired = encoded ∧ head.push = none ∧
        head.required ≤ state.qpack.decoding.insertCount ∧ PushReady state row then some head else none
    | _ => none

def Ready {φ ψ : Type} (state : Connection) (cursor : Cursor φ ψ) : Prop :=
  match cursor.phase with
  | .required => ReceivingSource state cursor.stream ∧ SectionReady state cursor.stream
  | .prefix => PrefixReady state cursor.stream none ⟨cursor.encoded, false, 0⟩
  | .lines => (lineHead state cursor.stream cursor.encoded).isSome = true
  | .complete | .abandoned => False

def fault (stream : Nat) : Event := .malformed stream ⟨.decompression, .connection⟩

def abandon {φ ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ) (cursor : Cursor φ ψ) : Cursor φ ψ :=
  { cursor with phase := .abandoned, builder := {}, parser := sections.start (sections.limits cursor.parser) 0 }

/-- The start consumes the actual occupied HEADERS header, with no payload
bytes supplied independently. Known placement errors belong to the enclosing
header driver. No field section is duplicated in the engine while arriving. -/
noncomputable def start {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (adapter : Adapter) (config : Config)
    (engine : σ) (stream : Nat) (framed : φ) : Option (Cursor φ ψ) := by
  classical
  exact do
    let row ← (impl.view engine).streams stream
    if (impl.view engine).closed || (impl.view engine).restartPending.isSome || !row.receivingOpen ||
      !row.kind.framed || (frames.view framed).failed ||
      (config.role == .client && (impl.view engine).earlyPending) then none else
    match (frames.view framed).phase, (frames.view framed).pending with
    | .payload 1 remaining, some (.header 1 declared) =>
      if remaining ≠ declared ∨ ¬ VarInt declared ∨ ¬ SectionReady (impl.view engine) stream ∨
        placementError config (impl.view engine) row (.headers ⟨0, 0, 0, false, 0, []⟩) ≠ none then none
      else
        let taken := frames.call framed .take
        some ⟨stream, (impl.view engine).epoch, declared, taken.2,
          sections.start (adapter.sectionLimits config) declared, .required, 0, {}⟩
    | _, _ => none

/-- The payload cursor and frame cursor share the same accepted prefix.
No call crosses a frame extent or asks the frame reader for more than its
configured segment allowance. The source suffix is returned as a span. -/
def transfer {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (cursor : Cursor φ ψ) (input : Bytes) (consumed : Nat) : Option φ :=
  let parsed := frames.call cursor.framed (.feed (input.take consumed))
  let taken := frames.call parsed.2 .take
  match parsed.1, taken.1 with
  | .rest [], .event (some (.payload _)) => some taken.2
  | .rest [], .event none => if consumed = 0 then some taken.2 else none
  | _, _ => none

def complete {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (policy : Policy) (state : Connection)
    (cursor : Cursor φ ψ) (consumed : Nat) : Prepared (Cursor φ ψ) :=
  match lineHead state cursor.stream cursor.encoded with
  | none => .wait
  | some head =>
    let parsed := frames.call cursor.framed (.feed [])
    let taken := frames.call parsed.2 .take
    match parsed.1, taken.1, sections.status cursor.parser with
    | .rest [], .event (some .endFrame), .complete =>
      .deliver { cursor with framed := taken.2, phase := .complete, builder := {} }
        consumed (.sectionComplete cursor.stream (cursor.builder.finish (head.section []))
          policy.rejectDuplicates policy.rejectExcess policy.repair)
    | _, _, _ => .wait

def afterOutput {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy) (state : Connection)
    (cursor : Cursor φ ψ) (consumed : Nat) : Prepared (Cursor φ ψ) :=
  let taken := sections.take cursor.parser
  let next := { cursor with parser := taken.2 }
  match taken.1, cursor.phase with
  | some (.prefix header), .prefix =>
    .deliver { next with phase := .lines } consumed (.sectionPrefix cursor.stream none header)
  | some (.representation rep), .lines =>
    match cursor.builder.offer config.fieldMax rep with
    | none => .deliver (abandon sections next) consumed
        (.sectionTooLarge cursor.stream (cursor.builder.minimum + representationMinimum rep))
    | some builder =>
      let next := { next with builder }
      match sections.status next.parser with
      | .complete => complete frames sections policy state next consumed
      | _ => .advance next consumed
  | none, _ =>
    match sections.status next.parser with
    | .failed _ => .deliver (abandon sections next) consumed (fault cursor.stream)
    | .complete => complete frames sections policy state next consumed
    | .need => .advance next consumed
    | .value _ => .wait
  | _, _ => .wait

def parse {ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ) (phase : Phase) (parser : ψ)
    (input : Bytes) : ψ × Bytes :=
  if phase = .required then sections.feedRequired parser input else sections.feed parser input

noncomputable def prepare {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (state : Connection) (cursor : Cursor φ ψ) (input : Bytes) : Prepared (Cursor φ ψ) := by
  classical
  exact if cursor.phase.stopped || cursor.epoch != state.epoch || state.closed || state.restartPending.isSome ||
    (config.role == .client && state.earlyPending) then .wait
  else if ¬ Ready state cursor then .wait
  else if sections.status cursor.parser = .complete then complete frames sections policy state cursor 0
  else if ∃ error, sections.status cursor.parser = .failed error then
    .deliver (abandon sections cursor) 0 (fault cursor.stream)
  else
    let allowance := min (max 1 (frames.chunk cursor.framed)) (sections.view cursor.parser).remaining
    let supplied := input.take allowance
    let parsed := parse sections cursor.phase cursor.parser supplied
    let consumed := supplied.length - parsed.2.length
    match transfer frames cursor input consumed with
    | none => .wait
    | some framed =>
      let next := { cursor with framed, parser := parsed.1 }
      if cursor.phase = .required then
        match Qpack.Streaming.requiredCount (sections.view parsed.1).parser with
        | some encoded =>
          if (sections.view parsed.1).remaining = 0 then
            .deliver (abandon sections next) consumed (fault cursor.stream)
          else .deliver { next with phase := .prefix, encoded } consumed (.sectionRequired cursor.stream none encoded)
        | none => afterOutput frames sections config policy state next consumed
      else afterOutput frames sections config policy state next consumed

noncomputable def feed {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (engine : σ) (cursor : Cursor φ ψ) (input : Bytes) : Ingress.Read σ (Cursor φ ψ) :=
  apply impl engine cursor input (prepare frames sections config policy (impl.view engine) cursor input)

theorem apply_source {σ δ : Type} (impl : Engine σ) (engine : σ) (cursor : δ) (input : Bytes)
    (prepared : Prepared δ) : ∃ consumed, input = consumed ++ (apply impl engine cursor input prepared).rest := by
  cases prepared with
  | wait => exact ⟨[], rfl⟩
  | advance next count => exact ⟨input.take count, (List.take_append_drop count input).symm⟩
  | deliver next count event =>
    cases accepted : impl.step engine event with
    | none => exact ⟨[], by simp [apply, accepted]⟩
    | some after => exact ⟨input.take count, by simp [apply, accepted]⟩

theorem apply_step {σ δ : Type} {impl : Engine σ} {engine : σ} {cursor : δ} {input : Bytes}
    {prepared : Prepared δ} {event : Event}
    (taken : (apply impl engine cursor input prepared).delivered = some event) :
    impl.step engine event = some (apply impl engine cursor input prepared).engine := by
  cases prepared with
  | wait => cases taken
  | advance next count => cases taken
  | deliver next count delivered =>
    cases accepted : impl.step engine delivered with
    | none => simp [apply, accepted] at taken
    | some after =>
      simp only [apply, accepted, Option.some.injEq] at taken
      cases taken
      simp [apply, accepted]

theorem feed_source {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (engine : σ) (cursor : Cursor φ ψ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed impl frames sections config policy engine cursor input).rest :=
  apply_source _ _ _ _ _

theorem delivered_step {σ φ ψ : Type} {impl : Engine σ}
    {frames : Http3Spec.Streaming.FrameReader.Implementation φ}
    {sections : Qpack.Streaming.Section.Reader ψ} {config : Config} {policy : Policy}
    {engine : σ} {cursor : Cursor φ ψ} {input : Bytes} {event : Event}
    (taken : (feed impl frames sections config policy engine cursor input).delivered = some event) :
    impl.step engine event = some (feed impl frames sections config policy engine cursor input).engine :=
  apply_step taken

theorem delivered_refines {σ φ ψ : Type} {trust : SetupTrust} {impl : Engine σ}
    (correct : Obligations trust impl) (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (engine : σ) (cursor : Cursor φ ψ) (input : Bytes) (event : Event)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config engine)
    (taken : (feed impl frames sections config policy engine cursor input).delivered = some event) :
    Step config (impl.view engine) event
      (impl.view (feed impl frames sections config policy engine cursor input).engine) :=
  correct.stepSound _ _ _ _ valid reachable (delivered_step taken)

theorem parse_source {ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ)
    (correct : Qpack.Streaming.Section.Obligations sections) (phase : Phase) (parser : ψ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (parse sections phase parser input).2 ∧
      (sections.view (parse sections phase parser input).1).remaining + consumed.length =
        (sections.view parser).remaining := by
  unfold parse
  split
  · have call := correct.feedRequired parser input
    obtain ⟨consumed, source, extent⟩ := Qpack.Streaming.Section.feedRequired_source
      (sections.limits parser) (sections.view parser) input
    exact ⟨consumed, call.2.1.symm ▸ source, call.1.symm ▸ extent⟩
  · have call := correct.feed parser input
    obtain ⟨consumed, source, extent⟩ := Qpack.Streaming.Section.feed_source
      (sections.limits parser) (sections.view parser) input
    exact ⟨consumed, call.2.1.symm ▸ source, call.1.symm ▸ extent⟩

/-- The accepted length is derived from the actual returned suffix. The
frame and engine operations receive that exact prefix, not a guessed extent. -/
theorem parse_offer {ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ)
    (correct : Qpack.Streaming.Section.Obligations sections) (phase : Phase) (parser : ψ)
    (input : Bytes) (allowance : Nat) :
    let supplied := input.take allowance
    let parsed := parse sections phase parser supplied
    let consumed := supplied.length - parsed.2.length
    input.drop consumed = parsed.2 ++ input.drop allowance ∧
      (sections.view parsed.1).remaining + consumed = (sections.view parser).remaining ∧
      consumed ≤ input.length := by
  dsimp only
  obtain ⟨usedBytes, source, extent⟩ := parse_source sections correct phase parser (input.take allowance)
  have lengths := congrArg List.length source
  simp only [List.length_append] at lengths
  have count : (input.take allowance).length - (parse sections phase parser (input.take allowance)).2.length =
      usedBytes.length := by omega
  rw [count]
  have whole : input = usedBytes ++ ((parse sections phase parser (input.take allowance)).2 ++ input.drop allowance) := by
    rw [← List.append_assoc, ← source, List.take_append_drop]
  refine ⟨?_, extent, ?_⟩
  · conv_lhs => rw [whole]
    simp
  · have entire := congrArg List.length whole
    simp only [List.length_append] at entire
    omega

theorem parse_trace {ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ)
    (correct : Qpack.Streaming.Section.Obligations sections) (phase : Phase) (parser : ψ) (input : Bytes) :
    ∃ consumed, input = consumed ++ (parse sections phase parser input).2 ∧
      ∀ future, Qpack.Streaming.resume (sections.limits parser) (sections.view parser).parser (consumed ++ future) =
        Qpack.Streaming.resume (sections.limits parser) (sections.view (parse sections phase parser input).1).parser future := by
  unfold parse
  split
  · have call := correct.feedRequired parser input
    obtain ⟨consumed, source, meaning⟩ := Qpack.Streaming.Section.feedRequired_trace
      (sections.limits parser) (sections.view parser) input
    exact ⟨consumed, call.2.1.symm ▸ source, call.1.symm ▸ meaning⟩
  · have call := correct.feed parser input
    obtain ⟨consumed, source, meaning⟩ := Qpack.Streaming.Section.feed_trace
      (sections.limits parser) (sections.view parser) input
    exact ⟨consumed, call.2.1.symm ▸ source, call.1.symm ▸ meaning⟩

theorem apply_refused {σ δ : Type} (impl : Engine σ) (engine : σ) (cursor candidate : δ)
    (input : Bytes) (consumed : Nat) (event : Event) (pending : impl.step engine event = none) :
    apply impl engine cursor input (.deliver candidate consumed event) = ⟨engine, cursor, input, none⟩ := by
  simp [apply, pending]

theorem stale_retains {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (engine : σ) (cursor : Cursor φ ψ) (input : Bytes)
    (stale : cursor.epoch ≠ (impl.view engine).epoch) :
    feed impl frames sections config policy engine cursor input = ⟨engine, cursor, input, none⟩ := by
  simp [feed, prepare, stale, apply]

theorem blocked_retains {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (engine : σ) (cursor : Cursor φ ψ) (input : Bytes) (blocked : ¬ Ready (impl.view engine) cursor) :
    feed impl frames sections config policy engine cursor input = ⟨engine, cursor, input, none⟩ := by
  unfold feed prepare
  split
  · rfl
  · simp [apply]

def PayloadSafe {φ ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ) (maximum : Nat)
    (cursor : Cursor φ ψ) : Prop :=
  Qpack.Streaming.Section.Safe (sections.limits cursor.parser) cursor.extent (sections.view cursor.parser) ∧
    cursor.builder.Bounded maximum

def Prepared.All {δ : Type} (property : δ → Prop) : Prepared δ → Prop
  | .wait => True
  | .advance cursor _ | .deliver cursor _ _ => property cursor

theorem parse_safe {ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ)
    (correct : Qpack.Streaming.Section.Obligations sections) (phase : Phase) (parser : ψ) (input : Bytes)
    (extent : Nat) (safe : Qpack.Streaming.Section.Safe (sections.limits parser) extent (sections.view parser)) :
    Qpack.Streaming.Section.Safe (sections.limits (parse sections phase parser input).1) extent
      (sections.view (parse sections phase parser input).1) := by
  unfold parse
  split
  · rw [(correct.feedRequired parser input).2.2, (correct.feedRequired parser input).1]
    exact Qpack.Streaming.Section.feedRequired_safe safe input
  · rw [(correct.feed parser input).2.2, (correct.feed parser input).1]
    exact Qpack.Streaming.Section.feed_safe safe input

theorem take_safe {ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ)
    (correct : Qpack.Streaming.Section.Obligations sections) (parser : ψ) (extent : Nat)
    (safe : Qpack.Streaming.Section.Safe (sections.limits parser) extent (sections.view parser)) :
    Qpack.Streaming.Section.Safe (sections.limits (sections.take parser).2) extent
      (sections.view (sections.take parser).2) := by
  rw [(correct.take parser).2.2, (correct.take parser).2.1]
  exact Qpack.Streaming.Section.take_safe safe

theorem abandon_safe {φ ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ)
    (correct : Qpack.Streaming.Section.Obligations sections) (cursor : Cursor φ ψ) (maximum : Nat) :
    PayloadSafe sections maximum (abandon sections cursor) := by
  unfold PayloadSafe abandon
  dsimp only
  rw [(correct.start (sections.limits cursor.parser) 0).2, (correct.start (sections.limits cursor.parser) 0).1]
  exact ⟨⟨Nat.zero_le _, trivial, trivial, trivial⟩, SectionSize.builder_start _⟩

theorem complete_payload_safe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (policy : Policy) (state : Connection)
    (cursor : Cursor φ ψ) (consumed maximum : Nat) (safe : PayloadSafe sections maximum cursor) :
    Prepared.All (PayloadSafe sections maximum) (complete frames sections policy state cursor consumed) := by
  unfold complete
  split
  · trivial
  · dsimp only
    split
    · exact ⟨safe.1, SectionSize.builder_start _⟩
    · trivial

theorem afterOutput_payload_safe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (correct : Qpack.Streaming.Section.Obligations sections)
    (config : Config) (policy : Policy) (state : Connection) (cursor : Cursor φ ψ) (consumed : Nat)
    (safe : PayloadSafe sections config.fieldMax cursor) :
    Prepared.All (PayloadSafe sections config.fieldMax)
      (afterOutput frames sections config policy state cursor consumed) := by
  have taken := take_safe sections correct cursor.parser cursor.extent safe.1
  unfold afterOutput
  dsimp only
  split
  · exact ⟨taken, safe.2⟩
  · split
    · exact abandon_safe _ correct _ _
    · rename_i rep header parsed builder accepted
      have stored := SectionSize.offer_bounded safe.2 accepted
      split
      · exact complete_payload_safe _ _ _ _ _ _ _ ⟨taken, stored⟩
      · exact ⟨taken, stored⟩
  · split
    · exact abandon_safe _ correct _ _
    · exact complete_payload_safe _ _ _ _ _ _ _ ⟨taken, safe.2⟩
    · exact ⟨taken, safe.2⟩
    · trivial
  · trivial

theorem prepare_payload_safe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (correct : Qpack.Streaming.Section.Obligations sections)
    (config : Config) (policy : Policy) (state : Connection) (cursor : Cursor φ ψ) (input : Bytes)
    (safe : PayloadSafe sections config.fieldMax cursor) :
    Prepared.All (PayloadSafe sections config.fieldMax) (prepare frames sections config policy state cursor input) := by
  have parsed := parse_safe sections correct cursor.phase cursor.parser
    (input.take (min (max 1 (frames.chunk cursor.framed)) (sections.view cursor.parser).remaining)) cursor.extent safe.1
  unfold prepare
  dsimp only
  split
  · trivial
  · split
    · trivial
    · split
      · exact complete_payload_safe _ _ _ _ _ _ _ safe
      · split
        · exact abandon_safe _ correct _ _
        · split
          · trivial
          · split
            · split
              · split
                · exact abandon_safe _ correct _ _
                · exact ⟨parsed, safe.2⟩
              · exact afterOutput_payload_safe _ _ correct _ _ _ _ _ ⟨parsed, safe.2⟩
            · exact afterOutput_payload_safe _ _ correct _ _ _ _ _ ⟨parsed, safe.2⟩

theorem apply_all {σ δ : Type} (impl : Engine σ) (engine : σ) (cursor : δ) (input : Bytes)
    (prepared : Prepared δ) (property : δ → Prop) (before : property cursor)
    (safe : prepared.All property) : property (apply impl engine cursor input prepared).cursor := by
  cases prepared with
  | wait => exact before
  | advance next count => exact safe
  | deliver next count event =>
    cases accepted : impl.step engine event with
    | none => simpa only [apply, accepted] using before
    | some after => simpa only [apply, accepted, Prepared.All] using safe

theorem feed_payload_safe {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ) (correct : Qpack.Streaming.Section.Obligations sections)
    (config : Config) (policy : Policy) (engine : σ) (cursor : Cursor φ ψ) (input : Bytes)
    (safe : PayloadSafe sections config.fieldMax cursor) :
    PayloadSafe sections config.fieldMax (feed impl frames sections config policy engine cursor input).cursor :=
  apply_all _ _ _ _ _ _ safe (prepare_payload_safe _ _ correct _ _ _ _ _ safe)

def FrameSafe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (cursor : Cursor φ ψ) : Prop :=
  Http3Spec.Streaming.FrameReader.Bounded (frames.chunk cursor.framed) (frames.view cursor.framed) ∧
    (frames.view cursor.framed).pending = none

theorem frame_taken_safe {φ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames) (state : φ)
    (safe : Http3Spec.Streaming.FrameReader.Bounded (frames.chunk state) (frames.view state)) :
    Http3Spec.Streaming.FrameReader.Bounded (frames.chunk (frames.call state .take).2)
      (frames.view (frames.call state .take).2) ∧
      (frames.view (frames.call state .take).2).pending = none := by
  refine ⟨correct.call_bounded _ _ safe, ?_⟩
  rw [(correct.call state .take).2.1]
  rfl

theorem transfer_safe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames) (cursor : Cursor φ ψ)
    (input : Bytes) (consumed : Nat) (framed : φ) (safe : FrameSafe frames cursor)
    (transferred : transfer frames cursor input consumed = some framed) :
    Http3Spec.Streaming.FrameReader.Bounded (frames.chunk framed) (frames.view framed) ∧
      (frames.view framed).pending = none := by
  have fed := correct.call_bounded cursor.framed (.feed (input.take consumed)) safe.1
  have taken := frame_taken_safe frames correct _ fed
  unfold transfer at transferred
  dsimp only at transferred
  split at transferred
  · cases transferred; exact taken
  · split at transferred
    · cases transferred; exact taken
    · cases transferred
  · cases transferred

theorem complete_frame_safe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames)
    (sections : Qpack.Streaming.Section.Reader ψ) (policy : Policy) (state : Connection)
    (cursor : Cursor φ ψ) (consumed : Nat) (safe : FrameSafe frames cursor) :
    Prepared.All (FrameSafe frames) (complete frames sections policy state cursor consumed) := by
  have fed := correct.call_bounded cursor.framed (.feed []) safe.1
  have taken := frame_taken_safe frames correct _ fed
  unfold complete
  split
  · trivial
  · dsimp only
    split
    · exact taken
    · trivial

theorem afterOutput_frame_safe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy) (state : Connection)
    (cursor : Cursor φ ψ) (consumed : Nat) (safe : FrameSafe frames cursor) :
    Prepared.All (FrameSafe frames) (afterOutput frames sections config policy state cursor consumed) := by
  unfold afterOutput
  dsimp only
  repeat first
    | exact complete_frame_safe _ correct _ _ _ _ _ safe
    | exact safe
    | exact True.intro
    | split

theorem prepare_frame_safe {φ ψ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (state : Connection) (cursor : Cursor φ ψ) (input : Bytes) (safe : FrameSafe frames cursor) :
    Prepared.All (FrameSafe frames) (prepare frames sections config policy state cursor input) := by
  unfold prepare
  dsimp only
  split
  · trivial
  · split
    · trivial
    · split
      · exact complete_frame_safe _ correct _ _ _ _ _ safe
      · split
        · exact safe
        · split
          · trivial
          · rename_i framed transferred
            have nextSafe := transfer_safe frames correct cursor input _ framed safe transferred
            split
            · split
              · split
                · exact nextSafe
                · exact nextSafe
              · exact afterOutput_frame_safe _ correct _ _ _ _ _ _ nextSafe
            · exact afterOutput_frame_safe _ correct _ _ _ _ _ _ nextSafe

theorem feed_frame_safe {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames)
    (sections : Qpack.Streaming.Section.Reader ψ) (config : Config) (policy : Policy)
    (engine : σ) (cursor : Cursor φ ψ) (input : Bytes) (safe : FrameSafe frames cursor) :
    FrameSafe frames (feed impl frames sections config policy engine cursor input).cursor :=
  apply_all _ _ _ _ _ _ safe (prepare_frame_safe _ correct _ _ _ _ _ _ safe)

/-- There is no hidden copied frame payload beside the bounded QPACK
workspace and representation builder. Partial literals live in QPACK only. -/
theorem no_retained_frame_payload {φ ψ : Type}
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ) (cursor : Cursor φ ψ)
    (safe : FrameSafe frames cursor) : (frames.view cursor.framed).retainedPayload = 0 := by
  simp [Http3Spec.Streaming.FrameReader.retainedPayload, safe.2]

theorem section_started_safe {ψ : Type} (sections : Qpack.Streaming.Section.Reader ψ)
    (correct : Qpack.Streaming.Section.Obligations sections) (limits : Qpack.Limits) (extent : Nat) :
    Qpack.Streaming.Section.Safe (sections.limits (sections.start limits extent)) extent
      (sections.view (sections.start limits extent)) := by
  rw [(correct.start limits extent).2, (correct.start limits extent).1]
  exact Qpack.Streaming.Section.start_safe _ _

theorem start_safe {σ φ ψ : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (sections : Qpack.Streaming.Section.Reader ψ)
    (fr : Http3Spec.Streaming.FrameReader.Obligations frames)
    (qr : Qpack.Streaming.Section.Obligations sections) (adapter : Adapter) (config : Config)
    (engine : σ) (stream : Nat) (framed : φ) (next : Cursor φ ψ)
    (bounded : Http3Spec.Streaming.FrameReader.Bounded (frames.chunk framed) (frames.view framed))
    (started : start impl frames sections adapter config engine stream framed = some next) :
    FrameSafe frames next ∧ PayloadSafe sections config.fieldMax next := by
  have taken := frame_taken_safe frames fr framed bounded
  cases row : (impl.view engine).streams stream with
  | none => simp [start, row] at started
  | some live =>
    simp only [start, row, bind, Option.bind] at started
    split at started
    · cases started
    · split at started
      · split at started
        · cases started
        · cases started
          exact ⟨taken, section_started_safe _ qr _ _, SectionSize.builder_start _⟩
      · cases started

/-- The completing section or known codec error is admitted before FIN.
If the declared extent still has missing octets, clean FIN is H3_FRAME_ERROR,
even after an earlier prefix was consumed. A cancelled stream has no FIN duty.
The current global row suppresses repeated terminal calls. -/
def finish {σ φ ψ : Type} (impl : Engine σ) (sections : Qpack.Streaming.Section.Reader ψ)
    (config : Config) (engine : σ) (cursor : Cursor φ ψ) : Option (Ingress.Start σ (Cursor φ ψ)) := do
  if cursor.phase == .abandoned || cursor.epoch != (impl.view engine).epoch ||
    (impl.view engine).closed || (impl.view engine).restartPending.isSome ||
    (config.role == .client && (impl.view engine).earlyPending) then none else
  let row ← (impl.view engine).streams cursor.stream
  if !row.receivingOpen then none else
  if cursor.phase = .complete then
    (impl.step engine (.finish cursor.stream)).map fun next => ⟨next, { cursor with phase := .abandoned }⟩
  else if (sections.view cursor.parser).remaining = 0 then none
  else
    (impl.step engine (.malformed cursor.stream ⟨.frame, .connection⟩)).map fun next =>
      ⟨next, abandon sections cursor⟩

theorem finish_step {σ φ ψ : Type} (impl : Engine σ) (sections : Qpack.Streaming.Section.Reader ψ)
    (config : Config) (engine : σ) (cursor : Cursor φ ψ) (next : Ingress.Start σ (Cursor φ ψ))
    (finished : finish impl sections config engine cursor = some next) :
    impl.step engine (if cursor.phase = .complete then .finish cursor.stream
      else .malformed cursor.stream ⟨.frame, .connection⟩) = some next.engine := by
  unfold finish at finished
  split at finished
  · cases finished
  · cases found : (impl.view engine).streams cursor.stream with
    | none => simp [found] at finished
    | some row =>
      simp only [found, bind, Option.bind] at finished
      split at finished
      · cases finished
      · split at finished
        · rename_i complete
          cases accepted : impl.step engine (.finish cursor.stream) with
          | none => simp [accepted] at finished
          | some after =>
            simp only [accepted, Option.map_some, Option.some.injEq] at finished
            cases finished
            simpa only [complete, ite_true] using accepted
        · rename_i incomplete
          split at finished
          · cases finished
          · cases accepted : impl.step engine (.malformed cursor.stream ⟨.frame, .connection⟩) with
            | none => simp [accepted] at finished
            | some after =>
              simp only [accepted, Option.map_some, Option.some.injEq] at finished
              cases finished
              simpa only [incomplete, ite_false] using accepted

namespace Examples

def config : Config := { SectionPrefix.Examples.config with role := .client }
def adapter : Adapter := ⟨Qpack.floorLimits, ⟨false, false, false, false⟩⟩
def row : Stream :=
  { kind := .request
    isLocal := true
    requestFields := [⟨ascii ":method", ascii "GET", false⟩] }
def waiting : Connection := putStream (initial config Http3Engine.Examples.negotiated) 0 row
def count : RequiredSection := ⟨0, 0, 0, none⟩
def counted : Connection := putStream waiting 0 { row with pending := [.required count] }
def head : StartedSection := ⟨⟨0, false, 0⟩, 0, 0, 0, none⟩
def prefixed : Connection := putStream waiting 0 { row with pending := [.started head] }
def parser (remaining : Nat) (state : Qpack.Streaming.State) : Qpack.Limits × Qpack.Streaming.Section :=
  (adapter.sectionLimits config, ⟨remaining, false, state⟩)
def cursor : Cursor (Nat × Http3Spec.Streaming.FrameReader) (Qpack.Limits × Qpack.Streaming.Section) :=
  ⟨0, 0, 3, (1024, Http3Spec.Streaming.FrameReader.payloadState 1 3),
    Qpack.Streaming.Section.reference.start (adapter.sectionLimits config) 3, .required, 0, {}⟩
def countCursor :=
  { cursor with
    phase := .prefix
    framed := (1024, Http3Spec.Streaming.FrameReader.payloadState 1 2)
    parser := parser 2 (.deltaHead 0) }
def lineCursor : Cursor (Nat × Http3Spec.Streaming.FrameReader) (Qpack.Limits × Qpack.Streaming.Section) :=
  { cursor with
    phase := .lines
    framed := (1024, Http3Spec.Streaming.FrameReader.payloadState 1 1)
    parser := (adapter.sectionLimits config, ⟨1, true, .head .representation⟩) }
def decodedSection : Section := ⟨0, 0, 0, false, 0, [.indexed (.static 25)]⟩

theorem config_valid : ConfigValid config := by
  rcases SectionPrefix.Examples.config_valid with ⟨localSettings, table, streams, credit, _, http, wait, idle, pushes, unknown, fields, wire⟩
  exact ⟨localSettings, table, streams, credit, by decide, http, wait, idle, pushes, unknown, fields, wire⟩

theorem count_ready : Ready waiting cursor := by
  simp [Ready, cursor, ReceivingSource, SectionReady, waiting, putStream, row]

theorem prefix_ready : Ready counted countCursor := by
  refine ⟨{ row with pending := [.required count] }, count, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp [counted, putStream, countCursor, cursor]
  · decide
  · simp [PushReady, row]

theorem line_ready : lineHead prefixed 0 0 = some head := by
  simp [lineHead, prefixed, putStream, row, head, waiting, initial, PushReady]

theorem count_call :
    prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference config adapter.policy
      waiting cursor [0, 0, 0xd9, 99] = .deliver countCursor 1 (.sectionRequired 0 none 0) := by
  have active : (cursor.phase.stopped || cursor.epoch != waiting.epoch || waiting.closed ||
    waiting.restartPending.isSome || (config.role == .client && waiting.earlyPending)) = false := rfl
  have incomplete : Qpack.Streaming.Section.reference.status cursor.parser ≠ .complete := by decide
  have valid : ¬ ∃ error, Qpack.Streaming.Section.reference.status cursor.parser = .failed error := by
    rintro ⟨error, wrong⟩; cases wrong
  simp only [prepare, active, Bool.false_eq_true, ite_false, count_ready, not_true_eq_false, incomplete, valid]
  rfl

theorem prefix_call :
    prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference config adapter.policy
      counted countCursor [0, 0xd9, 99] = .deliver lineCursor 1 (.sectionPrefix 0 none ⟨0, false, 0⟩) := by
  have active : (countCursor.phase.stopped || countCursor.epoch != counted.epoch || counted.closed ||
    counted.restartPending.isSome || (config.role == .client && counted.earlyPending)) = false := rfl
  have incomplete : Qpack.Streaming.Section.reference.status countCursor.parser ≠ .complete := by decide
  have valid : ¬ ∃ error, Qpack.Streaming.Section.reference.status countCursor.parser = .failed error := by
    rintro ⟨error, wrong⟩; cases wrong
  simp only [prepare, active, Bool.false_eq_true, ite_false, prefix_ready, not_true_eq_false, incomplete, valid]
  rfl

def doneCursor : Cursor (Nat × Http3Spec.Streaming.FrameReader) (Qpack.Limits × Qpack.Streaming.Section) :=
  { lineCursor with
    phase := .complete
    framed := (1024, ⟨.complete, none, false⟩)
    parser := (adapter.sectionLimits config, ⟨0, true, .head .representation⟩) }

theorem line_call :
    prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference config adapter.policy
      prefixed lineCursor [0xd9, 99] =
        .deliver doneCursor 1 (.sectionComplete 0 decodedSection false false false) := by
  have active : (lineCursor.phase.stopped || lineCursor.epoch != prefixed.epoch || prefixed.closed ||
    prefixed.restartPending.isSome || (config.role == .client && prefixed.earlyPending)) = false := rfl
  have ready : Ready prefixed lineCursor := by
    change (lineHead prefixed 0 0).isSome = true
    rw [line_ready]
    rfl
  have incomplete : Qpack.Streaming.Section.reference.status lineCursor.parser ≠ .complete := by decide
  have valid : ¬ ∃ error, Qpack.Streaming.Section.reference.status lineCursor.parser = .failed error := by
    rintro ⟨error, wrong⟩; cases wrong
  simp only [prepare, active, Bool.false_eq_true, ite_false, ready, not_true_eq_false, incomplete, valid]
  change complete Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference adapter.policy prefixed
    { lineCursor with
      framed := (1024, Http3Spec.Streaming.FrameReader.payloadState 1 0)
      parser := (adapter.sectionLimits config, ⟨0, true, .head .representation⟩)
      builder := ⟨[.indexed (.static 25)], 32⟩ } 1 = _
  unfold complete
  dsimp only [lineCursor, cursor]
  rw [line_ready]
  rfl

theorem section_ready : SectionCompleteReady prefixed 0 decodedSection := by
  refine ⟨{ row with pending := [.started head] }, head, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · simp [prefixed, putStream]
  · decide
  · simp [PushReady, row]

theorem complete_value : receiveSectionComplete config prefixed 0 decodedSection false false false =
    messageHeaders config (putStream prefixed 0 row) 0 row (statusFields 200) false := by
  classical
  have size : ¬ ∃ maximum, (settingsValues config.localSettings).fields = some maximum ∧
      maximum < decodedSection.minimumSize := by
    simp [config, SectionPrefix.Examples.config, settingsValues, decodedSection, Section.minimumSize, representationMinimum]
  have found : prefixed.streams 0 = some { row with pending := [.started head] } := by simp [prefixed, putStream]
  simp only [receiveSectionComplete, found, ite_eq_right (not_not_intro section_ready), ite_eq_right size]
  change decodeFrameSection config (putStream prefixed 0 row) 0 row (.headers decodedSection) decodedSection false false = _
  have decoded : decodeWithMaximum config.staticTable (putStream prefixed 0 row).qpack.decoding decodedSection
      (settingsValues config.localSettings).fields = .complete (statusFields 200) [] := by decide +kernel
  simp only [decodeFrameSection, decoded, Bool.false_eq_true, false_and, ite_false,
    show decodedSection.required = 0 from rfl, ite_true]

theorem response_valid : ResponseFields (statusFields 200) 200 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, ?_⟩, by decide +kernel,
    HttpSemantics.ascii "200", by decide +kernel, by decide +kernel⟩
  intro _
  exact Or.inl (by decide +kernel)

theorem response_effects :
    (receiveSectionComplete config prefixed 0 decodedSection false false false).upper =
      [.response 0 200 (statusFields 200)] ∧
    (receiveSectionComplete config prefixed 0 decodedSection false false false).closed = false := by
  rw [complete_value]
  have size : ¬ ∃ maximum, (settingsValues config.localSettings).fields = some maximum ∧
      maximum < fieldSize (statusFields 200) := by
    have advertised : (settingsValues config.localSettings).fields = some 4096 := by decide +kernel
    have bytes : fieldSize (statusFields 200) = 42 := by decide +kernel
    rw [advertised, bytes]
    simp
  have normal : normalize (statusFields 200) = statusFields 200 := by decide +kernel
  have status : (values (statusFields 200) ":status").head?.bind decimal = some 200 := by decide +kernel
  have regular : ¬ SuccessfulConnect row 200 := by
    unfold SuccessfulConnect
    decide +kernel
  unfold messageHeaders
  simp only [Bool.false_eq_true, ite_false, normal]
  rw [ite_eq_right size]
  simp only [show row.tunnel = false from rfl, Bool.false_eq_true, ite_false,
    show row.receiving.phase = .initial from rfl,
    show ReceivingResponse config row from Or.inl rfl, ite_true, status]
  have normalized_valid : ReceivingResponseFields (values row.requestFields ":method").head?
      (if false = true then repairFields (normalize (statusFields 200)) else normalize (statusFields 200)) 200 := by
    rw [ite_eq_right (show ¬ (false = true) by decide), normal]
    exact ⟨⟨response_valid.1.1, response_valid.1.2.1⟩, response_valid.2.1,
      response_valid.2.2, by unfold ReceivedFieldLength; decide +kernel⟩
  rw [ite_eq_right (not_not_intro normalized_valid)]
  have application : applicationFields (statusFields 200) = statusFields 200 := by decide +kernel
  simp [regular, emit, putStream, prefixed, waiting, initial, show row.kind = .request from rfl, application]

example : Step config prefixed (.sectionComplete 0 decodedSection false false false)
    (receiveSectionComplete config prefixed 0 decodedSection false false false) := by
  have parsed : Qpack.Interface.readReps Qpack.floorLimits [0xd9] =
      .ok [.indexed (.static 25)] := by decide +kernel
  have same : completedPeerSection head Qpack.floorLimits [0xd9] = decodedSection := by
    simp [completedPeerSection, parsed, Except.toOption, head, StartedSection.section, decodedSection]
  have core := CoreStep.sectionComplete (c := config) prefixed 0 head Qpack.floorLimits [0xd9]
    false false false (by unfold VarInt; decide)
    (by simp [parsed, Except.toOption]) (by simpa only [same] using section_ready)
  rw [same] at core
  refine Or.inl ⟨rfl, ?_, _, _, .core _ core, .inl rfl, ?_⟩
  · change config.role = .server ∨ prefixed.earlyPending = false
    exact Or.inr rfl
  · simp [closeNotifications, response_effects.2]

def emptyCursor : Cursor (Nat × Http3Spec.Streaming.FrameReader) (Qpack.Limits × Qpack.Streaming.Section) :=
  { lineCursor with
    extent := 2
    framed := (1024, Http3Spec.Streaming.FrameReader.payloadState 1 0)
    parser := (adapter.sectionLimits config, ⟨0, true, .head .representation⟩) }

/-- No representation remains after the prefix. An empty call admits the
section before FIN rather than consuming the frame boundary twice. -/
example : prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference config adapter.policy
    prefixed emptyCursor [] = .deliver
      { emptyCursor with phase := .complete, framed := (1024, ⟨.complete, none, false⟩) }
      0 (.sectionComplete 0 (head.section []) false false false) := by
  have active : (emptyCursor.phase.stopped || emptyCursor.epoch != prefixed.epoch || prefixed.closed ||
    prefixed.restartPending.isSome || (config.role == .client && prefixed.earlyPending)) = false := rfl
  have ready : Ready prefixed emptyCursor := by
    change (lineHead prefixed 0 0).isSome = true
    rw [line_ready]
    rfl
  simp only [prepare, active, Bool.false_eq_true, ite_false, ready, not_true_eq_false]
  change complete Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference adapter.policy prefixed emptyCursor 0 = _
  unfold complete
  dsimp only [emptyCursor, lineCursor, cursor]
  rw [line_ready]
  rfl

def smallConfig : Config := { config with localSettings := SectionSize.Examples.config.localSettings }
def largeCursor : Cursor (Nat × Http3Spec.Streaming.FrameReader) (Qpack.Limits × Qpack.Streaming.Section) :=
  { lineCursor with
    extent := 1002
    framed := (1024, Http3Spec.Streaming.FrameReader.payloadState 1 1000)
    parser := (adapter.sectionLimits smallConfig, ⟨1000, true, .head .representation⟩) }
def rejectedCursor : Cursor (Nat × Http3Spec.Streaming.FrameReader) (Qpack.Limits × Qpack.Streaming.Section) :=
  { largeCursor with
    phase := .abandoned
    framed := (1024, Http3Spec.Streaming.FrameReader.payloadState 1 995)
    parser := Qpack.Streaming.Section.reference.start (adapter.sectionLimits smallConfig) 0 }

/-- Five actual literal octets already establish size thirty-five against
the advertised thirty-four. The declared frame still has 995 octets left;
neither those octets nor the offered suffix are copied to finish a section. -/
theorem excessive_call :
    prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference smallConfig adapter.policy
      prefixed largeCursor [0x21, 120, 2, 121, 122, 99] =
        .deliver rejectedCursor 5 (.sectionTooLarge 0 35) := by
  have active : (largeCursor.phase.stopped || largeCursor.epoch != prefixed.epoch || prefixed.closed ||
    prefixed.restartPending.isSome || (smallConfig.role == .client && prefixed.earlyPending)) = false := rfl
  have ready : Ready prefixed largeCursor := by
    change (lineHead prefixed 0 0).isSome = true
    rw [line_ready]
    rfl
  have incomplete : Qpack.Streaming.Section.reference.status largeCursor.parser ≠ .complete := by decide
  have valid : ¬ ∃ error, Qpack.Streaming.Section.reference.status largeCursor.parser = .failed error := by
    rintro ⟨error, wrong⟩; cases wrong
  simp only [prepare, active, Bool.false_eq_true, ite_false, ready, not_true_eq_false, incomplete, valid]
  rfl

def blockedCount : RequiredSection := ⟨2, 1, 0, none⟩
def blocked : Connection := putStream waiting 0 { row with pending := [.required blockedCount] }
def blockedCursor := { countCursor with encoded := 2, parser := parser 2 (.deltaHead 2) }

theorem blocked_not_ready : ¬ Ready blocked blockedCursor := by
  simp [Ready, blockedCursor, countCursor, cursor, PrefixReady, blocked, putStream,
    blockedCount, waiting, initial]

example : prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference config adapter.policy
    blocked blockedCursor [0, 0xd9, 99] = .wait := by
  unfold prepare
  split
  · rfl
  · simp only [blocked_not_ready, not_false_eq_true, ite_true]

example : prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference config adapter.policy
    { waiting with earlyPending := true } cursor [0, 0, 0xd9] = .wait := rfl

example : prepare Http3Spec.Streaming.FrameReader.reference Qpack.Streaming.Section.reference config adapter.policy
    waiting { cursor with epoch := 1 } [0, 0, 0xd9] = .wait := rfl

example : Qpack.Interface.readSection (adapter.sectionLimits config) [0, 0, 0xd9] =
    .ok (⟨0, false, 0⟩, [.indexed (.static 25)]) := by decide +kernel

example : Http3Spec.splitFrame [1, 3, 0, 0, 0xd9, 99] = some (⟨1, [0, 0, 0xd9]⟩, [99]) := by decide

example : readNext adapter config waiting 0 [1, 3, 0, 0, 0xd9, 99] =
    .input (.frame 0 (.headers decodedSection) false false false) [99] := by rfl

example : (parse Qpack.Streaming.Section.reference .required cursor.parser [0, 0, 0xd9]).2 = [0, 0xd9] := by
  decide +kernel

example : (parse Qpack.Streaming.Section.reference .lines lineCursor.parser [0xd9, 99]).2 = [99] := by
  decide +kernel

end Examples

#print axioms feed_source
#print axioms delivered_refines
#print axioms parse_source
#print axioms parse_offer
#print axioms parse_trace
#print axioms feed_payload_safe
#print axioms feed_frame_safe
#print axioms start_safe
#print axioms finish_step
#print axioms Examples.count_call
#print axioms Examples.prefix_call
#print axioms Examples.line_call
#print axioms Examples.excessive_call
#print axioms Examples.response_effects


end Http3Engine.Interface.Sections
