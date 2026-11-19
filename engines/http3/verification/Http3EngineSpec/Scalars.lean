import Http3EngineSpec
import Http3Payload

/-!
Actual incremental CANCEL_PUSH, GOAWAY and MAX_PUSH_ID ingress. RFC 9114
sections 7.1, 7.2.3, 7.2.6 and 7.2.7. The frame and payload implementations
are invoked directly. A completing byte is borrowed until the engine reserves
the resulting frame or error. No complete payload buffer is required.
-/

namespace Http3Engine.Interface.Scalars

def frame (kind number : Nat) : Option Frame :=
  match kind with
  | 3 => some (.cancelPush number)
  | 7 => some (.goaway number)
  | 13 => some (.maxPushId number)
  | _ => none

structure State (σ φ π : Type) where
  engine : σ
  stream : Nat
  epoch : Nat
  kind : Nat
  framed : φ
  payload : π
  done : Bool := false

abbrev Cursor (φ π : Type) := State Unit φ π

def State.withEngine {σ τ φ π : Type} (state : State σ φ π) (engine : τ) : State τ φ π :=
  ⟨engine, state.stream, state.epoch, state.kind, state.framed, state.payload, state.done⟩

structure Result (σ φ π : Type) where
  state : State σ φ π
  rest : Bytes
  delivered : Option Event := none

def error (stream : Nat) : Event := .malformed stream ⟨.frame, .connection⟩

/-- Commit all parser changes and the source prefix together with the actual
reserved semantic step. Refusal retains the exact old cursors and whole offer. -/
def offer {σ φ π : Type} (impl : Engine σ) (before candidate : State σ φ π)
    (input rest : Bytes) (event : Event) : Result σ φ π :=
  match impl.step before.engine event with
  | none => ⟨before, input, none⟩
  | some next => ⟨{ candidate with engine := next, done := true }, rest, some event⟩

/-- A scalar contains at most eight octets. The frame cursor uses a one-byte
payload transfer, so no payload suffix needs another hidden ownership slot.
This is processing granularity, not a limit on the provider's offered chunk.
The header result is from the actual frame reader, not a supplied frame value. -/
def start {σ φ π : Type} (impl : Engine σ) (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (engine : σ) (stream : Nat) (parser : φ) :
    Option (State σ φ π) := do
  let row ← (impl.view engine).streams stream
  if (impl.view engine).closed || (impl.view engine).restartPending.isSome ||
    !row.receivingOpen || !row.kind.framed || frames.chunk parser != 1 || (frames.view parser).failed then none
  else
    match (frames.view parser).phase, (frames.view parser).pending with
    | .payload kind remaining, some (.header actual declared) =>
      if kind != actual || remaining != declared || !(declared < 2 ^ 62) ||
        (frame kind 0).isNone then none
      else
        let taken := frames.call parser .take
        let state : State σ φ π :=
          ⟨engine, stream, (impl.view engine).epoch, kind, taken.2, payloads.start .single, false⟩
        if remaining = 0 then (impl.step engine (error stream)).map fun next =>
          { state with engine := next, done := true }
        else some state
    | _, _ => none

/-- After a scalar completes, any declared payload remaining is already an
exact-length violation; it is unnecessary to wait for or buffer that suffix.
A partial varint at the frame's declared end is likewise a frame error. -/
def consume {σ φ π : Type} (impl : Engine σ) (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π) (input rest bytes : Bytes)
    (framed : φ) : Result σ φ π :=
  let parsed := payloads.call state.payload (.feed bytes)
  let taken := payloads.call parsed.2 .take
  let candidate := { state with framed := framed, payload := taken.2 }
  match parsed.1, taken.1, (frames.view framed).phase with
  | .rest _, .value (some (.scalar number)), .payload _ remaining =>
    if remaining ≠ 0 then offer impl state candidate input rest (error state.stream)
    else
      let ended := payloads.call taken.2 .finish
      let frameEnd := frames.call framed (.feed [])
      let frameTaken := frames.call frameEnd.2 .take
      match ended.1, frameTaken.1, frame state.kind number with
      | .endInput .complete, .event (some .endFrame), some value =>
        offer impl state { candidate with framed := frameTaken.2, payload := ended.2 }
          input rest (.frame state.stream value false false false)
      | _, _, _ => offer impl state candidate input rest (error state.stream)
  | .rest _, .value none, .payload _ remaining =>
    if remaining = 0 || (payloads.view taken.2).failed then
      offer impl state candidate input rest (error state.stream)
    else ⟨candidate, rest, none⟩
  | _, _, _ => ⟨state, input, none⟩

def feed {σ φ π : Type} (impl : Engine σ) (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π) (input : Bytes) : Result σ φ π :=
  if state.done || state.epoch != (impl.view state.engine).epoch ||
    (impl.view state.engine).closed || (impl.view state.engine).restartPending.isSome then
    ⟨state, input, none⟩
  else
    let parsed := frames.call state.framed (.feed input)
    let taken := frames.call parsed.2 .take
    match parsed.1, taken.1 with
    | .rest rest, .event (some (.payload bytes)) =>
      consume impl frames payloads state input rest bytes taken.2
    | .rest rest, .event none => ⟨{ state with framed := taken.2 }, rest, none⟩
    | .rest rest, .event (some .endFrame) =>
      offer impl state { state with framed := taken.2 } input rest (error state.stream)
    | _, _ => ⟨state, input, none⟩

/-- EOF is offered only after every preceding source suffix is consumed or
abandoned. A completed frame admits ordinary stream FIN; an unfinished scalar
is H3_FRAME_ERROR, even if its prefix was consumed in earlier calls. -/
def finish {σ φ π : Type} (impl : Engine σ) (state : State σ φ π) : Option (State σ φ π) :=
  if state.epoch != (impl.view state.engine).epoch || (impl.view state.engine).closed ||
    (impl.view state.engine).restartPending.isSome then none
  else
    let event := if state.done then Event.finish state.stream else error state.stream
    (impl.step state.engine event).map fun next => { state with engine := next, done := true }

def Sound {σ φ π : Type} (impl : Engine σ) (before : State σ φ π) (result : Result σ φ π) : Prop :=
  ∀ event, result.delivered = some event → impl.step before.engine event = some result.state.engine

theorem offer_sound {σ φ π : Type} (impl : Engine σ) (before candidate : State σ φ π)
    (input rest : Bytes) (event : Event) : Sound impl before (offer impl before candidate input rest event) := by
  intro delivered taken
  unfold offer at taken ⊢
  split at taken
  · cases taken
  · cases taken
    assumption

theorem silent_sound {σ φ π : Type} (impl : Engine σ) (before after : State σ φ π) (rest : Bytes) :
    Sound impl before ⟨after, rest, none⟩ := by
  intro _ taken
  cases taken

theorem consume_sound {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π)
    (input rest bytes : Bytes) (framed : φ) :
    Sound impl state (consume impl frames payloads state input rest bytes framed) := by
  unfold consume
  dsimp only
  repeat first | exact offer_sound _ _ _ _ _ _ | exact silent_sound _ _ _ _ | split

theorem feed_sound {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π) (input : Bytes) :
    Sound impl state (feed impl frames payloads state input) := by
  unfold feed
  dsimp only
  repeat first
    | exact consume_sound _ _ _ _ _ _ _ _
    | exact offer_sound _ _ _ _ _ _
    | exact silent_sound _ _ _ _
    | split

theorem offer_source {σ φ π : Type} (impl : Engine σ) (before candidate : State σ φ π)
    (input rest : Bytes) (event : Event) (source : ∃ consumed, input = consumed ++ rest) :
    ∃ consumed, input = consumed ++ (offer impl before candidate input rest event).rest := by
  unfold offer
  split
  · exact ⟨[], rfl⟩
  · exact source

theorem consume_source {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π)
    (input rest bytes : Bytes) (framed : φ) (source : ∃ consumed, input = consumed ++ rest) :
    ∃ consumed, input = consumed ++ (consume impl frames payloads state input rest bytes framed).rest := by
  unfold consume
  dsimp only
  repeat first | exact offer_source _ _ _ _ _ _ source | exact source | exact ⟨[], rfl⟩ | split

theorem frame_source {φ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames) (state : φ) (input rest : Bytes)
    (observed : (frames.call state (.feed input)).1 = .rest rest) :
    ∃ consumed, input = consumed ++ rest := by
  have call := (correct.call state (.feed input)).1
  have same : rest = (Http3Spec.Streaming.FrameReader.feed (frames.chunk state) (frames.view state) input).2 :=
    Http3Spec.Streaming.FrameReader.Observation.rest.inj (observed.symm.trans call)
  rw [same]
  exact Http3Spec.Streaming.FrameReader.feed_source _ _ _

theorem payload_scalar {π : Type} (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (correct : Http3Spec.Streaming.Payload.Obligations payloads) (state : π)
    (header : Http3Spec.Streaming.Varint) (bytes : Bytes) (number : Nat)
    (reading : payloads.view state = Http3Spec.Streaming.Payload.reading .single none header)
    (observed : (payloads.call (payloads.call state (.feed bytes)).2 .take).1 =
      .value (some (.scalar number))) :
    ∃ rest, header.feed bytes = .value number rest := by
  have taken := (correct.call (payloads.call state (.feed bytes)).2 .take).1
  have parsed := (correct.call state (.feed bytes)).2
  rw [observed] at taken
  change Http3Spec.Streaming.Payload.Observation.value (some (.scalar number)) =
    .value (payloads.view (payloads.call state (.feed bytes)).2).pending at taken
  rw [parsed, reading] at taken
  cases fed : header.feed bytes with
  | more next =>
    simp [Http3Spec.Streaming.Payload.call, Http3Spec.Streaming.Payload.feed,
      Http3Spec.Streaming.Payload.reading, fed] at taken
  | value value rest =>
    simp [Http3Spec.Streaming.Payload.call, Http3Spec.Streaming.Payload.feed,
      Http3Spec.Streaming.Payload.reading, Http3Spec.Streaming.Payload.complete, fed] at taken
    exact ⟨rest, by simp only [taken]⟩

theorem offer_delivered {σ φ π : Type} (impl : Engine σ) (before candidate : State σ φ π)
    (input rest : Bytes) (event delivered : Event)
    (observed : (offer impl before candidate input rest event).delivered = some delivered) :
    delivered = event := by
  unfold offer at observed
  split at observed
  · cases observed
  · exact (Option.some.inj observed).symm

def DeliveredRest {σ φ π : Type} (result : Result σ φ π) (rest : Bytes) : Prop :=
  ∀ event, result.delivered = some event → result.rest = rest

theorem offer_rest {σ φ π : Type} (impl : Engine σ) (before candidate : State σ φ π)
    (input rest : Bytes) (event : Event) : DeliveredRest (offer impl before candidate input rest event) rest := by
  intro value delivered
  unfold offer at delivered ⊢
  split at delivered
  · cases delivered
  · rfl

theorem silent_rest {σ φ π : Type} (state : State σ φ π) (input rest : Bytes) :
    DeliveredRest (⟨state, input, none⟩ : Result σ φ π) rest := by
  intro _ delivered
  cases delivered

theorem consume_rest {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π)
    (input rest bytes : Bytes) (framed : φ) :
    DeliveredRest (consume impl frames payloads state input rest bytes framed) rest := by
  unfold consume
  dsimp only
  repeat first | exact offer_rest _ _ _ _ _ _ | exact silent_rest _ _ _ | split

/-- The value offered to the engine is extracted from the actual payload
implementation. In particular a successfully admitted frame cannot silently
discard bytes after its integer, even across a fragmented integer prefix. -/
theorem consume_frame_meaning {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (correct : Http3Spec.Streaming.Payload.Obligations payloads) (state : State σ φ π)
    (input rest : Bytes) (byte : UInt8) (framed : φ) (value : Frame)
    (header : Http3Spec.Streaming.Varint) (valid : header.Valid)
    (reading : payloads.view state.payload = Http3Spec.Streaming.Payload.reading .single none header)
    (delivered : (consume impl frames payloads state input rest [byte] framed).delivered =
      some (.frame state.stream value false false false)) :
    ∃ number, frame state.kind number = some value ∧
      Http3Spec.exactlyOneVarint (header.prefix ++ [byte]) = some number := by
  unfold consume at delivered
  dsimp only at delivered
  split at delivered
  · rename_i number kind remaining parsed taken phase
    split at delivered
    · have impossible := offer_delivered impl _ _ _ _ _ _ delivered
      cases impossible
    · split at delivered
      · rename_i ended frameEnd encoded
        have same := offer_delivered impl _ _ _ _ _ _ delivered
        cases same
        obtain ⟨suffix, fed⟩ := payload_scalar payloads correct state.payload header [byte] number reading taken
        have empty := Http3Spec.Streaming.Varint.single_rest valid fed
        subst suffix
        have meaning := header.feed_meaning [byte] valid
        rw [fed] at meaning
        change Http3Spec.decodeVarint (header.prefix ++ [byte]) = some (number, []) at meaning
        exact ⟨number, encoded, by simp [Http3Spec.exactlyOneVarint, meaning]⟩
      · have impossible := offer_delivered impl _ _ _ _ _ _ delivered
        cases impossible
  · split at delivered
    · have impossible := offer_delivered impl _ _ _ _ _ _ delivered
      cases impossible
    · cases delivered
  · cases delivered

theorem frame_transfer {φ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames) (state : φ)
    (kind remaining : Nat) (input rest bytes : Bytes)
    (chunk : frames.chunk state = 1)
    (cursor : frames.view state = Http3Spec.Streaming.FrameReader.payloadState kind remaining)
    (source : (frames.call state (.feed input)).1 = .rest rest)
    (event : (frames.call (frames.call state (.feed input)).2 .take).1 = .event (some (.payload bytes))) :
    ∃ byte, bytes = [byte] ∧ input = byte :: rest := by
  have first := correct.call state (.feed input)
  dsimp only at first
  have second := (correct.call (frames.call state (.feed input)).2 .take).1
  rw [first.2.1, chunk, cursor] at second
  rw [chunk, cursor] at first
  rw [event] at second
  rw [source] at first
  cases remaining with
  | zero =>
    simp [Http3Spec.Streaming.FrameReader.call, Http3Spec.Streaming.FrameReader.feed,
      Http3Spec.Streaming.FrameReader.take, Http3Spec.Streaming.FrameReader.payloadState] at second
  | succ remaining =>
    cases input with
    | nil =>
      simp [Http3Spec.Streaming.FrameReader.call, Http3Spec.Streaming.FrameReader.feed,
        Http3Spec.Streaming.FrameReader.take, Http3Spec.Streaming.FrameReader.payloadState] at second
    | cons byte tail =>
      simp [Http3Spec.Streaming.FrameReader.call, Http3Spec.Streaming.FrameReader.feed,
        Http3Spec.Streaming.FrameReader.take, Http3Spec.Streaming.FrameReader.payloadState] at first second
      split at second
      · exact ⟨byte, Http3Spec.Streaming.Event.payload.inj second, by rw [first.1]⟩
      · cases second

theorem feed_frame_meaning {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (fr : Http3Spec.Streaming.FrameReader.Obligations frames)
    (pl : Http3Spec.Streaming.Payload.Obligations payloads) (state : State σ φ π)
    (input : Bytes) (value : Frame) (header : Http3Spec.Streaming.Varint) (remaining : Nat)
    (valid : header.Valid) (chunk : frames.chunk state.framed = 1)
    (framed : frames.view state.framed = Http3Spec.Streaming.FrameReader.payloadState state.kind remaining)
    (reading : payloads.view state.payload = Http3Spec.Streaming.Payload.reading .single none header)
    (delivered : (feed impl frames payloads state input).delivered =
      some (.frame state.stream value false false false)) :
    ∃ byte number, input = byte :: (feed impl frames payloads state input).rest ∧
      frame state.kind number = some value ∧
      Http3Spec.exactlyOneVarint (header.prefix ++ [byte]) = some number := by
  unfold feed at delivered ⊢
  dsimp only at delivered ⊢
  split at delivered
  · cases delivered
  · rename_i enabled
    rw [ite_eq_right enabled]
    split at delivered
    · rename_i rest bytes source event
      obtain ⟨byte, rfl, sourceEq⟩ := frame_transfer frames fr state.framed state.kind remaining input rest bytes
        chunk framed source event
      obtain ⟨number, encoded, meaning⟩ := consume_frame_meaning impl frames payloads pl state input rest byte _ value
        header valid reading delivered
      refine ⟨byte, number, ?_, encoded, meaning⟩
      rw [consume_rest impl frames payloads state input rest [byte] _ _ delivered]
      exact sourceEq
    · cases delivered
    · have impossible := offer_delivered impl _ _ _ _ _ _ delivered
      cases impossible
    · cases delivered

theorem feed_source {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames)
    (state : State σ φ π) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed impl frames payloads state input).rest := by
  unfold feed
  dsimp only
  split
  · exact ⟨[], rfl⟩
  · split
    · apply consume_source
      apply frame_source frames correct
      assumption
    · apply frame_source frames correct
      assumption
    · apply offer_source
      apply frame_source frames correct
      assumption
    · exact ⟨[], rfl⟩

theorem offer_refused {σ φ π : Type} (impl : Engine σ) (before candidate : State σ φ π)
    (input rest : Bytes) (event : Event) (refused : impl.step before.engine event = none) :
    offer impl before candidate input rest event = ⟨before, input, none⟩ := by simp [offer, refused]

theorem delivered_refines {σ φ π : Type} {trust : SetupTrust} {impl : Engine σ}
    (obligations : Obligations trust impl) (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (config : Config)
    (state : State σ φ π) (input : Bytes) (event : Event)
    (valid : ConfigValid config) (reachable : impl.Reachable trust config state.engine)
    (delivered : (feed impl frames payloads state input).delivered = some event) :
    Step config (impl.view state.engine) event (impl.view (feed impl frames payloads state input).state.engine) :=
  obligations.stepSound config state.engine event _ valid reachable
    (feed_sound impl frames payloads state input event delivered)

def FrameSafe {φ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ) (state : φ) : Prop :=
  frames.chunk state = 1 ∧ Http3Spec.Streaming.FrameReader.Bounded 1 (frames.view state)

def Safe {σ φ π : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π) : Prop :=
  FrameSafe frames state.framed ∧ Http3Spec.Streaming.Payload.Bounded (payloads.view state.payload)

theorem frame_call_safe {φ : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (correct : Http3Spec.Streaming.FrameReader.Obligations frames) (state : φ)
    (action : Http3Spec.Streaming.FrameReader.Action) (safe : FrameSafe frames state) :
    FrameSafe frames (frames.call state action).2 := by
  have reflected := correct.call state action
  refine ⟨reflected.2.2.trans safe.1, ?_⟩
  rw [reflected.2.1]
  simpa only [safe.1] using Http3Spec.Streaming.FrameReader.call_bounded safe.2 action

theorem payload_call_safe {π : Type} (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (correct : Http3Spec.Streaming.Payload.Obligations payloads) (state : π)
    (action : Http3Spec.Streaming.Payload.Action)
    (safe : Http3Spec.Streaming.Payload.Bounded (payloads.view state)) :
    Http3Spec.Streaming.Payload.Bounded (payloads.view (payloads.call state action).2) := by
  rw [(correct.call state action).2]
  exact Http3Spec.Streaming.Payload.call_bounded safe action

theorem offer_safe {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (before candidate : State σ φ π)
    (input rest : Bytes) (event : Event) (old : Safe frames payloads before)
    (next : Safe frames payloads candidate) :
    Safe frames payloads (offer impl before candidate input rest event).state := by
  unfold offer
  split
  · exact old
  · exact next

theorem consume_safe {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (fr : Http3Spec.Streaming.FrameReader.Obligations frames)
    (pl : Http3Spec.Streaming.Payload.Obligations payloads) (state : State σ φ π)
    (input rest bytes : Bytes) (framed : φ) (safe : Safe frames payloads state)
    (nextFrame : FrameSafe frames framed) :
    Safe frames payloads (consume impl frames payloads state input rest bytes framed).state := by
  have fed := payload_call_safe payloads pl state.payload (.feed bytes) safe.2
  have taken := payload_call_safe payloads pl _ .take fed
  have ended := payload_call_safe payloads pl _ .finish taken
  have frameEnd := frame_call_safe frames fr framed (.feed []) nextFrame
  have frameTake := frame_call_safe frames fr _ .take frameEnd
  unfold consume
  dsimp only
  repeat first
    | exact offer_safe _ _ _ _ _ _ _ _ safe ⟨frameTake, ended⟩
    | exact offer_safe _ _ _ _ _ _ _ _ safe ⟨nextFrame, taken⟩
    | exact ⟨nextFrame, taken⟩
    | exact safe
    | split

theorem feed_safe {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (fr : Http3Spec.Streaming.FrameReader.Obligations frames)
    (pl : Http3Spec.Streaming.Payload.Obligations payloads) (state : State σ φ π) (input : Bytes)
    (safe : Safe frames payloads state) : Safe frames payloads (feed impl frames payloads state input).state := by
  have fed := frame_call_safe frames fr state.framed (.feed input) safe.1
  have taken := frame_call_safe frames fr _ .take fed
  unfold feed
  dsimp only
  repeat first
    | exact consume_safe _ _ _ fr pl _ _ _ _ _ safe taken
    | exact offer_safe _ _ _ _ _ _ _ _ safe ⟨taken, safe.2⟩
    | exact ⟨taken, safe.2⟩
    | exact safe
    | split

theorem retained_bound {σ φ π : Type} (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π) (state : State σ φ π)
    (safe : Safe frames payloads state) :
    (frames.view state.framed).retainedHeader ≤ 7 ∧
      (frames.view state.framed).retainedPayload ≤ 1 ∧
      (payloads.view state.payload).header.prefix.length ≤ 7 := by
  have frameBound := Http3Spec.Streaming.FrameReader.retained_bound safe.1.2
  exact ⟨frameBound.1, by simpa using frameBound.2,
    Http3Spec.Streaming.Payload.retained_bound safe.2⟩

theorem start_safe {σ φ π : Type} (impl : Engine σ)
    (frames : Http3Spec.Streaming.FrameReader.Implementation φ)
    (payloads : Http3Spec.Streaming.Payload.Implementation π)
    (fr : Http3Spec.Streaming.FrameReader.Obligations frames)
    (pl : Http3Spec.Streaming.Payload.Obligations payloads) (engine : σ) (stream : Nat) (parser : φ)
    (safe : FrameSafe frames parser) (next : State σ φ π)
    (started : start impl frames payloads engine stream parser = some next) : Safe frames payloads next := by
  have taken := frame_call_safe frames fr parser .take safe
  have payload : Http3Spec.Streaming.Payload.Bounded (payloads.view (payloads.start .single)) := by
    rw [pl.start]
    exact Http3Spec.Streaming.Payload.start_bounded _
  cases row : (impl.view engine).streams stream with
  | none => simp [start, row] at started
  | some r =>
    simp only [start, row, bind, Option.bind] at started
    split at started
    · cases started
    · split at started
      · split at started
        · cases started
        · split at started
          · cases step : impl.step engine (error stream) with
            | none => simp [step] at started
            | some result =>
              simp only [step, Option.map_some, Option.some.injEq] at started
              cases started
              exact ⟨taken, payload⟩
          · cases started
            exact ⟨taken, payload⟩
      · cases started

theorem finish_step {σ φ π : Type} (impl : Engine σ) (state next : State σ φ π)
    (finished : finish impl state = some next) :
    impl.step state.engine (if state.done then Event.finish state.stream else error state.stream) =
      some next.engine := by
  unfold finish at finished
  split at finished
  · cases finished
  · cases step : impl.step state.engine (if state.done then Event.finish state.stream else error state.stream) with
    | none => simp [step] at finished
    | some result =>
      simp only [step, Option.map_some, Option.some.injEq] at finished
      cases finished
      rfl

namespace Examples

def config : Config := { Http3Engine.Examples.config with role := .server }
def control : Stream := { kind := .control, isLocal := false, settingsSeen := true, sendingOpen := false }
def connection : Connection := putStream (initial config Http3Engine.Examples.negotiated) 2 control

/-- This transition fragment exercises real receive effects and complete
queue/deferred reservations. It is not the separate full-engine witness. -/
noncomputable def next (state : Connection) : Event → Option Connection
  | .frame id value duplicates excess repair => some (receiveFrame config state id value duplicates excess repair)
  | .malformed id fault => some (faultResult config state id fault false)
  | .finish id => some (receiveFinish config state id)
  | _ => none

noncomputable def receiver (upper : Nat) : Engine Connection where
  start := initial
  supports _ := True
  capacity := fun _ => ⟨64, upper, 0, 64, 64, upper⟩
  prepare := fun state event => (next state event).map fun after =>
    { lowerAdded := after.lower.drop state.lower.length
      upperAdded := after.upper.drop state.upper.length
      sectionsReleased := outstandingStorage state.qpack.outstanding
      sectionsAdded := outstandingStorage after.qpack.outstanding
      deferredReleased := Output.deferred state
      deferredAdded := Output.deferred after }
  commit := fun state event => (next state event).getD state
  write := fun _ _ => .unencodable
  drive := fun _ _ _ => none
  view := id

def header : Nat × Http3Spec.Streaming.FrameReader :=
  let first := (Http3Spec.Streaming.FrameReader.reference.call
    (Http3Spec.Streaming.FrameReader.reference.start 1) (.feed [7])).2
  (Http3Spec.Streaming.FrameReader.reference.call first (.feed [2])).2

def cursor : State Connection (Nat × Http3Spec.Streaming.FrameReader) Http3Spec.Streaming.Payload.State :=
  ⟨connection, 2, 0, 7, (1, Http3Spec.Streaming.FrameReader.payloadState 7 2),
    Http3Spec.Streaming.Payload.start .single, false⟩

example (upper : Nat) : start (receiver upper) Http3Spec.Streaming.FrameReader.reference
    Http3Spec.Streaming.Payload.reference connection 2 header = some cursor := by rfl

noncomputable def fragmented (upper : Nat) :=
  (feed (receiver upper) Http3Spec.Streaming.FrameReader.reference
    Http3Spec.Streaming.Payload.reference cursor [0x40]).state

def completed : State Connection (Nat × Http3Spec.Streaming.FrameReader) Http3Spec.Streaming.Payload.State :=
  { cursor with framed := (1, ⟨.complete, none, false⟩), payload := { Http3Spec.Streaming.Payload.start .single with done := true } }

theorem fragmented_parser (upper : Nat) :
    (fragmented upper).framed = (1, Http3Spec.Streaming.FrameReader.payloadState 7 1) ∧
      (fragmented upper).payload.header = .tail 0x40 [] ∧ (fragmented upper).engine = connection :=
  ⟨rfl, rfl, rfl⟩

theorem fragmented_value (upper : Nat) : fragmented upper =
    { cursor with framed := (1, Http3Spec.Streaming.FrameReader.payloadState 7 1), payload := { Http3Spec.Streaming.Payload.start .single with header := .tail 0x40 [] } } := by rfl

theorem completing_call (upper : Nat) :
    feed (receiver upper) Http3Spec.Streaming.FrameReader.reference
      Http3Spec.Streaming.Payload.reference (fragmented upper) [0x40, 99] =
    offer (receiver upper) (fragmented upper) completed [0x40, 99] [99]
      (.frame 2 (.goaway 64) false false false) := by
  have varint : (Wire.Varint.Partial.tail 0x40 [] : Http3Spec.Streaming.Varint).feed [0x40] = .value 64 [] := by decide +kernel
  rw [fragmented_value]
  simp [feed, consume, cursor, completed, receiver, connection, putStream, initial,
    Http3Spec.Streaming.FrameReader.reference, Http3Spec.Streaming.FrameReader.call,
    Http3Spec.Streaming.FrameReader.feed, Http3Spec.Streaming.FrameReader.take,
    Http3Spec.Streaming.FrameReader.payloadState, Http3Spec.Streaming.Payload.reference,
    Http3Spec.Streaming.Payload.call, Http3Spec.Streaming.Payload.feed,
    Http3Spec.Streaming.Payload.complete, Http3Spec.Streaming.Payload.State.take,
    Http3Spec.Streaming.Payload.State.finish, Http3Spec.Streaming.Payload.start,
    Http3Spec.Streaming.keepsPayload, Http3Spec.FrameType.goaway, frame, varint]

theorem goaway_result : receiveFrame config connection 2 (.goaway 64) false false false =
    emit { connection with peerGoaway := some 64 } [] [.goaway 64] := by
  simp [receiveFrame, connection, putStream, control, placementError, Frame.sec, processFrame,
    controlFrame, config, initial, VarInt, Http3Spec.varintMax, Wire.Varint.max, goawayStream]

theorem goaway_step : (receiver 1).step connection (.frame 2 (.goaway 64) false false false) =
    some (emit { connection with peerGoaway := some 64 } [] [.goaway 64]) := by
  simp only [Engine.step, Engine.submit, receiver, next, goaway_result, Option.map_some,
    Option.getD_some, id_eq]
  simp [Output.reserve, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.deferred,
    Output.upper, Output.applicationItems, outstandingStorage, connection, putStream, initial, emit]

theorem goaway_pending : (receiver 0).step connection (.frame 2 (.goaway 64) false false false) = none := by
  simp only [Engine.step, Engine.submit, receiver, next, goaway_result, Option.map_some, id_eq]
  simp [Output.reserve, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.deferred,
    Output.upper, Output.applicationItems, outstandingStorage, connection, putStream, initial, emit]

theorem frame_error_step : (receiver 1).step connection (error 2) =
    some (connectionError connection .frame) := by
  simp [Engine.step, Engine.submit, receiver, next, error, faultResult,
    Output.reserve, Output.applicationCharge, Output.mandatoryCharge, Admission.charge, Output.deferred,
    Output.upper, Output.lower, Output.Mandatory, Output.applicationItems, List.filter_cons, outstandingStorage, connection, putStream, initial, connectionError, emit]

def truncated := { cursor with framed := (1, Http3Spec.Streaming.FrameReader.payloadState 7 1) }
def truncatedCandidate := { truncated with framed := (1, Http3Spec.Streaming.FrameReader.payloadState 7 0), payload := { Http3Spec.Streaming.Payload.start .single with header := .tail 0x40 [] } }

theorem truncated_call (upper : Nat) :
    feed (receiver upper) Http3Spec.Streaming.FrameReader.reference
      Http3Spec.Streaming.Payload.reference truncated [0x40, 99] =
    offer (receiver upper) truncated truncatedCandidate [0x40, 99] [99] (error 2) := by
  have varint : (Wire.Varint.Partial.first : Http3Spec.Streaming.Varint).feed [0x40] = .more (.tail 0x40 []) := by decide +kernel
  simp [feed, consume, truncated, truncatedCandidate, cursor, receiver, connection, putStream, initial,
    Http3Spec.Streaming.FrameReader.reference, Http3Spec.Streaming.FrameReader.call,
    Http3Spec.Streaming.FrameReader.feed, Http3Spec.Streaming.FrameReader.take,
    Http3Spec.Streaming.FrameReader.payloadState, Http3Spec.Streaming.Payload.reference,
    Http3Spec.Streaming.Payload.call, Http3Spec.Streaming.Payload.feed,
    Http3Spec.Streaming.Payload.State.take, Http3Spec.Streaming.Payload.start,
    Http3Spec.Streaming.keepsPayload, Http3Spec.FrameType.goaway, varint]

def extra := { cursor with framed := (1, Http3Spec.Streaming.FrameReader.payloadState 7 3) }
def extraCandidate := { extra with framed := (1, Http3Spec.Streaming.FrameReader.payloadState 7 2), payload := { Http3Spec.Streaming.Payload.start .single with done := true } }

theorem extra_call (upper : Nat) :
    feed (receiver upper) Http3Spec.Streaming.FrameReader.reference
      Http3Spec.Streaming.Payload.reference extra [1, 99] =
    offer (receiver upper) extra extraCandidate [1, 99] [99] (error 2) := by
  have varint : (Wire.Varint.Partial.first : Http3Spec.Streaming.Varint).feed [1] = .value 1 [] := by decide +kernel
  simp [feed, consume, extra, extraCandidate, cursor, receiver, connection, putStream, initial,
    Http3Spec.Streaming.FrameReader.reference, Http3Spec.Streaming.FrameReader.call,
    Http3Spec.Streaming.FrameReader.feed, Http3Spec.Streaming.FrameReader.take,
    Http3Spec.Streaming.FrameReader.payloadState, Http3Spec.Streaming.Payload.reference,
    Http3Spec.Streaming.Payload.call, Http3Spec.Streaming.Payload.feed, Http3Spec.Streaming.Payload.complete,
    Http3Spec.Streaming.Payload.State.take, Http3Spec.Streaming.Payload.start,
    Http3Spec.Streaming.keepsPayload, Http3Spec.FrameType.goaway, varint]

/-- RFC 9114 section 7.1: the declared end in the middle of the integer is
a frame error, while a chunk boundary in that position is merely partial. -/
example : (feed (receiver 1) Http3Spec.Streaming.FrameReader.reference
    Http3Spec.Streaming.Payload.reference
      truncated [0x40, 99]).delivered =
      some (error 2) := by
  rw [truncated_call]
  simp [offer, show truncated.engine = connection from rfl, frame_error_step]

/-- A complete one-byte integer cannot occupy a declared three-byte scalar.
The missing extra bytes need not be consumed to establish that error. -/
example : (feed (receiver 1) Http3Spec.Streaming.FrameReader.reference
    Http3Spec.Streaming.Payload.reference
      extra [1, 99]).rest = [99] ∧
    (feed (receiver 1) Http3Spec.Streaming.FrameReader.reference
      Http3Spec.Streaming.Payload.reference
        extra [1, 99]).delivered =
      some (error 2) := by
  rw [extra_call]
  simp [offer, show extra.engine = connection from rfl, frame_error_step]

example : (finish (receiver 1) (fragmented 1)).map (fun state => state.engine) =
    some (connectionError connection .frame) := by
  rw [fragmented_value]
  change (((receiver 1).step connection (error 2)).map
    (fun next => { (fragmented 1) with engine := next, done := true })).map (fun state => state.engine) = _
  rw [frame_error_step]
  rfl

example : (feed (receiver 1) Http3Spec.Streaming.FrameReader.reference
    Http3Spec.Streaming.Payload.reference (fragmented 1) [0x40, 99]).rest = [99] ∧
    (feed (receiver 1) Http3Spec.Streaming.FrameReader.reference
      Http3Spec.Streaming.Payload.reference (fragmented 1) [0x40, 99]).delivered =
      some (.frame 2 (.goaway 64) false false false) := by
  rw [completing_call]
  simp [offer, show (fragmented 1).engine = connection from rfl, goaway_step]

example : feed (receiver 0) Http3Spec.Streaming.FrameReader.reference
    Http3Spec.Streaming.Payload.reference (fragmented 0) [0x40, 99] =
      ⟨fragmented 0, [0x40, 99], none⟩ := by
  rw [completing_call]
  apply offer_refused
  exact goaway_pending

example : feed (receiver 1) Http3Spec.Streaming.FrameReader.reference
    Http3Spec.Streaming.Payload.reference { cursor with epoch := 1 } [0x40, 99] =
      ⟨{ cursor with epoch := 1 }, [0x40, 99], none⟩ := by rfl

end Examples

#print axioms feed_sound
#print axioms payload_scalar
#print axioms consume_frame_meaning
#print axioms feed_frame_meaning
#print axioms feed_source
#print axioms delivered_refines
#print axioms feed_safe
#print axioms start_safe
#print axioms finish_step

end Http3Engine.Interface.Scalars
