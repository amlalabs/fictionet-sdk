import Http3ProtoSpec

/-!
Incremental HTTP/3 frame envelopes. RFC 9114 section 7.1 gives a type, a
length, and exactly that many payload octets. The whole-input `splitFrame`
remains the meaning. It is not a requirement to retain a complete DATA frame.

Each reader handles one frame. It retains at most one partial varint and one
payload chunk. A pending result blocks input consumption. An unknown type is
reported at its header, then its payload is skipped without retention under
sections 7.2.8 and 9. The engine still checks stream context and reserved types.
It routes known payload chunks into their incremental payload parsers.
-/

namespace Http3Spec.Streaming

theorem decodeVarint_bound {input rest : Bytes} {value : Nat}
    (decoded : decodeVarint input = some (value, rest)) : value < 2 ^ 62 := by
  cases input with
  | nil => cases decoded
  | cons byte bytes =>
    simp only [decodeVarint] at decoded
    split at decoded
    · cases decoded
    · have width := (varint_width byte).2
      have modulus : 2 ^ (8 * varintLength byte - 2) ≤ 2 ^ 62 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have bound := Nat.mod_lt (beValue ((byte :: bytes).take (varintLength byte)))
        (show 0 < 2 ^ (8 * varintLength byte - 2) from Nat.two_pow_pos _)
      simp only [Option.some.injEq, Prod.mk.injEq] at decoded
      omega

theorem Varint.feed_bound {header : Varint} {input rest : Bytes} {value : Nat}
    (valid : header.Valid) (fed : header.feed input = .value value rest) : value < 2 ^ 62 := by
  have meaning := header.feed_meaning input valid
  rw [fed] at meaning
  exact decodeVarint_bound meaning

theorem Varint.feed_valid {header next : Varint} {input : Bytes}
    (valid : header.Valid) (fed : header.feed input = .more next) : next.Valid := by
  have meaning := header.feed_meaning input valid
  rw [fed] at meaning
  exact meaning.1

/-- A valid partial integer cannot complete without consuming the single
offered byte. Scalar payload readers use this to join a bounded transfer to
the exact whole-varint meaning. -/
theorem Varint.single_rest {header : Varint} {byte : UInt8} {value : Nat} {rest : Bytes}
    (valid : header.Valid) (fed : header.feed [byte] = .value value rest) : rest = [] := by
  cases header with
  | first =>
    simp only [Varint.feed, varintTail] at fed
    split at fed
    · cases fed
    · simp only [List.drop_nil, VarintResult.value.injEq] at fed
      exact fed.2.symm
  | tail first stored =>
    have needed : 0 < varintLength first - (stored.length + 1) := by
      change stored.length + 1 < varintLength first at valid
      omega
    simp only [Varint.feed, varintTail] at fed
    split at fed
    · cases fed
    · rename_i enough
      have one : varintLength first - (stored.length + 1) = 1 := by
        simp only [List.length_cons, List.length_nil] at enough
        omega
      simp only [one, List.drop_succ_cons, List.drop_zero, VarintResult.value.injEq] at fed
      exact fed.2.symm

theorem decodeVarint_prefix {accepted rest : Bytes} {value : Nat}
    (decoded : decodeVarint (accepted ++ rest) = some (value, rest)) :
    decodeVarint accepted = some (value, []) := by
  cases accepted with
  | nil =>
    cases rest with
    | nil => cases decoded
    | cons byte bytes =>
      simp only [List.nil_append, decodeVarint] at decoded
      split at decoded
      · cases decoded
      · have width := (varint_width byte).1
        have lengths := congrArg (fun p : Nat × Bytes => p.2.length) (Option.some.inj decoded)
        simp only [List.length_drop, List.length_cons] at lengths
        omega
  | cons byte bytes =>
    change (if (byte :: bytes ++ rest).length < varintLength byte then none else
      some (beValue ((byte :: bytes ++ rest).take (varintLength byte)) %
        2 ^ (8 * varintLength byte - 2), (byte :: bytes ++ rest).drop (varintLength byte))) = _ at decoded
    split at decoded
    · cases decoded
    · rename_i enough
      have parts := Option.some.inj decoded
      have lengths := congrArg (fun p : Nat × Bytes => p.2.length) parts
      simp only [List.length_drop, List.length_append, List.length_cons] at lengths enough
      have width : varintLength byte = (byte :: bytes).length := by
        simp only [List.length_cons]
        omega
      have valueEq := congrArg Prod.fst parts
      simp only [width, List.take_left] at valueEq
      simp only [decodeVarint, width, Nat.lt_irrefl, ite_false, List.take_length, List.drop_length]
      exact congrArg (fun n => some (n, [])) valueEq

def VarintResult.Suffix (input : Bytes) : VarintResult → Prop
  | .more _ => True
  | .value _ rest => ∃ consumed, input = consumed ++ rest

theorem Varint.feed_suffix (header : Varint) (input : Bytes) :
    VarintResult.Suffix input (header.feed input) := by
  cases header with
  | first =>
    cases input with
    | nil => trivial
    | cons byte bytes =>
      simp only [Varint.feed, varintTail]
      split
      · trivial
      · exact ⟨byte :: bytes.take _, congrArg (List.cons byte) (List.take_append_drop _ bytes).symm⟩
  | tail byte bytes =>
    simp only [Varint.feed, varintTail]
    split
    · trivial
    · exact ⟨input.take _, (List.take_append_drop _ input).symm⟩

def keepsPayload (kind : Nat) : Bool :=
  kind == FrameType.data || kind == FrameType.headers || kind == FrameType.cancelPush ||
  kind == FrameType.settings || kind == FrameType.pushPromise || kind == FrameType.goaway ||
  kind == FrameType.maxPushId

inductive Phase where
  | type (header : Varint)
  | length (kind : Nat) (header : Varint)
  | payload (kind remaining : Nat)
  | complete
  deriving DecidableEq, Repr

inductive Event where
  | header (kind length : Nat)
  | payload (bytes : Bytes)
  | skipped (count : Nat)
  | endFrame
  deriving DecidableEq, Repr

structure FrameReader where
  phase : Phase := .type .first
  pending : Option Event := none
  failed : Bool := false
  deriving DecidableEq, Repr

namespace FrameReader

def start : FrameReader := {}

/-- The chunk bound limits an individual transfer. It is not a wire length
limit. Zero configuration means one octet, so an enabled transfer can advance.
No new refusal of a valid DATA or unknown frame is introduced. -/
def feed (chunk : Nat) (state : FrameReader) (input : Bytes) : FrameReader × Bytes :=
  if state.failed || state.pending.isSome then (state, input)
  else match state.phase with
    | .type header =>
      match header.feed input with
      | .more next => ({ state with phase := .type next }, [])
      | .value kind rest => ({ state with phase := .length kind .first }, rest)
    | .length kind header =>
      match header.feed input with
      | .more next => ({ state with phase := .length kind next }, [])
      | .value length rest =>
        ({ state with phase := .payload kind length, pending := some (.header kind length) }, rest)
    | .payload kind remaining =>
      if remaining = 0 then
        ({ state with phase := .complete, pending := some .endFrame }, input)
      else
        let count := min remaining (min (max 1 chunk) input.length)
        if count = 0 then (state, input)
        else
          let event := if keepsPayload kind then .payload (input.take count) else .skipped count
          ({ state with phase := .payload kind (remaining - count), pending := some event },
            input.drop count)
    | .complete => (state, input)

def take (state : FrameReader) : Option Event × FrameReader :=
  (state.pending, { state with pending := none })

inductive End where
  | blocked
  | boundary
  | frameError
  deriving DecidableEq, Repr

/-- FIN is not consumed while a result is outstanding. A zero payload is
completed through `feed []` first, preserving empty DATA as an observable frame.
Clean EOF before a new frame is a boundary; every partial frame is an error
under RFC 9114 section 7.1. RESET is a different stream event. -/
def finish (state : FrameReader) : End × FrameReader :=
  if state.pending.isSome then (.blocked, state)
  else if state.failed then (.frameError, state)
  else match state.phase with
    | .type .first | .complete => (.boundary, state)
    | .payload _ 0 => (.blocked, state)
    | _ => (.frameError, { state with failed := true })

def PhaseSafe : Phase → Prop
  | .type header => header.Valid
  | .length kind header => kind < 2 ^ 62 ∧ header.Valid
  | .payload kind remaining => kind < 2 ^ 62 ∧ remaining < 2 ^ 62
  | .complete => True

def EventSafe (chunk : Nat) : Event → Prop
  | .header kind length => kind < 2 ^ 62 ∧ length < 2 ^ 62
  | .payload bytes => 0 < bytes.length ∧ bytes.length ≤ max 1 chunk
  | .skipped count => 0 < count ∧ count ≤ max 1 chunk
  | .endFrame => True

def Bounded (chunk : Nat) (state : FrameReader) : Prop :=
  PhaseSafe state.phase ∧ ∀ event, state.pending = some event → EventSafe chunk event

theorem start_bounded (chunk : Nat) : Bounded chunk start := by
  exact ⟨trivial, by intro event h; cases h⟩

theorem pending_retains (chunk : Nat) (state : FrameReader) (input : Bytes)
    (pending : state.pending.isSome = true) : feed chunk state input = (state, input) := by
  simp [feed, pending]

theorem failed_retains (chunk : Nat) (state : FrameReader) (input : Bytes)
    (failed : state.failed = true) : feed chunk state input = (state, input) := by
  simp [feed, failed]

theorem take_bounded {chunk : Nat} {state : FrameReader} (h : Bounded chunk state) :
    Bounded chunk state.take.2 :=
  ⟨h.1, by intro event eq; cases eq⟩

theorem finish_bounded {chunk : Nat} {state : FrameReader} (h : Bounded chunk state) :
    Bounded chunk state.finish.2 := by
  unfold finish
  split <;> try exact h
  split <;> try exact h
  split <;> exact h

theorem feed_bounded {chunk : Nat} {state : FrameReader} (h : Bounded chunk state) (input : Bytes) :
    Bounded chunk (feed chunk state input).1 := by
  unfold feed
  split
  · exact h
  · cases phase : state.phase with
    | type header =>
      simp only
      have valid : header.Valid := by simpa [PhaseSafe, phase] using h.1
      cases fed : header.feed input with
      | more next => exact ⟨Varint.feed_valid valid fed, h.2⟩
      | value kind rest => exact ⟨⟨Varint.feed_bound valid fed, trivial⟩, h.2⟩
    | length kind header =>
      simp only
      have valid : kind < 2 ^ 62 ∧ header.Valid := by simpa [PhaseSafe, phase] using h.1
      cases fed : header.feed input with
      | more next => exact ⟨⟨valid.1, Varint.feed_valid valid.2 fed⟩, h.2⟩
      | value length rest =>
        have bound := Varint.feed_bound valid.2 fed
        exact ⟨⟨valid.1, bound⟩, by intro event eq; cases eq; exact ⟨valid.1, bound⟩⟩
    | payload kind remaining =>
      simp only
      split
      · exact ⟨trivial, by intro event eq; cases eq; trivial⟩
      · split
        · exact h
        · rename_i nonzero
          have valid : kind < 2 ^ 62 ∧ remaining < 2 ^ 62 := by
            simpa [PhaseSafe, phase] using h.1
          have room := Nat.min_le_left (max 1 chunk) input.length
          have source := Nat.min_le_right (max 1 chunk) input.length
          have first := Nat.min_le_right remaining (min (max 1 chunk) input.length)
          refine ⟨⟨valid.1, by dsimp; omega⟩, ?_⟩
          intro event eq
          cases eq
          split
          · simp only [EventSafe, List.length_take]
            omega
          · simp only [EventSafe]
            omega
    | complete => exact h

inductive Action where
  | feed (input : Bytes)
  | take
  | finish
  deriving DecidableEq, Repr

inductive Observation where
  | rest (input : Bytes)
  | event (value : Option Event)
  | endInput (value : End)
  deriving DecidableEq, Repr

def call (chunk : Nat) (state : FrameReader) : Action → Observation × FrameReader
  | .feed input => let result := feed chunk state input; (.rest result.2, result.1)
  | .take => let result := take state; (.event result.1, result.2)
  | .finish => let result := finish state; (.endInput result.1, result.2)

def run (chunk : Nat) (state : FrameReader) : List Action → FrameReader
  | [] => state
  | action :: rest => run chunk (call chunk state action).2 rest

theorem call_bounded {chunk : Nat} {state : FrameReader} (h : Bounded chunk state) (action : Action) :
    Bounded chunk (call chunk state action).2 := by
  cases action with
  | feed input => exact feed_bounded h input
  | take => exact take_bounded h
  | finish => exact finish_bounded h

theorem run_bounded {chunk : Nat} {state : FrameReader} (h : Bounded chunk state) (actions : List Action) :
    Bounded chunk (run chunk state actions) := by
  induction actions generalizing state with
  | nil => exact h
  | cons action rest ih => exact ih (call_bounded h action)

theorem every_schedule (chunk : Nat) (actions : List Action) :
    Bounded chunk (run chunk start actions) := run_bounded (start_bounded chunk) actions

theorem feed_source (chunk : Nat) (state : FrameReader) (input : Bytes) :
    ∃ consumed, input = consumed ++ (feed chunk state input).2 := by
  unfold feed
  split
  · exact ⟨[], rfl⟩
  · cases phase : state.phase with
    | type header =>
      simp only
      have source := header.feed_suffix input
      cases fed : header.feed input with
      | more next => exact ⟨input, (List.append_nil input).symm⟩
      | value value rest => exact (show VarintResult.Suffix input (.value value rest) from fed ▸ source)
    | length kind header =>
      simp only
      have source := header.feed_suffix input
      cases fed : header.feed input with
      | more next => exact ⟨input, (List.append_nil input).symm⟩
      | value value rest => exact (show VarintResult.Suffix input (.value value rest) from fed ▸ source)
    | payload kind remaining =>
      simp only
      split
      · exact ⟨[], rfl⟩
      · split
        · exact ⟨[], rfl⟩
        · exact ⟨input.take _, (List.take_append_drop _ input).symm⟩
    | complete => exact ⟨[], rfl⟩

/-- Header traces are ghost data. Every edge is an actual reader call.
`none` selects the type header; `some kind` selects its length header. -/
def headerState (kind : Option Nat) (header : Varint) : FrameReader :=
  ⟨match kind with | none => .type header | some k => .length k header, none, false⟩

def headerDone (kind : Option Nat) (value : Nat) : FrameReader :=
  match kind with
  | none => ⟨.length value .first, none, false⟩
  | some k => ⟨.payload k value, some (.header k value), false⟩

theorem header_more {chunk : Nat} {kind : Option Nat} {header next : Varint} {input : Bytes}
    (called : feed chunk (headerState kind header) input = (headerState kind next, [])) :
    header.feed input = .more next := by
  cases kind <;> cases fed : header.feed input <;>
    simp [feed, headerState, fed] at called
  all_goals cases called; rfl

theorem header_value {chunk : Nat} {kind : Option Nat} {header : Varint}
    {input rest : Bytes} {value : Nat}
    (called : feed chunk (headerState kind header) input = (headerDone kind value, rest)) :
    header.feed input = .value value rest := by
  cases kind <;> cases fed : header.feed input <;>
    simp [feed, headerState, headerDone, fed] at called
  all_goals rcases called with ⟨rfl, rfl⟩; rfl

inductive HeaderRun (chunk : Nat) (kind : Option Nat) : Varint → Bytes → Nat → Prop where
  | value {header input rest accepted value}
      (called : feed chunk (headerState kind header) input = (headerDone kind value, rest))
      (source : input = accepted ++ rest) : HeaderRun chunk kind header accepted value
  | more {header next input accepted value}
      (called : feed chunk (headerState kind header) input = (headerState kind next, []))
      (later : HeaderRun chunk kind next accepted value) :
      HeaderRun chunk kind header (input ++ accepted) value

theorem HeaderRun.meaning {chunk : Nat} {kind : Option Nat} {header : Varint}
    {accepted : Bytes} {value : Nat} (run : HeaderRun chunk kind header accepted value)
    (valid : header.Valid) : decodeVarint (header.prefix ++ accepted) = some (value, []) := by
  induction run with
  | @value header input rest accepted value called source =>
    have meaning := Varint.feed_meaning header input valid
    rw [header_value called] at meaning
    apply decodeVarint_prefix
    simpa only [VarintResult.Meaning, source, List.append_assoc] using meaning
  | @more header next input accepted value called later ih =>
    have fed := header_more called
    have meaning := Varint.feed_meaning header input valid
    rw [fed] at meaning
    have result := ih meaning.1
    simpa only [meaning.2.1, List.append_assoc] using result

/-- Payload edges consume exactly a prefix, then transfer the occupied
result slot. Neither the ghost byte list nor previous chunks are runtime state. -/
def payloadState (kind remaining : Nat) : FrameReader := ⟨.payload kind remaining, none, false⟩

theorem header_transfer (kind length : Nat) :
    (headerDone (some kind) length).take =
      (some (.header kind length), payloadState kind length) := rfl

inductive PayloadRun (chunk kind : Nat) : Nat → Bytes → Nat → Prop where
  | nil (remaining) : PayloadRun chunk kind remaining [] remaining
  | step {remaining input rest consumed ready next accepted final}
      (called : feed chunk (payloadState kind remaining) input = (ready, rest))
      (source : input = consumed ++ rest)
      (taken : ready.take.2 = payloadState kind next)
      (later : PayloadRun chunk kind next accepted final) :
      PayloadRun chunk kind remaining (consumed ++ accepted) final

theorem payload_extent {chunk kind remaining : Nat} {input rest consumed : Bytes}
    {ready : FrameReader} {next : Nat}
    (called : feed chunk (payloadState kind remaining) input = (ready, rest))
    (source : input = consumed ++ rest)
    (taken : ready.take.2 = payloadState kind next) : consumed.length + next = remaining := by
  unfold feed payloadState at called
  simp only [Bool.false_or, Option.isSome_none, Bool.false_eq_true, ite_false] at called
  split at called
  · cases called
    cases taken
  · split at called
    · cases called
      have same := congrArg (fun s => s.phase) taken
      simp only [take, payloadState, Phase.payload.injEq] at same
      have lengths := congrArg List.length source
      simp only [List.length_append] at lengths
      omega
    · rename_i nonzero
      cases called
      have same := congrArg (fun s => s.phase) taken
      simp only [take, payloadState, Phase.payload.injEq] at same
      have lengths := congrArg List.length source
      simp only [List.length_append, List.length_drop] at lengths
      have a := Nat.min_le_left remaining (min (max 1 chunk) input.length)
      have b := Nat.min_le_right remaining (min (max 1 chunk) input.length)
      have c := Nat.min_le_right (max 1 chunk) input.length
      omega

theorem PayloadRun.extent {chunk kind remaining final : Nat} {bytes : Bytes}
    (run : PayloadRun chunk kind remaining bytes final) : bytes.length + final = remaining := by
  induction run with
  | nil => simp
  | step called source taken later ih =>
    have extent := payload_extent called source taken
    simp only [List.length_append]
    omega

theorem payload_delivered {chunk kind remaining : Nat} {input rest consumed : Bytes}
    {ready : FrameReader}
    (called : feed chunk (payloadState kind remaining) input = (ready, rest))
    (source : input = consumed ++ rest) (nonempty : consumed ≠ []) :
    ready.take.1 = some (if keepsPayload kind then .payload consumed else .skipped consumed.length) := by
  unfold feed payloadState at called
  simp only [Bool.false_or, Option.isSome_none, Bool.false_eq_true, ite_false] at called
  split at called
  · cases called
    have lengths := congrArg List.length source
    simp only [List.length_append] at lengths
    have empty : consumed.length = 0 := by omega
    exact False.elim (nonempty (List.length_eq_zero_iff.mp empty))
  · split at called
    · cases called
      have lengths := congrArg List.length source
      simp only [List.length_append] at lengths
      have empty : consumed.length = 0 := by omega
      exact False.elim (nonempty (List.length_eq_zero_iff.mp empty))
    · cases called
      have lengths := congrArg List.length source
      simp only [List.length_append, List.length_drop] at lengths
      have a := Nat.min_le_right remaining (min (max 1 chunk) input.length)
      have b := Nat.min_le_right (max 1 chunk) input.length
      have count : min remaining (min (max 1 chunk) input.length) = consumed.length := by omega
      change some (if keepsPayload kind then Event.payload (input.take _) else Event.skipped _) = _
      rw [count]
      have bytes : input.take consumed.length = consumed := by
        rw [source, List.take_left]
      rw [bytes]

/-- A complete frame comes from two real header schedules and a real
payload schedule. The initial header event is transferred before payload.
The payload need not be retained: unknown-frame chunks exist only in this ghost
trace, and DATA can already have been delivered to the application. -/
structure CompletedRun (chunk : Nat) (bytes : Bytes) (frame : RawFrame) : Type where
  typeBytes : Bytes
  lengthBytes : Bytes
  declared : Nat
  typeRun : HeaderRun chunk none .first typeBytes frame.type
  lengthRun : HeaderRun chunk (some frame.type) .first lengthBytes declared
  payloadRun : PayloadRun chunk frame.type declared frame.payload 0
  source : bytes = typeBytes ++ lengthBytes ++ frame.payload

theorem CompletedRun.meaning {chunk : Nat} {bytes : Bytes} {frame : RawFrame}
    (run : CompletedRun chunk bytes frame) (future : Bytes) :
    splitFrame (bytes ++ future) = some (frame, future) := by
  have typeMeaning := run.typeRun.meaning trivial
  have lengthMeaning := run.lengthRun.meaning trivial
  simp only [Varint.prefix, List.nil_append] at typeMeaning lengthMeaning
  have extent := run.payloadRun.extent
  simp only [Nat.add_zero] at extent
  rw [run.source]
  simp only [List.append_assoc, splitFrame,
    decodeVarint_append typeMeaning, decodeVarint_append lengthMeaning, List.nil_append]
  rw [← extent]
  simp only [List.length_append, List.take_left, List.drop_left]
  rw [ite_eq_right (by omega)]

theorem CompletedRun.chunking {firstChunk secondChunk : Nat} {bytes : Bytes}
    {firstFrame secondFrame : RawFrame} (first : CompletedRun firstChunk bytes firstFrame)
    (second : CompletedRun secondChunk bytes secondFrame) : firstFrame = secondFrame := by
  have same := (first.meaning []).symm.trans (second.meaning [])
  exact congrArg Prod.fst (Option.some.inj same)

theorem end_step (chunk kind : Nat) (future : Bytes) :
    feed chunk (payloadState kind 0) future =
      (⟨.complete, some .endFrame, false⟩, future) := by
  simp [feed, payloadState]

/-- An empty DATA frame has a header and an end event, with no payload
chunk. The HTTP engine applies DATA ordering once from these events. -/
example : (headerDone (some FrameType.data) 0).take.1 = some (.header 0 0) ∧
    (feed 1 (payloadState FrameType.data 0) []).1.take.1 = some .endFrame := by decide

def retainedHeader (state : FrameReader) : Nat :=
  match state.phase with
  | .type header | .length _ header => header.prefix.length
  | _ => 0

def retainedPayload (state : FrameReader) : Nat :=
  match state.pending with
  | some (.payload bytes) => bytes.length
  | _ => 0

theorem retained_bound {chunk : Nat} {state : FrameReader} (h : Bounded chunk state) :
    retainedHeader state ≤ 7 ∧ retainedPayload state ≤ max 1 chunk := by
  constructor
  · cases phase : state.phase with
    | type header =>
      have valid : header.Valid := by simpa [PhaseSafe, phase] using h.1
      simpa only [retainedHeader, phase] using header.retained valid
    | length kind header =>
      have valid : kind < 2 ^ 62 ∧ header.Valid := by simpa [PhaseSafe, phase] using h.1
      simpa only [retainedHeader, phase] using header.retained valid.2
    | payload kind remaining => simp [retainedHeader, phase]
    | complete => simp [retainedHeader, phase]
  · cases pending : state.pending with
    | none => simp [retainedPayload, pending]
    | some event =>
      have safe := h.2 event pending
      cases event <;> simp only [retainedPayload, pending]
      all_goals first | exact safe.2 | exact Nat.zero_le _

structure Implementation (σ : Type) where
  start : Nat → σ
  call : σ → Action → Observation × σ
  chunk : σ → Nat
  view : σ → FrameReader

/-- The runtime state includes the parser phase and the occupied result slot.
The ghost frame trace is absent. A consumer must take a result before feeding
again. The engine's admission rule additionally reserves its mandatory effects
before taking that result. -/
structure Obligations {σ : Type} (reader : Implementation σ) : Prop where
  start : ∀ chunk, reader.view (reader.start chunk) = start ∧ reader.chunk (reader.start chunk) = chunk
  call : ∀ state action,
    let expected := call (reader.chunk state) (reader.view state) action
    let actual := reader.call state action
    actual.1 = expected.1 ∧ reader.view actual.2 = expected.2 ∧ reader.chunk actual.2 = reader.chunk state

def reference : Implementation (Nat × FrameReader) where
  start chunk := (chunk, start)
  call state action := let result := call state.1 state.2 action; (result.1, (state.1, result.2))
  chunk := Prod.fst
  view := Prod.snd

theorem reference_meets : Obligations reference :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem Obligations.call_bounded {σ : Type} {reader : Implementation σ} (correct : Obligations reader)
    (state : σ) (action : Action) (safe : Bounded (reader.chunk state) (reader.view state)) :
    Bounded (reader.chunk (reader.call state action).2) (reader.view (reader.call state action).2) := by
  rw [(correct.call state action).2.2, (correct.call state action).2.1]
  exact FrameReader.call_bounded safe action

namespace Examples

def dataRun : CompletedRun 2 [0x40, 0, 0x40, 3, 11, 22, 33] ⟨0, [11, 22, 33]⟩ where
  typeBytes := [0x40, 0]
  lengthBytes := [0x40, 3]
  declared := 3
  typeRun := .more (input := [0x40]) (next := .tail 0x40 []) (by decide)
    (.value (input := [0, 0x40, 3, 11, 22, 33]) (rest := [0x40, 3, 11, 22, 33]) (by decide) rfl)
  lengthRun := .more (input := [0x40]) (next := .tail 0x40 []) (by decide)
    (.value (input := [3, 11, 22, 33]) (rest := [11, 22, 33]) (by decide) rfl)
  payloadRun := .step (input := [11, 22, 33, 4, 0]) (rest := [33, 4, 0])
    (ready := ⟨.payload 0 1, some (.payload [11, 22]), false⟩) (next := 1)
    (consumed := [11, 22]) (by decide) rfl rfl
    (.step (input := [33, 4, 0]) (rest := [4, 0])
      (ready := ⟨.payload 0 0, some (.payload [33]), false⟩) (next := 0)
      (consumed := [33]) (by decide) rfl rfl (.nil 0))
  source := rfl

example : splitFrame ([0x40, 0, 0x40, 3, 11, 22, 33] ++ [4, 0]) =
    some (⟨0, [11, 22, 33]⟩, [4, 0]) := dataRun.meaning [4, 0]

example : ¬ Nonempty (CompletedRun 2 [0, 4, 11, 22, 33] ⟨0, [11, 22, 33]⟩) := by
  rintro ⟨run⟩
  have impossible := run.meaning []
  contradiction

def occupied : FrameReader := ⟨.payload 0 1, some (.payload [11, 22]), false⟩
example : feed 2 occupied [33] = (occupied, [33]) := by decide
example : occupied.finish.1 = .blocked := by decide
example : (feed 2 occupied.take.2 [33]).1.pending = some (.payload [33]) := by decide

def unknown : FrameReader := payloadState 0x21 3
example : feed 2 unknown [11, 22, 33, 4, 0] =
    (⟨.payload 0x21 1, some (.skipped 2), false⟩, [33, 4, 0]) := by decide
example : (feed 2 unknown [11, 22, 33]).1.retainedPayload = 0 := by decide

example : (feed 2 (payloadState 0 0) [4, 0]) =
    (⟨.complete, some .endFrame, false⟩, [4, 0]) := by decide
example : (payloadState 0 1).finish.1 = .frameError := by decide
example : (headerState none (.tail 0x40 [])).finish.1 = .frameError := by decide
example : (headerState (some 0) .first).finish.1 = .frameError := by decide
example : start.finish.1 = .boundary := by decide
example : (⟨.complete, none, false⟩ : FrameReader).finish.1 = .boundary := by decide
example : feed 0 (payloadState 0 3) [11, 22, 33] =
    (⟨.payload 0 2, some (.payload [11]), false⟩, [22, 33]) := by decide

end Examples

#print axioms every_schedule
#print axioms feed_source
#print axioms retained_bound
#print axioms HeaderRun.meaning
#print axioms PayloadRun.extent
#print axioms payload_delivered
#print axioms CompletedRun.meaning
#print axioms CompletedRun.chunking
#print axioms reference_meets
#print axioms Examples.dataRun

end FrameReader

end Http3Spec.Streaming
