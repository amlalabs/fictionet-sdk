import Http2EngineSpec.Memory

namespace Http2Spec.Interface.FragmentMemory

/-- Retained field fragments include their frame padding and optional fixed
    fields, not only compressed HPACK octets. -/
def PaddingBound : Frame → Prop
  | .headers _ _ _ padding _ _ | .pushPromise _ _ padding _ _ =>
    ∀ bytes, padding = some bytes → bytes.length ≤ 255
  | _ => True

theorem split_padding_bound (padded : Bool) (payload : Bytes) (bytes : Bytes)
    (split : (Http2.splitPadded padded payload).2 = some bytes) : bytes.length ≤ 255 := by
  cases padded with
  | false => simp [Http2.splitPadded] at split
  | true =>
    simp only [Http2.splitPadded, ↓reduceIte, Option.some.injEq] at split
    rw [← split, List.length_drop]
    have width := (payload.headD 0).toNat_lt
    unfold Http2.padLengthOf
    omega

/-- Every decoded frame's padding comes from an actual one-octet Pad Length.
    Even malformed lengths cannot produce a padding list over 255 octets. -/
theorem decoded_padding (header : Http2.FrameHeader) (payload : Bytes) :
    PaddingBound (Http2.decodeBody header payload) := by
  cases kind : Http2.FrameType.ofNat header.type with
  | headers =>
    simp only [Http2.decodeBody, kind]
    split <;> change ∀ bytes, (Http2.splitPadded header.padded payload).2 = some bytes → bytes.length ≤ 255
    all_goals exact split_padding_bound header.padded payload
  | pushPromise =>
    simp only [Http2.decodeBody, kind, PaddingBound]
    exact split_padding_bound header.padded payload
  | _ => simp only [Http2.decodeBody, kind, PaddingBound]

theorem canonical_padding (frame : Frame)
    (canonical : Http2.decodeFrame frame.header frame.payload = some frame) : PaddingBound frame := by
  unfold Http2.decodeFrame at canonical
  split at canonical
  · have same := Option.some.inj canonical
    rw [← same]
    exact decoded_padding _ _
  · cases canonical

def FieldFrame : Frame → Bool
  | .headers .. | .pushPromise .. | .continuation .. => true
  | _ => false

theorem padding_overhead (padding : Option Bytes)
    (bounded : ∀ bytes, padding = some bytes → bytes.length ≤ 255) :
    (Http2.padPrefix padding).length + (Http2.padSuffix padding).length ≤ 256 := by
  cases padding with
  | none => simp [Http2.padPrefix, Http2.padSuffix]
  | some bytes =>
    have bound := bounded bytes rfl
    simp only [Http2.padPrefix, Http2.padSuffix, List.length_cons, List.length_nil]
    omega

/-- RFC 9113 sections 6.2 and 6.6: five priority octets, the padding-length
    octet and at most 255 padding octets cover the largest retained overhead. -/
theorem payload_overhead (frame : Frame) (field : FieldFrame frame = true)
    (padding : PaddingBound frame) : frame.payload.length ≤ fragmentSize frame + 261 := by
  cases frame <;> simp only [FieldFrame, Bool.false_eq_true] at field
  case headers id last complete pad priority bytes =>
    have paddingLength := padding_overhead pad padding
    cases priority <;>
      simp only [Http2.Frame.payload, Http2.encodePriority, Http2.beBytes, List.length_append,
        Wire.length_beBytes, List.length_map, List.length_cons, List.length_nil, fragmentSize]
    all_goals omega
  case pushPromise id complete pad promised bytes =>
    have paddingLength := padding_overhead pad padding
    have fixed : (Http2.beBytes promised 4).length = 4 := by simp [Http2.beBytes]
    simp only [Http2.Frame.payload, List.length_append, fragmentSize, fixed]
    omega
  case continuation => simp [Http2.Frame.payload, fragmentSize]

def Terminal (connection : Connection) : Prop :=
  connection.failure.isSome = true ∨ connection.transportClosed = true

theorem connection_error_terminal (choice : Choice) (connection : Connection) (error : ErrorCode) :
    Terminal (Advance choice connection (.connectionError error)).2 := by
  cases failure : connection.failure <;> cases closed : connection.transportClosed <;>
    simp [Terminal, Advance, failure, closed, Fail]

theorem field_type (frame : Frame) (field : FieldFrame frame = true) :
    Http2.FrameType.ofNat frame.header.type = .headers ∨
    Http2.FrameType.ofNat frame.header.type = .pushPromise ∨
    Http2.FrameType.ofNat frame.header.type = .continuation := by
  cases frame <;>
    simp_all [FieldFrame, Http2.Frame.header, Http2.Frame.frameType,
      Http2.FrameType.toNat, Http2.FrameType.ofNat]

/-- A field frame that fails typed decoding terminates the connection. The
    only codec stream-size errors are DATA and PRIORITY, never a retained
    HEADERS, PUSH_PROMISE or CONTINUATION fragment. -/
theorem checked_field_canonical (choice : Choice) (state : State) (frame : Frame)
    (decoded : Option (List Field)) (field : FieldFrame frame = true) :
    Http2.decodeFrame frame.header frame.payload = some frame ∨
      Terminal (receiveChecked choice state frame decoded).2 := by
  unfold receiveChecked
  dsimp only
  split
  · rename_i accepted
    left
    simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact accepted.2
  · right
    split
    · rename_i violation found
      rcases field_type frame field with kind | kind | kind
      all_goals cases violation.scope <;> simp only [kind]
      all_goals exact connection_error_terminal choice state.engine violation.code
    · exact connection_error_terminal choice state.engine .protocolError

/-- The open block's payload octets exceed its fragment octets by at most
    the largest overhead of each of its frames (`payload_overhead`). -/
def ValidBlock (block : Fragments) : Prop :=
  block.payload ≤ block.bytes.length + 261 * block.frames

def Valid (state : State) : Prop := ValidBlock state.fragments

theorem valid_nil : ValidBlock {} := by simp [ValidBlock]

theorem valid_guarded (condition : Bool) (block : Fragments)
    (valid : condition = false → ValidBlock block) :
    ValidBlock (if condition then {} else block) := by
  cases condition <;> simp_all [valid_nil]

theorem valid_push {block : Fragments} {frame : Frame} (before : ValidBlock block)
    (field : FieldFrame frame = true) (padding : PaddingBound frame) :
    ValidBlock (block.push frame) := by
  have overhead := payload_overhead frame field padding
  rw [fragmentSize_eq] at overhead
  simp only [ValidBlock, Fragments.push, List.length_append] at before ⊢
  omega

theorem valid_checked (choice : Choice) (state : State) (frame : Frame)
    (decoded : Option (List Field)) (field : FieldFrame frame = true)
    (kept : ((receiveChecked choice state frame decoded).2.block.isNone ||
      (receiveChecked choice state frame decoded).2.failure.isSome ||
      (receiveChecked choice state frame decoded).2.transportClosed) = false) :
    PaddingBound frame := by
  have canonical : Http2.decodeFrame frame.header frame.payload = some frame := by
    rcases checked_field_canonical choice state frame decoded field with canonical | terminal
    · exact canonical
    · rcases terminal with failed | closed
      · simp [failed] at kept
      · simp [closed] at kept
  exact canonical_padding frame canonical

/-- Every stored fragment comes from typed validation, not the arbitrary
    supplied padding list. Closed and rejected frames leave no new fragment. -/
theorem baseAdvance_valid (choice : Choice) (state : State) (input : Input)
    (before : Valid state) : Valid (baseAdvance choice state input) := by
  cases input with
  | receive frame decoded =>
    cases frame <;> unfold Valid <;> simp only [baseAdvance]
    all_goals apply valid_guarded
    all_goals intro kept
    all_goals first
      | exact before
      | exact valid_push valid_nil rfl (valid_checked choice state _ decoded rfl kept)
      | exact valid_push before rfl (valid_checked choice state _ decoded rfl kept)
  | _ =>
    unfold Valid
    simp only [baseAdvance]
    apply valid_guarded
    intro _
    exact before

theorem attempted_valid (options : Options) (state : State) (input : Input)
    (before : Valid state) : Valid (attempted options state input) := by
  let raw := baseAdvance options.receiver
    { state with wire := [], events := [], processFields := [] } input
  let paddingError := options.rejectNonzeroPadding && (match input with
    | .receive (.data _ _ p _) _ | .receive (.headers _ _ _ p _ _) _ |
      .receive (.pushPromise _ _ p _ _) _ => p.any (fun (bytes : Bytes) => bytes.any (· != 0))
    | _ => false)
  let overloaded : Bool := match input with
    | .receive frame decoded =>
      state.wire.length + state.events.length + state.processFields.length + state.fragments.frames ≥
          state.outputLimit ||
      state.fragments.bytes.length + fragmentSize frame > state.blockLimit ||
      decoded.any (fun (fields : List Field) => fieldBytes fields > state.blockLimit)
    | _ => false
  let base := if (paddingError || overloaded) && state.engine.failure.isNone &&
      !state.engine.transportClosed then
      let pair := Fail state.engine (if paddingError then .protocolError else .enhanceYourCalm)
      { state with engine := pair.2,
                   wire := pair.1.wire.map (transmission input),
                   events := pair.1.events.map (fun event => Notice.mk event none []),
                   processFields := [] }
    else raw
  have rawValid : Valid raw := baseAdvance_valid options.receiver _ input before
  have baseValid : Valid base := by
    by_cases error : ((paddingError || overloaded) && state.engine.failure.isNone &&
        !state.engine.transportClosed) = true
    · simpa only [base, error, ↓reduceIte, Valid] using before
    · simpa only [base, error, Bool.false_eq_true, ↓reduceIte] using rawValid
  cases input
  case drainWire => exact baseAdvance_valid _ _ _ before
  case drainEvent => exact baseAdvance_valid _ _ _ before
  case drainFields => exact baseAdvance_valid _ _ _ before
  case shutdown last =>
    by_cases blocked : (state.engine.role == Http2.Role.server &&
      ((state.engine.goawaySent.isNone && last != MaxWindow) ||
        (state.engine.goawaySent == some MaxWindow && last < MaxWindow &&
          state.engine.firstGoawayAt.any (fun sent => state.engine.now < sent + state.engine.rtt)))) = true
    · simpa only [attempted, blocked, ↓reduceIte] using before
    · simp only [attempted, blocked, Bool.false_eq_true, ↓reduceIte, Valid]
      apply valid_guarded
      intro _
      exact baseValid
  all_goals simp only [attempted, Bool.false_eq_true, ↓reduceIte, Valid]
  all_goals apply valid_guarded
  all_goals intro _
  all_goals exact baseValid

theorem advance_valid (options : Options) (state : State) (input : Input)
    (before : Valid state) : Valid (advance options state input) := by
  unfold advance
  split
  · change Valid (proposed options state input)
    by_cases excess : (input.peerDriven && !fits state (attempted options state input)) = true
    · simp only [proposed, excess, ↓reduceIte]
      split
      · exact valid_nil
      · exact before
    · simpa only [proposed, excess, Bool.false_eq_true, ↓reduceIte] using attempted_valid options state input before
  · exact before

theorem initial_valid (cfg : Config) (state : State) (started : cfg.start = some state) :
    Valid state := by
  unfold Config.start initial at started
  split at started
  · injection started with same
    subst state
    exact valid_nil
  · cases started

theorem reachable_valid {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state) : Valid (engine.view state) := by
  induction reachable with
  | start state started =>
    have start := obligations.start cfg
    rw [started] at start
    exact initial_valid cfg (engine.view state) start.symm
  | step state input reachable before =>
    obtain ⟨options, _, after⟩ := obligations.step cfg state input reachable
    rw [← after]
    exact advance_valid options _ input before

/-- All retained raw frame payload, including padding and priority fields,
    is bounded by the existing configured reservations at every reachable
    engine state. No new refusal point or padding rule is imposed. -/
theorem reachable_fragments_payload_bound {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    (engine.view state).fragments.payload ≤ cfg.fieldBlockLimit + 261 * cfg.queuedOutputLimit := by
  have valid : ValidBlock _ := reachable_valid engine obligations cfg state reachable
  have stored := Memory.memory_bound engine obligations cfg state reachable
  have multiplied := Nat.mul_le_mul_left 261 stored.2.2.1
  unfold ValidBlock at valid
  omega

#print axioms canonical_padding
#print axioms payload_overhead
#print axioms baseAdvance_valid
#print axioms reachable_fragments_payload_bound

end Http2Spec.Interface.FragmentMemory
