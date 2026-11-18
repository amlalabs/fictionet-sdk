import Http3EngineSpec.QueueEncoding
import Http3EngineSpec.UnknownInput

namespace Http3Engine

/-- The auxiliary facts retained by the engine while encodings wait for
their streams. A zero table can become nonzero on the first SETTINGS, so
outputs admitted at zero must remain encodable at every advertised maximum. -/
structure EncodingState (state : Connection) : Prop where
  queue : ∀ maximum, state.peerSettings.table = maximum ∨ state.peerSettings.table = 0 →
    ∀ out ∈ state.lower, LowerEncodable maximum out
  deferred : ∀ frame ∈ state.deferredControl, ∀ maximum id, VarInt id →
    LowerEncodable maximum (.frame id frame)
  streams : ∀ id row, state.streams id = some row → VarInt id
  streamCatalog : ∀ id, id ∈ state.streamIds ↔ ∃ row, state.streams id = some row
  streamDistinct : state.streamIds.Nodup
  pushes : ∀ id row, state.pushes id = some row → VarInt id ∧
    ∀ stream, row.stream = some stream → VarInt stream
  pushCatalog : ∀ id, id ∈ state.pushIds ↔ ∃ row, state.pushes id = some row
  control : ∀ id, state.localControl = some id → VarInt id
  encoder : ∀ id, state.localEncoder = some id → VarInt id
  decoder : ∀ id, state.localDecoder = some id → VarInt id
  bidi : ∀ id, state.availableBidi = some id → VarInt id
  uni : ∀ id, state.availableUni = some id → VarInt id
  feedback : FeedbackOperands state
  epoch : state.epoch < Http3Stream.counterBound

theorem EncodingState.queued {state : Connection} (valid : EncodingState state) :
    QueueEncodable state := valid.queue _ (Or.inl rfl)

theorem initial_encoding_state (c : Config) (n : Negotiated) : EncodingState (initial c n) := by
  constructor <;> simp [initial, FeedbackOperands, Http3Stream.counterBound]

theorem EncodingState.putStream {state : Connection} (valid : EncodingState state)
    (id : Nat) (row : Stream) (stream : VarInt id) : EncodingState (putStream state id row) := by
  refine { valid with streams := ?_, streamCatalog := ?_, streamDistinct := ?_ }
  · intro other found present
    simp only [Http3Engine.putStream] at present
    split at present
    · rename_i same
      simpa only [same] using stream
    · exact valid.streams other found present
  · intro other
    by_cases same : other = id
    · subst other
      by_cases present : id ∈ state.streamIds <;> simp [Http3Engine.putStream, present]
    · simp only [Http3Engine.putStream, same, ite_false]
      split
      · exact valid.streamCatalog other
      · simpa [same] using valid.streamCatalog other
  · simp only [Http3Engine.putStream]
    split
    · exact valid.streamDistinct
    · rename_i absent
      simpa using valid.streamDistinct.concat absent

theorem EncodingState.putPush {state : Connection} (valid : EncodingState state)
    (id : Nat) (row : Push) (push : VarInt id)
    (stream : ∀ id, row.stream = some id → VarInt id) : EncodingState (putPush state id row) := by
  refine { valid with pushes := ?_, pushCatalog := ?_ }
  · intro other found present
    simp only [Http3Engine.putPush] at present
    split at present
    · rename_i same
      cases present
      simpa only [same] using And.intro push stream
    · exact valid.pushes other found present
  · intro other
    by_cases same : other = id
    · subst other
      by_cases present : id ∈ state.pushIds <;> simp [Http3Engine.putPush, present]
    · simp only [Http3Engine.putPush, same, ite_false]
      split
      · exact valid.pushCatalog other
      · simpa [same] using valid.pushCatalog other

theorem EncodingState.emit {state : Connection} (valid : EncodingState state)
    (lower : List Lower) (upper : List Upper)
    (added : ∀ maximum, state.peerSettings.table = maximum ∨ state.peerSettings.table = 0 →
      ∀ out ∈ lower, LowerEncodable maximum out) : EncodingState (emit state lower upper) := by
  refine { valid with queue := ?_ }
  intro maximum compatible out member
  rcases List.mem_append.mp member with old | fresh
  · exact valid.queue maximum compatible out old
  · exact added maximum compatible out fresh

theorem EncodingState.emitUpper {state : Connection} (valid : EncodingState state)
    (upper : List Upper) : EncodingState (Http3Engine.emit state [] upper) :=
  valid.emit [] upper (by simp)

theorem EncodingState.afterSendSection {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (sec : Section) : EncodingState (afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact { valid with }

theorem EncodingState.abandon {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) : EncodingState (abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have stream := valid.streams id row found
      have next := valid.putStream id { row with decodingAbandoned := true } stream
      refine { next with feedback := ?_ }
      intro item member
      rcases List.mem_append.mp member with old | fresh
      · exact valid.feedback item old
      · simp only [List.mem_singleton] at fresh
        subst item
        exact stream

theorem EncodingState.connectionError {state : Connection} (valid : EncodingState state)
    (error : Error) (code : VarInt error.code) : EncodingState (connectionError state error) := by
  unfold Http3Engine.connectionError
  apply EncodingState.emit (state := { state with closed := true }) (by exact { valid with })
  intro maximum _ out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_close maximum error code

theorem EncodingState.emitControl {state : Connection} (valid : EncodingState state)
    (frame : Frame) (encoded : ∀ maximum id, VarInt id → LowerEncodable maximum (.frame id frame)) :
    EncodingState (emitControl state frame) := by
  unfold Http3Engine.emitControl
  split
  · rename_i id found
    apply valid.emit
    intro maximum _ out member
    simp only [List.mem_singleton] at member
    subst out
    exact encoded maximum id (valid.control id found)
  · refine { valid with deferred := ?_ }
    intro out member maximum id stream
    rcases List.mem_append.mp member with old | fresh
    · exact valid.deferred out old maximum id stream
    · simp only [List.mem_singleton] at fresh
      subst out
      exact encoded maximum id stream

theorem EncodingState.cancelStream {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (error : Error) (known : Bool) (code : VarInt error.code) :
    EncodingState (cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    have stream := valid.streams id row found
    have wireCode : VarInt
        (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
          then Error.requestCancelled else error).code := by
      split
      · unfold VarInt Error.code Http3Spec.H3Error.code; decide
      · exact code
    dsimp only
    apply EncodingState.emit
    · split
      · rename_i push kind
        split
        · exact (valid.putStream _ _ stream).abandon c id
        · rename_i stored foundPush
          apply EncodingState.putPush
          · exact (valid.putStream _ _ stream).abandon c id
          · exact (((valid.putStream id _ stream).abandon c id).pushes push stored foundPush).1
          · exact (((valid.putStream id _ stream).abandon c id).pushes push stored foundPush).2
      · exact (valid.putStream _ _ stream).abandon c id
    · intro maximum _ out member
      rcases List.mem_append.mp member with reset | stop
      · split at reset
        · simp only [List.mem_singleton] at reset
          subst out
          exact encodable_reset maximum id _ stream wireCode
        · simp at reset
      · split at stop
        · simp only [List.mem_singleton] at stop
          subst out
          exact encodable_stop maximum id _ stream wireCode
        · simp at stop

theorem EncodingState.faultResult {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (fault : Fault) (escalate : Bool) (code : VarInt fault.error.code) :
    EncodingState (faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid.connectionError fault.error code
  · exact valid.cancelStream c id fault.error false code

theorem EncodingState.replaceSettings {state : Connection} (valid : EncodingState state)
    (fresh : Settings) (compatible : state.peerSettings.table = 0 ∨ fresh.table = state.peerSettings.table) :
    EncodingState { state with peerSettings := fresh } := by
  refine { valid with queue := ?_ }
  intro maximum admitted out member
  apply valid.queue maximum _ out member
  rcases compatible with zero | same
  · exact Or.inr zero
  · simpa only [same] using admitted

theorem EncodingState.rejectPush {state : Connection} (valid : EncodingState state)
    (c : Config) (push : Nat) : EncodingState (rejectPush c state push) := by
  classical
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have ids := valid.pushes push row found
      have updated := valid.putPush push { row with cancelled := true } ids.1 ids.2
      have announced : EncodingState
          (if c.role = .server ∨ row.stream = none then
            Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true })
              (.cancelPush push)
           else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact updated.emitControl _ (fun maximum id stream => encodable_cancel_push maximum id push stream ids.1)
        · exact updated
      dsimp only
      split
      · exact announced
      · exact announced.cancelStream c _ .requestCancelled false (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem EncodingState.oversizedHeaders {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (row : Stream) (stream : VarInt id) :
    EncodingState (oversizedHeaders c state id row) := by
  classical
  unfold Http3Engine.oversizedHeaders
  split
  · apply EncodingState.emit
    · exact (valid.putStream _ _ stream).abandon c id
    · intro maximum _ out member
      rcases List.mem_append.mp member with first | stop
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
        rcases first with rfl | rfl
        · exact encodable_headers (automatic_status_fits maximum 431 (Or.inr rfl)) stream
        · exact encodable_finish maximum id stream
      · split at stop
        · simp only [List.mem_singleton] at stop
          subst out
          exact encodable_stop maximum id .noError stream (by
            unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · simp at stop
  · exact valid.cancelStream c id .message false (by
      unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem EncodingState.messageData {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (row : Stream) (bytes : Bytes) (stream : VarInt id) :
    EncodingState (messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid.emitUpper _
  · split
    · exact valid.connectionError .frameUnexpected (by
        unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    · dsimp only
      split
      · exact valid.cancelStream c id .message false (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · exact (valid.putStream _ _ stream).emitUpper _

theorem EncodingState.messageHeaders {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (row : Stream) (fields : List FieldLine) (repair : Bool)
    (stream : VarInt id) : EncodingState (messageHeaders c state id row fields repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize fields) else normalize fields) = fs
  split
  · exact valid.oversizedHeaders c id row stream
  · split
    · exact valid.connectionError .frameUnexpected (by
        unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    · split
      · split
        · split
          · exact valid.cancelStream c id .message false (by
              unfold VarInt Error.code Http3Spec.H3Error.code; decide)
          · split
            · exact valid.cancelStream c id .message false (by
                unfold VarInt Error.code Http3Spec.H3Error.code; decide)
            · split
              · exact valid.emitUpper _
              · exact (valid.putStream _ _ stream).emitUpper _
        · split
          · apply EncodingState.emit (valid.putStream _ _ stream)
            intro maximum _ out member
            split at member
            · simp only [List.mem_singleton] at member
              subst out
              exact encodable_headers (automatic_status_fits maximum 100 (Or.inl rfl)) stream
            · simp at member
          · exact valid.cancelStream c id .message false (by
              unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · split
        · exact (valid.putStream _ _ stream).emitUpper _
        · exact valid.cancelStream c id .message false (by
            unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · exact valid.connectionError .frameUnexpected (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem EncodingState.flushFeedback {state : Connection} (valid : EncodingState state) :
    EncodingState (flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · rename_i id found
    have stream := valid.decoder id found
    split
    · dsimp only
      split
      · exact valid
      · rename_i empty positive
        apply EncodingState.emit
        · exact { valid with }
        · intro maximum _ out member
          simp only [List.mem_singleton] at member
          subst out
          exact encodable_decoder maximum id _ stream (by simp only [DecoderOperands]; omega)
    · apply EncodingState.emit
      · exact { valid with feedback := by simp [FeedbackOperands] }
      · intro maximum _ out member
        obtain ⟨item, itemMember, rfl⟩ := List.mem_map.mp member
        exact encodable_decoder maximum id _ stream (valid.feedback item itemMember)

theorem EncodingState.requestCritical {state : Connection} (valid : EncodingState state)
    (kind : Critical) : EncodingState (requestCritical state kind) := by
  refine { valid with queue := ?_ }
  intro maximum compatible out member
  simp only [Http3Engine.requestCritical, List.mem_append, List.mem_filter,
    List.mem_singleton] at member
  rcases member with (old | rfl) | old
  · exact valid.queue maximum compatible out old.1
  · exact ⟨⟨valid.epoch, by cases kind <;>
      simp [criticalRequest, Critical.ticket, Http3Stream.counterBound]⟩, none, rfl⟩
  · exact valid.queue maximum compatible out old.1

theorem EncodingState.requestStartup {state : Connection} (valid : EncodingState state) :
    EncodingState (requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split
    · exact valid
    · exact valid.requestCritical _

theorem EncodingState.startup {state : Connection} (valid : EncodingState state)
    (c : Config) (config : ConfigValid c) (kind : Critical) (id : Nat) (stream : VarInt id) :
    EncodingState (startup c state kind id) := by
  cases kind with
  | control =>
    have named : EncodingState { state with opening := none, localControl := some id } :=
      { valid with control := by intro other equal; cases equal; exact stream }
    have row := named.putStream id
      { kind := .control, isLocal := true, receivingOpen := false, settingsSeen := true } stream
    refine { row with deferred := by simp [Http3Engine.startup], queue := ?_ }
    intro maximum compatible out member
    simp only [Http3Engine.startup, List.mem_append, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at member
    rcases member with ((old | (rfl | rfl)) | old) | ⟨frame, deferred, rfl⟩
    · exact valid.queue maximum compatible out old.1
    · exact encodable_prefix maximum id 0 stream (by unfold VarInt; decide)
    · exact encodable_settings config maximum id stream
    · exact valid.queue maximum compatible out old.1
    · exact valid.deferred frame deferred maximum id stream
  | encoder =>
    have named : EncodingState { state with opening := none, localEncoder := some id } :=
      { valid with encoder := by intro other equal; cases equal; exact stream }
    apply EncodingState.emit (named.putStream id _ stream)
    intro maximum _ out member
    simp only [List.mem_singleton] at member
    subst out
    exact encodable_prefix maximum id 2 stream (by unfold VarInt; decide)
  | decoder =>
    have named : EncodingState { state with opening := none, localDecoder := some id } :=
      { valid with decoder := by intro other equal; cases equal; exact stream }
    apply EncodingState.emit (named.putStream id _ stream)
    intro maximum _ out member
    simp only [List.mem_singleton] at member
    subst out
    exact encodable_prefix maximum id 3 stream (by unfold VarInt; decide)

theorem EncodingState.fold {state : Connection} (valid : EncodingState state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, EncodingState next → EncodingState (step next id)) :
    EncodingState (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

theorem EncodingState.goawayStream {state : Connection} (valid : EncodingState state)
    (c : Config) (bound id : Nat) : EncodingState (goawayStream c state bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact valid
  · split
    · split
      · exact valid.cancelStream c id .requestCancelled true (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · exact valid
    · split
      · exact valid.cancelStream c id .requestCancelled false (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · exact valid
    · exact valid

theorem EncodingState.pushDefault {state : Connection} (valid : EncodingState state)
    (push : Nat) (fallback : Push) (empty : fallback.stream = none) :
    ∀ id, ((state.pushes push).getD fallback).stream = some id → VarInt id := by
  cases found : state.pushes push with
  | none => simp [empty]
  | some row => exact (valid.pushes push row found).2

theorem EncodingState.controlFrame {state : Connection} (valid : EncodingState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool)
    (stream : VarInt id) : EncodingState (controlFrame c state id row frame duplicates) := by
  classical
  have missingError := valid.connectionError .missingSettings (by
    unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  have unexpected := valid.connectionError .frameUnexpected (by
    unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true,
    and_false, and_true, ite_false]
  case settings entries =>
      split
      · exact valid.connectionError .frameUnexpected (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · split
        · exact valid.connectionError .settings (by
            unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · split
          · exact valid.connectionError .decoderStream (by unfold VarInt Error.code; decide)
          · rename_i kept
            split
            · exact valid.connectionError .settings (by
                unfold VarInt Error.code Http3Spec.H3Error.code; decide)
            · have compatible : state.peerSettings.table = 0 ∨
                  (settingsValues entries).table = state.peerSettings.table := by
                by_cases zero : state.peerSettings.table = 0
                · exact Or.inl zero
                · exact Or.inr (by by_contra different; exact kept ⟨zero, different⟩)
              have updated := (valid.putStream id { row with settingsSeen := true } stream).replaceSettings
                (settingsValues entries) compatible
              exact { updated with }
  case goaway bound =>
      split
      · exact missingError
      rename_i received
      split
      · exact valid.connectionError .id (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · have cancelled := (show EncodingState { state with peerGoaway := some bound } from { valid with }).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream c bound sid)
        apply EncodingState.emitUpper
        split
        · apply cancelled.fold
          intro next push good
          split
          · exact good.rejectPush c push
          · exact good
        · exact cancelled
  case maxPushId push =>
      split
      · exact missingError
      rename_i received
      split
      · exact valid.connectionError .frameUnexpected (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · split
        · exact valid.connectionError .id (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · exact { valid with }
  case cancelPush push =>
      split
      · exact missingError
      rename_i received
      generalize (if c.role = .server then state.peerMaximumPush else state.sentMaximumPush) = maximum
      split
      · exact valid.connectionError .id (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · rename_i permitted
        split
        · exact valid.connectionError .id (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · split
          · exact valid
          · have pushBound : VarInt push := by
              by_contra invalid
              exact permitted (Or.inl invalid)
            have updated := valid.putPush push
              { (state.pushes push).getD { firstSeen := state.now } with cancelled := true }
              pushBound (valid.pushDefault push { firstSeen := state.now } rfl)
            split
            · exact updated
            · exact updated.cancelStream c _ .requestCancelled false (by
                unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  case unknown kind bytes =>
      split
      · exact missingError
      rename_i received
      split
      · exact receiveUnknown_preserves (P := EncodingState) _ _ _ { valid with }
          (valid.connectionError .excessiveLoad (by unfold VarInt Error.code Http3Spec.H3Error.code; decide))
      · exact valid.connectionError .frameUnexpected (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  case data | headers | pushPromise =>
      split
      · exact missingError
      · exact unexpected

theorem EncodingState.attachPushFields {state : Connection} (valid : EncodingState state)
    (push : Push) (fields : List FieldLine)
    (stream : ∀ id, push.stream = some id → VarInt id) :
    EncodingState (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  split
  · exact valid
  · rename_i id found
    split
    · exact valid
    · exact valid.putStream id _ (stream id found)

theorem EncodingState.promiseFields {state : Connection} (valid : EncodingState state)
    (c : Config) (parent push : Nat) (raw : List FieldLine) (repair : Bool) (pid : VarInt push) :
    EncodingState (promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
  have prior : ∀ id, previous.stream = some id → VarInt id := by
    rw [← previousEq]
    exact valid.pushDefault push _ rfl
  split
  · exact valid
  · split
    · exact valid.connectionError .general (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
    · split
      · exact valid.cancelStream c parent .message false (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · split
        · exact valid.cancelStream c parent .message false (by
            unfold VarInt Error.code Http3Spec.H3Error.code; decide)
        · generalize decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound) = usable
          let row : Push := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
          have named := valid.putPush push row pid prior
          let counted := { Http3Engine.putPush state push row with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have numbered : EncodingState counted := { named with }
          have attached := numbered.attachPushFields row fields prior
          split
          · exact attached.emitUpper _
          · cases hasStream : previous.stream with
            | none =>
              simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
                (fun maximum id stream => encodable_cancel_push maximum id push stream pid)
            | some sid =>
              have cancelled := attached.cancelStream c sid .requestCancelled false (by
                unfold VarInt Error.code Http3Spec.H3Error.code; decide)
              cases foundRow : state.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

#print axioms initial_encoding_state
#print axioms EncodingState.abandon
#print axioms EncodingState.emitControl
#print axioms EncodingState.startup
#print axioms EncodingState.controlFrame
#print axioms EncodingState.promiseFields

end Http3Engine
