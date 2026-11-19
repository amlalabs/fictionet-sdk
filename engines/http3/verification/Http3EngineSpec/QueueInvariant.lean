import Http3EngineSpec.QueueSending
import Http3EngineSpec.UnknownInput
import Http3EngineSpec.QueueLifecycle
import Http3EngineSpec.QueueReceiving

/-! Protocol encodings are retained through every finite engine execution.
The invariant is established from initial state and checked admission rules;
it is not an assumption made by the implementation's writer. -/

namespace Http3Engine

theorem EncodingState.drain {state : Connection} (valid : EncodingState state)
    (lowerCount upperCount : Nat) :
    EncodingState { state with lower := state.lower.drop lowerCount, upper := state.upper.drop upperCount } := by
  refine { valid with queue := ?_ }
  intro maximum compatible out member
  exact valid.queue maximum compatible out (List.mem_of_mem_drop member)

theorem EncodingState.core {c : Config} (configuration : ConfigValid c)
    {before after : Connection} {event : Event} (valid : EncodingState before)
    (transition : CoreStep c before event after) : EncodingState after := by
  cases transition with
  | startup => exact valid.requestStartup.flushFeedback
  | openQpack kind _ => exact valid.requestCritical kind
  | allocate direction allowed => exact valid.allocate c direction allowed
  | abandonAllocation direction id allowed => exact valid.abandonAllocation direction id allowed
  | retireStream id _ => exact valid.retireStream id
  | retirePush push _ => exact valid.retirePush push
  | allocated request id _ _ _ _ _ fresh =>
      exact valid.allocationComplete request id fresh.1
  | allocationFailed request reason _ _ _ _ => exact valid.allocationFailed request reason
  | opened request kind id _ _ _ _ fresh =>
      exact (valid.startup c configuration kind id fresh.1).flushFeedback
  | openFailed request reason _ _ _ => exact valid.startupFailed reason
  | peerOpen id provider _ => exact valid.peerOpen c id provider.1
  | «prefix» id kind stop _ _ => exact valid.peerPrefix c id kind stop
  | pushId id push _ _ => exact valid.peerPushId c id push
  | frame id raw limits row duplicates excess repair _ _ _ _ _ _ =>
      exact valid.receiveFrame c id (decodedPeerFrame limits c before row raw) duplicates excess repair
  | sectionPrefix id push pfx _ _ => exact valid.receiveSectionPrefix c id push pfx
  | sectionRequired id push encoded _ _ _ => exact valid.receiveSectionRequired c id push encoded
  | sectionComplete id head limits bytes duplicates excess repair _ _ _ =>
      exact valid.receiveSectionComplete c id (completedPeerSection head limits bytes) duplicates excess repair
  | sectionTooLarge id _ _ _ _ _ _ => exact valid.receiveSectionTooLarge c id
  | dataChunk id bytes _ _ _ => exact valid.receiveFrame c id (.data bytes) false false false
  | encoder id instruction _ => exact valid.receiveEncoder c id instruction
  | decoder id instruction _ => exact valid.receiveDecoder id instruction
  | malformed id fault allowed escalate =>
      exact valid.faultResult c id fault escalate (codecFault_bounded allowed)
  | finish id _ => exact valid.receiveFinish c id
  | reset id error _ _ => exact valid.receiveReset c id error
  | stop id error _ _ => exact valid.receiveStop c id error
  | ignored => exact receiveUnknown_preserves (P := EncodingState) _ _ _ { valid with } (valid.connectionError .excessiveLoad (by unfold VarInt Error.code Http3Spec.H3Error.code; decide))
  | resume id duplicates excess repair => exact valid.resume c id duplicates excess repair
  | request _ _ _ _ _ allowed => exact valid.sendRequest allowed
  | headers _ _ _ _ _ allowed => exact valid.sendHeaders allowed
  | data _ _ _ allowed => exact valid.sendData allowed
  | finishSending _ _ _ allowed => exact valid.finishSending allowed
  | promise _ _ _ _ _ allowed => exact valid.sendPromise allowed
  | openPush _ _ allowed => exact valid.openPush allowed
  | increasePush _ allowed => exact valid.increasePush allowed
  | cancelPush _ allowed => exact valid.cancelPush allowed
  | cancelReceivedPush push _ => exact valid.rejectPush c push
  | cancelRequest id error allowed =>
      obtain ⟨row, _, allowed⟩ := allowed
      exact valid.cancelStream c id error _ (cancelRequest_bounded allowed)
  | stopReading _ _ allowed => exact valid.stopReading allowed
  | goaway _ allowed => exact valid.sendGoaway allowed
  | encode instruction _ table _ => exact valid.encodeInstruction instruction table
  | feedbackOne _ _ allowed => exact valid.feedbackOne _ allowed
  | unknownFrame _ _ _ allowed => exact valid.sendUnknown allowed
  | unknownStream _ _ _ _ allowed => exact valid.openUnknown allowed
  | tick => exact { valid with }
  | activity => exact { valid with }
  | earlyOutcome _ accepted _ _ => exact valid.earlyOutcome c accepted
  | earlyRestarted _ epoch _ _ fresh _ => exact EncodingState.earlyRestarted c _ epoch fresh.2
  | expirePush push row found _ _ _ =>
      split
      · exact valid
      · exact (valid.putPush push { row with cancelled := true }
          (valid.pushes push row found).1 (valid.pushes push row found).2).cancelStream
          c _ .requestCancelled false (by unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  | excessive => exact valid.connectionError .excessiveLoad (by
      unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  | keepalive =>
      apply valid.emit
      intro maximum _ out member
      simp only [List.mem_singleton] at member
      subst out
      exact ⟨True.intro, none, rfl⟩
  | idleClose => exact EncodingState.emitUpper (by exact { valid with }) _
  | gracefulClose | abortConnection => exact valid.connectionError .noError (by
      unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  | transportClosed cause _ => exact valid.providerClosed c cause
  | tunnelFailure id _ => exact valid.cancelStream c id .connect false (by
      unfold VarInt Error.code Http3Spec.H3Error.code; decide)
  | originInvalid =>
      apply EncodingState.emitUpper
      apply EncodingState.fold (by exact { valid with })
      intro next push holds
      exact holds.rejectPush c push
  | fallback => exact valid.emitUpper _
  | drain lower upper _ _ _ => exact valid.drain lower upper

theorem EncodingState.completeResponse {state next : Connection} (valid : EncodingState state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : completeResponse c state id fields sec body = some next) : EncodingState next := by
  unfold Http3Engine.completeResponse at accepted
  cases headers : Http3Engine.sendHeaders c state id fields sec true with
  | none => simp [headers] at accepted
  | some headerState =>
    have headerValid := valid.sendHeaders headers
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : headerState.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · exact headerValid.finishSending accepted
        · cases data : Http3Engine.sendData c headerState id body with
          | none => simp [data] at accepted
          | some sent =>
            exact (headerValid.sendData data).finishSending
              (by simpa only [data, Option.bind_some] using accepted)

theorem EncodingState.replaceLower {state : Connection} (valid : EncodingState state)
    (lower : List Lower) (subset : ∀ out ∈ lower, out ∈ state.lower) :
    EncodingState { state with lower := lower } := by
  refine { valid with queue := ?_ }
  intro maximum compatible out member
  exact valid.queue maximum compatible out (subset out member)

theorem EncodingState.result {c : Config} (configuration : ConfigValid c)
    {before after : Connection} {event : Event} (valid : EncodingState before)
    (transition : Result c before event after) : EncodingState after := by
  classical
  cases transition with
  | core _ step => exact valid.core configuration step
  | escalate _ id error _ _ _ kind =>
    apply valid.connectionError error
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
    rcases kind with rfl | rfl | rfl | rfl | rfl <;>
      unfold VarInt Error.code Http3Spec.H3Error.code <;> decide
  | errorResponse next id row status fields sec clean core _ detected _ found _ _ _ _ _ encoded _ =>
    have nextValid := valid.core configuration core
    obtain ⟨added, produced, _⟩ := detected
    have retained := nextValid.replaceLower before.lower (by
      intro out member
      rw [produced]
      exact List.mem_append_left _ member)
    have stream := valid.streams id row found
    apply EncodingState.emit (retained.afterSendSection c id sec)
    intro maximum compatible out member
    have fits : SectionFits maximum sec 0 := encodesFields_fits_at encoded (by
      simpa only [afterSendSection_settings] using compatible)
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (rfl | member) | member
    · exact encodable_headers fits stream
    · cases clean <;> simp at member <;> subst out
      · exact encodable_reset maximum id .message stream (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · exact encodable_finish maximum id stream
    · split at member
      · simp only [List.mem_singleton] at member
        subst out
        exact encodable_stop maximum id .message stream (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · cases member
  | finalInsteadOfContinue next base response id fields sec body core continued baseState accepted =>
    have nextValid := valid.core configuration core
    have retained := nextValid.replaceLower before.lower (by
      intro out member
      rw [continued]
      exact List.mem_append_left _ member)
    subst base
    exact retained.completeResponse accepted
  | otherOversizedStatus next id row status fields sec added core found produced _ _ _ _ encoded _ =>
    have nextValid := valid.core configuration core
    have stream := valid.streams id row found
    apply EncodingState.afterSendSection (c := c)
    refine { nextValid with queue := ?_ }
    intro maximum compatible out member
    rcases List.mem_append.mp member with old | changed
    · exact nextValid.queue maximum compatible out (by
        rw [produced]
        exact List.mem_append_left _ old)
    · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp changed
      split
      · exact encodable_headers (encodesFields_fits_at encoded compatible) stream
      · exact nextValid.queue maximum compatible original (by
          rw [produced]
          exact List.mem_append_right _ originalMember)
  | cancelAfterReset id row error input _ _ _ _ _ _ =>
    exact (valid.receiveReset c id error).cancelStream c id _ _ (by
      split <;> unfold VarInt Error.code Http3Spec.H3Error.code <;> decide)

theorem EncodingState.wireChoices {before result chosen : Connection}
    (valid : EncodingState result) (choices : WireChoices before result chosen) :
    EncodingState chosen := by
  rcases choices with rfl | ⟨old, fresh, produced, sizes, choices, rfl⟩
  · exact valid
  · refine { valid with queue := ?_ }
    intro maximum compatible
    have encoded : QueueEncodable { result with peerSettings := { result.peerSettings with table := maximum } } :=
      valid.queue maximum compatible
    have selected : WireChoices before
        { result with peerSettings := { result.peerSettings with table := maximum } }
        { result with peerSettings := { result.peerSettings with table := maximum }, lower := before.lower ++ fresh } :=
      Or.inr ⟨old, fresh, produced, sizes, choices, rfl⟩
    exact wireChoices_queue_encodable encoded selected

theorem EncodingState.closeNotifications {after : Connection} (valid : EncodingState after)
    (c : Config) (before : Connection) : EncodingState (closeNotifications c before after) := by
  classical
  unfold Http3Engine.closeNotifications
  split
  · apply valid.fold
    intro next id good
    split
    · exact good
    · exact good.emitUpper _
  · exact valid

theorem EncodingState.step {c : Config} (configuration : ConfigValid c)
    {before after : Connection} {event : Event} (valid : EncodingState before)
    (transition : Step c before event after) : EncodingState after := by
  rcases transition with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · exact ((valid.result configuration result).wireChoices choices).closeNotifications c before
  · exact valid.drain lower upper

theorem EncodingState.run {c : Config} (configuration : ConfigValid c)
    {before after : Connection} {events : List Event} (valid : EncodingState before)
    (execution : Run c before events after) : EncodingState after := by
  induction execution with
  | nil => exact valid
  | cons before next final event rest transition tail ih =>
    exact ih (valid.step configuration transition)

/-- Every queued command in every finite execution has a protocol encoding
and legal QUIC operands. Peer stream IDs enter only through the named
RFC 9000 section 2.1 provider guard on `CoreStep.peerOpen`. -/
theorem run_queue_encodable {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {after : Connection}
    (execution : Run c (initial c negotiated) events after) : QueueEncodable after :=
  ((initial_encoding_state c negotiated).run configuration execution).queued

/-- The queue invariant is a consequence of the implementation's initial
state and step refinement obligations, for its actual reachable states. -/
theorem Interface.Obligations.reachable_queue_encodable {σ : Type} {trust : SetupTrust}
    {impl : Interface.Engine σ} (ob : Interface.Obligations trust impl)
    {config : Config} {state : σ} (configuration : ConfigValid config)
    (reachable : impl.Reachable trust config state) : QueueEncodable (impl.view state) := by
  have invariant : EncodingState (impl.view state) := by
    induction reachable with
    | start negotiated valid facts source sup =>
      rw [ob.start config negotiated valid facts source sup]
      exact initial_encoding_state config negotiated
    | step event reachable accepted ih =>
      exact ih.step configuration (ob.stepSound config _ event _ configuration reachable accepted)
  exact invariant.queued

/-- Queue encodability is discharged by `Run`/reachability, rather than
assumed from the writer. A conforming writer never reports `.unencodable`
for a command the engine queued. -/
theorem Interface.Obligations.queued_write_ne_unencodable {σ : Type} {trust : SetupTrust}
    {impl : Interface.Engine σ} (ob : Interface.Obligations trust impl)
    {config : Config} {state : σ} {out : Lower} (configuration : ConfigValid config)
    (reachable : impl.Reachable trust config state) (member : out ∈ (impl.view state).lower) :
    impl.write state out ≠ .unencodable :=
  ob.queued_writer_encodes config state out configuration reachable
    (ob.reachable_queue_encodable configuration reachable) member

/-- The implementation-facing queue obligation. The theorem below derives
it from the existing engine/codec obligations; implementers do not get to
assume this invariant to justify their steps. This is encoding, not a promise
of peer flow-control credit or a legal cumulative QUIC send offset. The QUIC
fit must supply those acceptance conditions, correlated fresh local stream
allocations, and the peer stream ID guarantee on `CoreStep.peerOpen`. -/
def Interface.QueueObligation {σ : Type} (trust : SetupTrust) (impl : Interface.Engine σ) : Prop :=
  ∀ config state, ConfigValid config → impl.Reachable trust config state →
    ∀ out ∈ (impl.view state).lower,
      LowerEncodable (impl.view state).peerSettings.table out ∧ impl.write state out ≠ .unencodable

theorem Interface.Obligations.queue {σ : Type} {trust : SetupTrust}
    {impl : Interface.Engine σ} (ob : Interface.Obligations trust impl) :
    Interface.QueueObligation trust impl := by
  intro config state configuration reachable out member
  exact ⟨ob.reachable_queue_encodable configuration reachable out member,
    ob.queued_write_ne_unencodable configuration reachable member⟩

#print axioms EncodingState.core
#print axioms EncodingState.result
#print axioms EncodingState.step
#print axioms run_queue_encodable
#print axioms Interface.Obligations.reachable_queue_encodable
#print axioms Interface.Obligations.queued_write_ne_unencodable
#print axioms Interface.Obligations.queue

end Http3Engine
