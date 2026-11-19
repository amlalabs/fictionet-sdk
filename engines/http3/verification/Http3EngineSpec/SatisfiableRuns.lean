import Http3EngineSpec.Satisfiable
import Http3EngineSpec.MessageSending

noncomputable section

namespace Http3Engine.Satisfiable

open Interface

/-- The corrected contract rejects the old zero-storage, never-starting
counterexample for every engine, independently of its transition choices. -/
theorem zero_capacity_rejected {σ : Type} (impl : Engine σ) (trust : SetupTrust)
    (zero : (impl.capacity (impl.start config negotiated)).mandatory = 0) :
    ¬ Obligations trust impl := by
  intro meets
  have floor := meets.startFloor config negotiated config_valid
  unfold Output.Floor Output.startupCharge at floor
  rw [zero] at floor
  omega

/-- An engine that supports no configuration has no reachable state, and
the contract rejects it for every trust (owner decision 1: the supported
domain is never empty). -/
theorem unsupported_rejected {σ : Type} (impl : Engine σ) (trust : SetupTrust)
    (none : ∀ c, ¬ impl.supports c) : ¬ Obligations trust impl := by
  intro meets
  obtain ⟨c, _, _, _, sup⟩ := meets.supported
  exact none c sup

/-- A valid request delivers its actual fields and content before FIN. -/
def deliveredFields : List FieldLine := grammarGet
def deliveredSection : Section := literalSection grammarGet
def deliveredRow : Stream :=
  { requestStream with
    receiving := { phase := .body, fields := deliveredFields, length := none }
    requestFields := deliveredFields
    processed := true }
def deliveredHeaders : Connection :=
  emit (putStream t1 0 deliveredRow) [] [.request 0 (applicationFields deliveredFields)]
def deliveredData : Connection :=
  emit (putStream deliveredHeaders 0
    { deliveredRow with receiving := { deliveredRow.receiving with content := 2 } })
    [] [.data 0 [65, 66]]
def finishedRow : Stream :=
  { deliveredRow with
    receivingOpen := false
    receiving := { deliveredRow.receiving with content := 2, phase := .finished, complete := true } }
def deliveredFinish : Connection :=
  emit (putStream deliveredData 0 finishedRow) [] [.complete 0]
def stoppedRow : Stream := { finishedRow with sendingOpen := false }
def deliveredStop : Connection :=
  emit (putStream deliveredFinish 0 stoppedRow) [.reset 0 .noError] []
def deliveredStartup : Connection := flushFeedback (requestStartup deliveredStop)
def deliveredRetired : Connection := retireStream deliveredStartup 0

theorem delivered_fields_valid : RequestFields deliveredFields serverConfig.http.mandatoryAuthority := by
  refine ⟨⟨by decide +kernel, by decide +kernel, fun _ => Or.inl (by decide +kernel)⟩, ?_⟩
  decide +kernel

/-- The receiver's grammar admits the delivered request: the common field
grammar, the request pseudo-header rules, and no Content-Length to reject. -/
theorem delivered_fields_receivable :
    ReceivingRequestFields deliveredFields serverConfig.http.mandatoryAuthority := by
  refine ⟨⟨delivered_fields_valid.1.1, delivered_fields_valid.1.2.1⟩, delivered_fields_valid.2, ?_⟩
  unfold ReceivedFieldLength
  decide +kernel

theorem first_section_ready : SectionReady t1 0 := by
  intro row found
  have same : t1.streams 0 = some requestStream := by decide
  rw [same] at found
  cases found
  rfl

theorem delivered_headers :
    receiveFrame serverConfig t1 0 (.headers deliveredSection) false false false = deliveredHeaders := by
  classical
  have found : t1.streams 0 = some requestStream := by decide
  have prefixValid : PrefixValid (settingsValues serverConfig.localSettings).table 0 deliveredSection := by
    unfold PrefixValid
    decide +kernel
  have decoded : decodeSection serverConfig.staticTable t1.qpack.decoding deliveredSection =
      some (grammarGet, []) := by decide +kernel
  have push : PushReady t1 requestStream := by intro id h; cases h
  have fields := delivered_fields_receivable
  have limit : ¬ ∃ maximum, (settingsValues serverConfig.localSettings).fields = some maximum ∧
      maximum < fieldSize grammarGet := by
    simp [settingsValues, serverConfig]
    decide +kernel
  have expects : ¬ ExpectsContinue deliveredFields := by
    have empty : values deliveredFields "expect" = [] := by decide +kernel
    simp [ExpectsContinue, empty]
  have noPlacement : ¬ ∃ error, placementError serverConfig t1 requestStream (.headers deliveredSection) = some error := by
    simp [placementError, requestStream]
  have noPrefix : ¬ ∃ sec, (Frame.headers deliveredSection).sec = some sec ∧
      ¬ PrefixValid (settingsValues serverConfig.localSettings).table t1.qpack.decoding.insertCount sec := by
    rintro ⟨sec, equal, bad⟩
    cases equal
    exact bad prefixValid
  have sizeReady : ¬ ∃ sec maximum, (Frame.headers deliveredSection).sec = some sec ∧
      (settingsValues serverConfig.localSettings).fields = some maximum ∧ maximum < sec.minimumSize := by
    rintro ⟨sec, maximum, same, advertised, tooLarge⟩
    cases same
    have limit : maximum = 16384 := by simpa [serverConfig, settingsValues] using advertised.symm
    subst maximum
    have bounded : deliveredSection.minimumSize ≤ 16384 := by decide +kernel
    omega
  have noBlock : ¬ ((Frame.headers deliveredSection).unknownType = false ∧
      (requestStream.pending ≠ [] ∨ ¬ PushReady t1 requestStream ∨
        ∃ sec, (Frame.headers deliveredSection).sec = some sec ∧ t1.qpack.decoding.insertCount < sec.required) ∧
      (requestStream.kind = .request ∨ ∃ push, requestStream.kind = .push push)) := by
    rintro ⟨_, blocked, _⟩
    rcases blocked with empty | unready | ⟨sec, equal, smaller⟩
    · exact empty rfl
    · exact unready push
    · cases equal
      exact Nat.not_lt_zero _ smaller
  unfold receiveFrame
  simp only [found]
  rw [ite_eq_right (show ¬ ¬ requestStream.receivingOpen = true by decide),
    ite_eq_right (show ¬ requestStream.kind = .ignored by decide), ite_eq_right noPlacement,
    ite_eq_right noPrefix, ite_eq_right sizeReady, ite_eq_right noBlock]
  change decodeFrameSection serverConfig t1 0 requestStream (.headers deliveredSection) deliveredSection false false = _
  have limited : decodeWithMaximum serverConfig.staticTable t1.qpack.decoding deliveredSection
      (settingsValues serverConfig.localSettings).fields = .complete grammarGet [] := by
    change decodeWithMaximum _ _ _ (some 16384) = _
    apply FieldDecode.limited_complete decoded
    decide +kernel
  unfold decodeFrameSection
  rw [limited]
  simp only [Bool.false_eq_true, false_and, ite_false,
    show deliveredSection.required = 0 from rfl, ite_true]
  have notResponse : ¬ ReceivingResponse serverConfig requestStream := by
    simp [ReceivingResponse, serverConfig, requestStream]
  unfold messageHeaders
  simp only [Bool.false_eq_true, ite_false,
    show normalize grammarGet = deliveredFields by decide +kernel]
  rw [ite_eq_right limit, ite_eq_right (show ¬ requestStream.tunnel = true by decide)]
  change (if ReceivingResponse serverConfig requestStream then _ else _) = _
  rw [ite_eq_right notResponse, ite_eq_left fields]
  simp only [expects, false_and, ite_false]
  rw [show contentLength deliveredFields = none by decide +kernel]
  rfl

theorem delivered_data :
    receiveFrame serverConfig deliveredHeaders 0 (.data [65, 66]) false false false = deliveredData := by
  have found : deliveredHeaders.streams 0 = some deliveredRow := by decide +kernel
  have push : PushReady deliveredHeaders deliveredRow := by intro id h; cases h
  rw [receiveFrame_data_not_pending (found := found) (by
    intro r h
    rw [found] at h
    cases h
    exact ⟨rfl, push⟩) rfl (by decide) (by simp [placementError, deliveredRow, requestStream])]
  simp [processFrame, messageData, deliveredRow, requestStream, LengthApplies, deliveredData]

theorem delivery_effects :
    deliveredFinish.upper = [.request 0 (applicationFields deliveredFields), .data 0 [65, 66], .complete 0] ∧
    (deliveredFinish.streams 0).map (fun r => (r.receiving.content, r.receiving.complete)) = some (2, true) ∧
    deliveredFinish.closed = false := by
  refine ⟨rfl, ?_, rfl⟩
  decide +kernel

theorem delivered_retirable : Retirable serverConfig deliveredStartup 0 := by
  refine ⟨stoppedRow, ?_⟩
  decide +kernel

theorem delivered_retire_selected :
    dispatch serverConfig deliveredStartup .service = some (.retireStream 0) := by
  have unique : ∀ id, Retirable serverConfig deliveredStartup id → id = 0 := by
    intro id h
    obtain ⟨r, found, _⟩ := h
    by_contra other
    have absent : deliveredStartup.streams id = none := by
      simp [deliveredStartup, deliveredStop, deliveredFinish, deliveredData, deliveredHeaders,
        flushFeedback, requestStartup, requestCritical, nextCritical,
        putStream, emit, t1, t0, initial, other]
    rw [absent] at found
    cases found
  have chosen : retireCandidate serverConfig deliveredStartup = some 0 := by
    cases found : retireCandidate serverConfig deliveredStartup with
    | none => exact False.elim (retireCandidate_none found 0 delivered_retirable)
    | some id => rw [unique id (retireCandidate_some found)]
  have pending : deliveredStartup.opening ≠ none := by decide +kernel
  have decoder : deliveredStartup.localDecoder = none := by decide +kernel
  have live : deliveredStartup.closed = false := by decide +kernel
  have current : deliveredStartup.restartPending = none := by decide +kernel
  simp [dispatch, pending, decoder, live, current, chosen]

/-- A complete peer frame is the protocol parse of its octets: the step's
event carries the frame the parsers decoded from `raw`. -/
theorem frame_step {c : Config} {s : Connection} {id : Nat} {raw : Http3Spec.RawFrame}
    {limits : Qpack.Limits} {row : Stream} {frame : Frame} (duplicates excess repair : Bool)
    (found : s.streams id = some row) (source : FramedSource row)
    (typeBound : VarInt raw.type) (lengthBound : VarInt raw.payload.length)
    (decoded : decodePeerFrame limits c s row raw = .ok frame) (ready : FrameReady s id frame) :
    CoreStep c s (.frame id frame duplicates excess repair)
      (receiveFrame c s id frame duplicates excess repair) := by
  have same : decodedPeerFrame limits c s row raw = frame := by
    simp only [decodedPeerFrame, decoded, Except.toOption, Option.getD_some]
  have core := CoreStep.frame (c := c) s id raw limits row duplicates excess repair found source
    typeBound lengthBound (by rw [decoded]; rfl) (by rw [same]; exact ready)
  rwa [same] at core

/-- The delivered request's actual HEADERS payload: the prefix (Required
Insert Count 0, Base 0), then each field as a literal with a literal name,
without Huffman coding (RFC 9204 sections 4.5.1 and 4.5.6). -/
def deliveredPayload : Bytes :=
  [0, 0] ++ [0x27, 0] ++ ascii ":method" ++ [3] ++ ascii "GET" ++
    [0x27, 0] ++ ascii ":scheme" ++ [5] ++ ascii "https" ++
    [0x27, 3] ++ ascii ":authority" ++ [9] ++ ascii "[::1]:443" ++
    [0x25] ++ ascii ":path" ++ [8] ++ ascii "/p?q=%20"

def deliveredFrameWire : Http3Spec.RawFrame := ⟨1, deliveredPayload⟩

theorem deliveredFrame_decoded :
    decodePeerFrame Qpack.floorLimits serverConfig t1 requestStream deliveredFrameWire =
      .ok (.headers deliveredSection) := by
  have parsed : Qpack.Interface.readSection Qpack.floorLimits deliveredPayload =
      .ok (⟨0, false, 0⟩, deliveredSection.lines) := by decide +kernel
  change decodePeerFields Qpack.floorLimits serverConfig t1 requestStream
    (.headers ⟨0, 0, 0, false, 0, []⟩) deliveredPayload = _
  simp only [decodePeerFields, requestStream, placementError, Bool.true_and,
    Bool.false_or, Bool.and_self, parsed, Frame.withSection]
  rfl

theorem peerOpen_t0_step : CoreStep serverConfig t0 (.peerOpen 0) t1 := by
  have core := CoreStep.peerOpen (c := serverConfig) t0 0
    ⟨by unfold ProviderStreamId VarInt; decide, by decide⟩
    ⟨rfl, by intro push previous found; change (none : Option Push) = some previous at found; cases found⟩
    (by decide)
  rwa [peerOpen_t0] at core

theorem headers_t1_step :
    CoreStep serverConfig t1 (.frame 0 (.headers deliveredSection) false false false) deliveredHeaders := by
  have core := frame_step (c := serverConfig) false false false
    (show t1.streams 0 = some requestStream by decide) ⟨rfl, Or.inr (Or.inl rfl)⟩
    (by unfold VarInt deliveredFrameWire; decide) (by unfold VarInt; decide +kernel)
    deliveredFrame_decoded first_section_ready
  rwa [delivered_headers] at core

/-- One concrete core edge, including reservation and the actual commit. -/
theorem model_core_edge {c : Config} {before after : Connection} {event : Event}
    (live : before.closed = false) (restart : before.restartPending = none)
    (early : before.earlyPending = false) (core : CoreStep c before event after)
    (computed : coreNext c before event = after) (stays : after.closed = false)
    (fits : Output.Bounded (capacity.withFloor c) after) :
    (model capacity).step (c, before) event = some (c, after) := by
  have cand : candidate c before event = after := by
    simp only [candidate, computed]
    exact closeNotifications_open stays
  rw [← cand]
  exact model_step_candidate (by rw [cand]; exact step_live live (ready_of restart early) core stays)
    (by rw [cand]; exact fits)

/-- A valid GET is delivered, its DATA and FIN are consumed, its sending
half is stopped, and an engine-selected service turn reclaims the row. -/
theorem delivery_model_run :
    (model capacity).run ((model capacity).start serverConfig negotiated)
      [.peerOpen 0, .frame 0 (.headers deliveredSection) false false false,
        .dataChunk 0 [65, 66], .finish 0, .stop 0 .noError, .sendOpportunity, .retireStream 0] =
      some (serverConfig, deliveredRetired) := by
  have fits : Output.Bounded (capacity.withFloor serverConfig) t1 ∧
      Output.Bounded (capacity.withFloor serverConfig) deliveredHeaders ∧
      Output.Bounded (capacity.withFloor serverConfig) deliveredData ∧
      Output.Bounded (capacity.withFloor serverConfig) deliveredFinish ∧
      Output.Bounded (capacity.withFloor serverConfig) deliveredStop ∧
      Output.Bounded (capacity.withFloor serverConfig) deliveredStartup ∧
      Output.Bounded (capacity.withFloor serverConfig) deliveredRetired := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Output.Capacity.withFloor_bounded <;>
      unfold Output.Bounded <;> decide +kernel
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fits
  have e1 := model_core_edge (by decide) (by decide) (by decide)
    peerOpen_t0_step peerOpen_t0 (by decide) b1
  have e2 := model_core_edge (by decide) (by decide) (by decide)
    headers_t1_step delivered_headers (by decide +kernel) b2
  have found : deliveredHeaders.streams 0 = some deliveredRow := by decide +kernel
  have ready : DataReady deliveredHeaders 0 := by
    intro r h
    rw [found] at h
    cases h
    exact ⟨rfl, fun _ h => nomatch h⟩
  have e3 := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.dataChunk (c := serverConfig) deliveredHeaders 0 [65, 66] (by unfold VarInt; decide)
      ⟨deliveredRow, found, rfl, Or.inr (Or.inl rfl)⟩ ready)
    rfl (by rw [delivered_data]; decide +kernel) (by rwa [delivered_data])
  rw [delivered_data] at e3
  have finishComputed : receiveFinish serverConfig deliveredData 0 = deliveredFinish := by
    simp [receiveFinish, processFinish, deliveredData, deliveredHeaders, putStream, emit,
      deliveredRow, requestStream, LengthComplete, deliveredFinish, finishedRow]
  have stopComputed : receiveStop serverConfig deliveredFinish 0 .noError = deliveredStop := by
    have row : deliveredFinish.streams 0 = some finishedRow := by decide +kernel
    have code : peerCode serverConfig finishedRow .noError = .noError := by decide +kernel
    unfold receiveStop
    simp only [row, code]
    simp [deliveredFinish, putStream, emit, finishedRow, deliveredRow, requestStream,
      serverConfig, deliveredStop, stoppedRow,
      show (Error.noError == Error.requestRejected) = false by decide]
  have e4 := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.finish (c := serverConfig) deliveredData 0 (by unfold ProviderStreamId VarInt; decide)
      (Or.inl (by decide))) rfl
    (by rw [finishComputed]; exact delivery_effects.2.2) (by rwa [finishComputed])
  rw [finishComputed] at e4
  have e5 := model_core_edge delivery_effects.2.2 (by decide +kernel) (by decide +kernel)
    (CoreStep.stop (c := serverConfig) deliveredFinish 0 .noError (by unfold ProviderStreamId VarInt; decide)
      (by unfold ProviderApplicationError VarInt; decide) (Or.inl (by decide))) rfl
    (by rw [stopComputed]; decide +kernel) (by rwa [stopComputed])
  rw [stopComputed] at e5
  have e6 := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.startup (c := serverConfig) deliveredStop) rfl (by decide +kernel) b6
  have e7 := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.retireStream deliveredStartup 0 delivered_retirable) rfl (by decide +kernel) b7
  change (model capacity).step (serverConfig, deliveredStop) .sendOpportunity =
    some (serverConfig, deliveredStartup) at e6
  change (model capacity).step (serverConfig, deliveredStartup) (.retireStream 0) =
    some (serverConfig, deliveredRetired) at e7
  simp only [Engine.run, show (model capacity).start serverConfig negotiated = (serverConfig, t0) from rfl,
    e1, e2, e3, e4, e5, e6, e7, Option.bind_some]

/-- A server promises a real cacheable GET after receiving MAX_PUSH_ID,
then cancels it before opening its stream. The next service reclaims it. -/
def promiseStartup : Connection := flushFeedback (requestStartup deliveredHeaders)
def promiseOpen : Connection := drained promiseStartup 1 0
def promiseControl : Connection := flushFeedback (startup serverConfig promiseOpen .control 3)
def promiseDrained : Connection := drained promiseControl 2 0
def promisePeer : Connection := putStream promiseDrained 2 encoderPrefix
def promisePeerControl : Connection :=
  { putStream promisePeer 2 { encoderPrefix with kind := .control } with peerControl := some 2 }
def promiseSettings : Connection :=
  { putStream promisePeerControl 2 { encoderPrefix with kind := .control, settingsSeen := true } with
    settingsReceived := true, peerSettings := settingsValues [] }
def promisePermission : Connection := { promiseSettings with peerMaximumPush := some 0 }
def promised : Connection :=
  emit { putPush promisePermission 0 { fields := some deliveredFields, usable := true } with pushCount := 1 }
    [.frame 0 (.pushPromise 0 deliveredSection)] []
def promiseCancelled : Connection := cancelPush serverConfig promised 0
def promisePending : Connection := promiseCancelled
def promiseRetired : Connection := retirePush promisePending 0

theorem promise_encoding : EncodesFields serverConfig promisePermission 0 deliveredFields deliveredSection := by
  refine ⟨?_, ?_, deliveredFields, [], by decide +kernel,
    rfl, rfl, ?_, rfl, ?_, by decide +kernel⟩
  · unfold SendPrefixValid
    decide +kernel
  · refine ⟨Qpack.Satisfiable.codec.writeSection 0 0 0 deliveredSection.lines,
      Qpack.Satisfiable.codec_meets.writeSection 0 0 0 deliveredSection.lines, ?_⟩
    unfold VarInt
    decide +kernel
  · intro pair member protection
    have flags : ∀ field ∈ deliveredFields, field.neverIndex = false := by decide +kernel
    rw [flags pair.2 (List.of_mem_zip member).2] at protection
    cases protection
  · rintro ⟨ids, _, many, blocked⟩
    cases ids with
    | nil => simp at many
    | cons id rest =>
      obtain ⟨outstanding, member, _⟩ := blocked id (by simp)
      simp [promisePermission, promiseSettings, promisePeerControl, promisePeer, promiseDrained,
        promiseControl, promiseOpen, promiseStartup, deliveredHeaders, putStream, emit,
        flushFeedback, startup, drained, requestStartup, requestCritical, nextCritical,
        t1, t0, initial, serverConfig, deliveredSection, literalSection] at member

theorem can_promise : CanPromise serverConfig promisePermission 0 0 deliveredFields deliveredSection false := by
  refine ⟨rfl, by decide +kernel, rfl, rfl, ⟨deliveredRow, by decide +kernel, rfl, rfl, rfl⟩,
    by unfold VarInt; decide, ⟨0, rfl, by decide⟩, ?_, ?_, promise_encoding, ?_, ?_, ?_⟩
  · refine ⟨delivered_fields_valid, by decide +kernel, ?_, ?_, ?_, Or.inl (by decide +kernel)⟩
    · change values deliveredFields ":method" = [ascii "GET"]
      decide +kernel
    · change deliveredFields = normalize grammarGet
      decide +kernel
    · change values deliveredFields ":authority" = [ascii "[::1]:443"]
      decide +kernel
  · intro p found
    have absent : promisePermission.pushes 0 = none := by decide +kernel
    rw [absent] at found
    cases found
  · exact Or.inr (by intro n h; cases h)
  · refine ⟨Qpack.Satisfiable.codec.writeSection 0 0 0 deliveredSection.lines,
      Qpack.Satisfiable.codec_meets.writeSection 0 0 0 deliveredSection.lines, ?_⟩
    unfold VarInt
    decide +kernel
  · exact ⟨fun _ => rfl, by decide +kernel⟩

theorem sendPromise_promised :
    sendPromise serverConfig promisePermission 0 0 deliveredFields deliveredSection = promised := by
  have decoded : decodeSection serverConfig.staticTable promisePermission.qpack.encoding deliveredSection =
      some (deliveredFields, []) := by decide +kernel
  have unused : promisePermission.pushes 0 = none := by decide +kernel
  unfold sendPromise
  simp only [unused, Option.getD_none, ite_true]
  unfold afterSendSection
  simp only [putPush]
  rw [decoded]
  rfl

theorem promise_peer_open : peerOpen serverConfig promiseDrained 2 = promisePeer := by
  have unused : promiseDrained.streams 2 = none := by decide +kernel
  simp [peerOpen, unused, serverConfig, VarInt, Http3Spec.varintMax, Wire.Varint.max, promisePeer, encoderPrefix]

theorem promise_peer_prefix : peerPrefix serverConfig promisePeer 2 0 false = promisePeerControl := by
  have found : promisePeer.streams 2 = some encoderPrefix := by decide +kernel
  have empty : promisePeer.peerControl = none := by decide +kernel
  simp [peerPrefix, found, encoderPrefix, promisePeerControl, empty]

theorem promise_peer_settings :
    receiveFrame serverConfig promisePeerControl 2 (.settings []) false false false = promiseSettings := by
  have found : promisePeerControl.streams 2 = some { encoderPrefix with kind := .control } := by
    decide +kernel
  have table : promisePeerControl.peerSettings.table = 0 := by decide +kernel
  simp [receiveFrame, found, encoderPrefix, placementError, Frame.sec, processFrame, controlFrame,
    SettingsWellFormed, serverConfig, promiseSettings, Frame.unknownType, table]

theorem promise_peer_permission :
    receiveFrame serverConfig promiseSettings 2 (.maxPushId 0) false false false = promisePermission := by
  have found : promiseSettings.streams 2 = some { encoderPrefix with kind := .control, settingsSeen := true } := by
    decide +kernel
  have missing : promiseSettings.peerMaximumPush = none := by decide +kernel
  simp [receiveFrame, found, encoderPrefix, placementError, Frame.sec, processFrame, controlFrame,
    serverConfig, promisePermission, Frame.unknownType, VarInt, missing]

theorem promise_retirable : PushRetirable serverConfig promisePending 0 := by
  refine ⟨{ fields := some deliveredFields, usable := true, cancelled := true }, by decide +kernel, ?_⟩
  exact ⟨⟨Or.inr rfl, fun _ h => nomatch h⟩, by decide +kernel⟩

theorem promise_retire_selected :
    dispatch serverConfig promisePending .service = some (.retirePush 0) := by
  have noStream : ¬ ∃ id, Retirable serverConfig promisePending id := by
    rintro ⟨id, r, found, terminal, _, _, critical, _, _, _⟩
    by_cases zero : id = 0
    · subst id
      have row : promisePending.streams 0 = some deliveredRow := by decide +kernel
      rw [row] at found
      cases found
      cases terminal
    · by_cases two : id = 2
      · subst id
        have row : promisePending.streams 2 = some { encoderPrefix with kind := .control, settingsSeen := true } := by
          decide +kernel
        rw [row] at found
        cases found
        exact critical rfl
      · by_cases three : id = 3
        · subst id
          have row : (promisePending.streams 3).map Stream.kind = some .control := by decide +kernel
          rw [found] at row
          exact critical (Option.some.inj row)
        · have row : promisePending.streams id = none := by
            simp [promisePending, promiseCancelled, promised,
              cancelPush, promisePermission, promiseSettings, promisePeerControl, promisePeer,
              promiseDrained, promiseControl, promiseOpen, promiseStartup, deliveredHeaders,
              startup, flushFeedback, requestStartup, requestCritical, nextCritical,
              drained, putStream, putPush, emit, t1, t0, initial, serverConfig, zero, two, three]
          rw [row] at found
          cases found
  have unique : ∀ push, PushRetirable serverConfig promisePending push → push = 0 := by
    intro push h
    obtain ⟨p, found, _⟩ := h
    by_contra other
    have absent : promisePending.pushes push = none := by
      simp [promisePending, promiseCancelled, promised,
        cancelPush, promisePermission, promiseSettings, promisePeerControl, promisePeer,
        promiseDrained, promiseControl, promiseOpen, promiseStartup, deliveredHeaders,
        startup, flushFeedback, requestStartup, requestCritical, nextCritical,
        drained, putStream, putPush, emit, t1, t0, initial, serverConfig, other]
    rw [absent] at found
    cases found
  have picked : retirePushCandidate serverConfig promisePending = some 0 := by
    cases found : retirePushCandidate serverConfig promisePending with
    | none => exact False.elim (retirePushCandidate_none found 0 promise_retirable)
    | some push => rw [unique push (retirePushCandidate_some found)]
  have noPick : retireCandidate serverConfig promisePending = none := by
    cases found : retireCandidate serverConfig promisePending with
    | none => rfl
    | some id => exact False.elim (noStream ⟨id, retireCandidate_some found⟩)
  have noCritical : nextCritical promisePending = none := by decide +kernel
  have decoder : promisePending.localDecoder = none := by decide +kernel
  have live : promisePending.closed = false := by decide +kernel
  have current : promisePending.restartPending = none := by decide +kernel
  simp [dispatch, noCritical, decoder, live, current, noPick, picked]

theorem model_drive_taken {c : Config} {before after : Connection} {event : Event}
    {opportunity : Opportunity} (chosen : dispatch c before opportunity = some event)
    (taken : (model capacity).step (c, before) event = some (c, after)) :
    (model capacity).drive c (c, before) opportunity = some event := by
  have ready := (Engine.step_ready (model capacity) (c, before) event).mp ⟨_, taken⟩
  change (model capacity).dispatch c (c, before) opportunity = some event
  simp only [Engine.dispatch, show (model capacity).view (c, before) = before from rfl, chosen,
    Option.filter_some, ready, ↓reduceIte]

theorem delivery_reclaimed :
    (model capacity).drive serverConfig (serverConfig, deliveredStartup) .service = some (.retireStream 0) ∧
    (model capacity).step (serverConfig, deliveredStartup) (.retireStream 0) =
      some (serverConfig, deliveredRetired) ∧
    deliveredRetired.streams 0 = none ∧ deliveredRetired.streamIds = [] ∧
    deliveredRetired.upper = deliveredStartup.upper := by
  have taken := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.retireStream deliveredStartup 0 delivered_retirable) rfl (by decide +kernel)
    (Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  exact ⟨model_drive_taken delivered_retire_selected taken, taken, by decide +kernel,
    by decide +kernel, rfl⟩

def promiseEvents : List Event :=
  [.peerOpen 0, .frame 0 (.headers deliveredSection) false false false,
    .sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 2 0,
    .peerOpen 2, .prefix 2 0 false, .frame 2 (.settings []) false false false,
    .frame 2 (.maxPushId 0) false false false,
    .promise 0 0 deliveredFields deliveredSection false, .cancelPush 0, .retirePush 0]

theorem promise_model_run :
    (model capacity).run ((model capacity).start serverConfig negotiated) promiseEvents =
      some (serverConfig, promiseRetired) := by
  have go {before after : Connection} {event : Event}
      (core : CoreStep serverConfig before event after)
      (computed : coreNext serverConfig before event = after)
      (live : before.closed = false) (restart : before.restartPending = none)
      (early : before.earlyPending = false) (stays : after.closed = false)
      (fits : Output.Bounded capacity after) :=
    model_core_edge live restart early core computed stays (Output.Capacity.withFloor_bounded fits serverConfig)
  have e1 := go peerOpen_t0_step peerOpen_t0
    (by decide) (by decide) (by decide) (by decide)
    (by unfold Output.Bounded; decide +kernel)
  have e2 := go headers_t1_step delivered_headers
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  have e3 := go (CoreStep.startup (c := serverConfig) deliveredHeaders) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, deliveredHeaders) .sendOpportunity =
    some (serverConfig, promiseStartup) at e3
  have e4 := model_step_candidate (capacity := capacity) (c := serverConfig)
    (s := promiseStartup) (event := .drain 1 0) (by
      rw [candidate_drain]
      exact step_drain (by decide +kernel) (by decide +kernel) (by
        intro _ _ out member
        have equal : out = .requestOpen ⟨0, 0, .uni⟩ := by
          simpa [promiseStartup, flushFeedback, requestStartup, requestCritical, nextCritical,
            deliveredHeaders, putStream, emit, t1, t0, initial, criticalRequest, Critical.ticket] using member
        subst out
        trivial)) (by rw [candidate_drain]; exact Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  change (model capacity).step (serverConfig, promiseStartup) (.drain 1 0) =
    some (serverConfig, promiseOpen) at e4
  have opened : CoreStep serverConfig promiseOpen (.opened ⟨0, 0, .uni⟩ 3) promiseControl := by
    apply CoreStep.opened (kind := .control)
    · decide +kernel
    · rfl
    · decide +kernel
    · rfl
    · unfold FreshUni VarInt
      decide +kernel
  have e5 := go opened rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by unfold Output.Bounded; decide +kernel)
  have e6 := model_step_candidate (capacity := capacity) (c := serverConfig)
    (s := promiseControl) (event := .drain 2 0) (by
      rw [candidate_drain]
      exact step_drain (by decide +kernel) (by decide +kernel) (by
        intro _ absent
        have present : promiseControl.localControl = some 3 := by decide +kernel
        rw [present] at absent
        cases absent)) (by rw [candidate_drain]; exact Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  change (model capacity).step (serverConfig, promiseControl) (.drain 2 0) =
    some (serverConfig, promiseDrained) at e6
  have open2 : CoreStep serverConfig promiseDrained (.peerOpen 2) promisePeer := by
    have unused : promiseDrained.streams 2 = none := by decide +kernel
    have core := CoreStep.peerOpen (c := serverConfig) promiseDrained 2
      ⟨by unfold ProviderStreamId VarInt; decide, by decide⟩
      ⟨unused, by
        intro push previous found
        change (none : Option Push) = some previous at found
        cases found⟩
      (by decide +kernel)
    rwa [promise_peer_open] at core
  have e7 := go open2 promise_peer_open
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  have prefixRow : promisePeer.streams 2 = some encoderPrefix := by decide +kernel
  have e8 := go (CoreStep.prefix (c := serverConfig) promisePeer 2 0 false (by unfold VarInt; decide)
      ⟨encoderPrefix, prefixRow, rfl, rfl⟩) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [promise_peer_prefix]; decide +kernel)
    (by rw [promise_peer_prefix]; unfold Output.Bounded; decide +kernel)
  rw [promise_peer_prefix] at e8
  have controlRow : promisePeerControl.streams 2 = some { encoderPrefix with kind := .control } := by
    decide +kernel
  have settingsFrame := frame_step (c := serverConfig) (raw := ⟨4, []⟩) (limits := Qpack.floorLimits)
    (frame := .settings []) false false false controlRow ⟨rfl, Or.inl rfl⟩
    (by unfold VarInt; decide) (by unfold VarInt; decide) rfl trivial
  have e9 := go settingsFrame rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [promise_peer_settings]; decide +kernel)
    (by rw [promise_peer_settings]; unfold Output.Bounded; decide +kernel)
  rw [promise_peer_settings] at e9
  have settledRow : promiseSettings.streams 2 =
      some { encoderPrefix with kind := .control, settingsSeen := true } := by
    decide +kernel
  have permissionFrame := frame_step (c := serverConfig) (raw := ⟨0xd, [0]⟩) (limits := Qpack.floorLimits)
    (frame := .maxPushId 0) false false false settledRow ⟨rfl, Or.inl rfl⟩
    (by unfold VarInt; decide) (by unfold VarInt; decide) rfl trivial
  have e10 := go permissionFrame rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [promise_peer_permission]; decide +kernel)
    (by rw [promise_peer_permission]; unfold Output.Bounded; decide +kernel)
  rw [promise_peer_permission] at e10
  have e11 := go (CoreStep.promise promisePermission 0 0 deliveredFields deliveredSection false can_promise) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rw [sendPromise_promised]; decide +kernel)
    (by rw [sendPromise_promised]; unfold Output.Bounded; decide +kernel)
  rw [sendPromise_promised] at e11
  have cancel : CanCancelPush serverConfig promised 0 := by
    refine ⟨by decide +kernel, { fields := some deliveredFields, usable := true }, ?_⟩
    decide +kernel
  have e12 := go (CoreStep.cancelPush promised 0 cancel) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, promised) (.cancelPush 0) =
    some (serverConfig, promiseCancelled) at e12
  have e14 := go (CoreStep.retirePush promisePending 0 promise_retirable) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, promiseCancelled) (.retirePush 0) =
    some (serverConfig, promiseRetired) at e14
  simp only [promiseEvents, Engine.run,
    show (model capacity).start serverConfig negotiated = (serverConfig, t0) from rfl,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, Option.bind_some]

theorem promise_reclaimed :
    (model capacity).drive serverConfig (serverConfig, promisePending) .service = some (.retirePush 0) ∧
    (model capacity).step (serverConfig, promisePending) (.retirePush 0) = some (serverConfig, promiseRetired) ∧
    promiseRetired.pushes 0 = none ∧ promiseRetired.pushIds = [] ∧
    promiseRetired.lower = promisePending.lower := by
  have taken := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.retirePush promisePending 0 promise_retirable) rfl (by decide +kernel)
    (Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  exact ⟨model_drive_taken promise_retire_selected taken, taken, by decide +kernel,
    by decide +kernel, rfl⟩

def feedbackStartup : Connection := flushFeedback (requestStartup t7)
def feedbackOpen : Connection := drained feedbackStartup 1 0
def feedbackControl : Connection := flushFeedback (startup serverConfig feedbackOpen .control 3)
def feedbackDrained : Connection := drained feedbackControl 4 0
def feedbackRequested : Connection := flushFeedback (requestStartup feedbackDrained)
def feedbackDecoderOpen : Connection := drained feedbackRequested 1 0
def feedbackWritten : Connection := flushFeedback (startup serverConfig feedbackDecoderOpen .decoder 7)
def feedbackFinished : Connection := drained feedbackWritten 3 0

def feedbackEvents : List Event :=
  [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 3, .drain 4 0,
    .sendOpportunity, .drain 1 0, .opened ⟨0, 2, .uni⟩ 7, .drain 3 0]

theorem model_run_append (st : State) (first rest : List Event) :
    (model capacity).run st (first ++ rest) =
      ((model capacity).run st first).bind (fun next => (model capacity).run next rest) := by
  induction first generalizing st with
  | nil => rfl
  | cons event tail ih => simp [Engine.run, ih, Option.bind_assoc]

/-- Owed feedback starts its own decoder stream and is actually drained;
no further peer HTTP input is needed after the blocked section resumes. -/
theorem feedback_model_run :
    (model capacity).run ((model capacity).start serverConfig negotiated) (blockedEvents ++ feedbackEvents) =
      some (serverConfig, feedbackFinished) := by
  have go {before after : Connection} {event : Event}
      (core : CoreStep serverConfig before event after)
      (computed : coreNext serverConfig before event = after)
      (live : before.closed = false) (restart : before.restartPending = none)
      (early : before.earlyPending = false) (stays : after.closed = false)
      (fits : Output.Bounded capacity after) :=
    model_core_edge live restart early core computed stays (Output.Capacity.withFloor_bounded fits serverConfig)
  have e1 := go (CoreStep.startup (c := serverConfig) t7) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, t7) .sendOpportunity = some (serverConfig, feedbackStartup) at e1
  have drain {before : Connection} (low : Nat) (lowBound : low ≤ before.lower.length)
      (permitted : before.closed = false → before.localControl = none →
        ∀ out ∈ before.lower.take low, StartupOutput out)
      (fits : Output.Bounded capacity (drained before low 0)) :
      (model capacity).step (serverConfig, before) (.drain low 0) =
        some (serverConfig, drained before low 0) := by
    have taken := model_step_candidate (capacity := capacity) (c := serverConfig) (s := before) (event := .drain low 0)
      (by rw [candidate_drain]; exact step_drain lowBound (Nat.zero_le _) permitted)
      (by rw [candidate_drain]; exact Output.Capacity.withFloor_bounded fits serverConfig)
    rwa [candidate_drain] at taken
  have e2 := drain (before := feedbackStartup) 1 (by decide +kernel) (by
      intro _ _ out member
      have equal : out = .requestOpen ⟨0, 0, .uni⟩ := by
        simpa only [show feedbackStartup.lower.take 1 = [.requestOpen ⟨0, 0, .uni⟩] by decide +kernel,
          List.mem_singleton] using member
      subst out
      trivial) (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, feedbackStartup) (.drain 1 0) =
    some (serverConfig, feedbackOpen) at e2
  have e3 := go (CoreStep.opened (kind := .control) feedbackOpen ⟨0, 0, .uni⟩ 3
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold FreshUni VarInt; decide +kernel))
    (by
      have pending : feedbackOpen.opening = some ⟨0, 0, .uni⟩ := by decide +kernel
      simp [coreNext, pending, criticalOfTicket])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, feedbackOpen) (.opened ⟨0, 0, .uni⟩ 3) =
    some (serverConfig, feedbackControl) at e3
  have e4 := drain (before := feedbackControl) 4 (by decide +kernel) (by
      intro _ absent
      have present : feedbackControl.localControl = some 3 := by decide +kernel
      rw [present] at absent
      cases absent) (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, feedbackControl) (.drain 4 0) =
    some (serverConfig, feedbackDrained) at e4
  have e5 := go (CoreStep.startup (c := serverConfig) feedbackDrained) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, feedbackDrained) .sendOpportunity =
    some (serverConfig, feedbackRequested) at e5
  have e6 := drain (before := feedbackRequested) 1 (by decide +kernel) (by
      intro _ absent
      have present : feedbackRequested.localControl = some 3 := by decide +kernel
      rw [present] at absent
      cases absent) (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, feedbackRequested) (.drain 1 0) =
    some (serverConfig, feedbackDecoderOpen) at e6
  have e7 := go (CoreStep.opened (kind := .decoder) feedbackDecoderOpen ⟨0, 2, .uni⟩ 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by unfold FreshUni VarInt; decide +kernel))
    (by
      have pending : feedbackDecoderOpen.opening = some ⟨0, 2, .uni⟩ := by decide +kernel
      simp [coreNext, pending, criticalOfTicket])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, feedbackDecoderOpen) (.opened ⟨0, 2, .uni⟩ 7) =
    some (serverConfig, feedbackWritten) at e7
  have e8 := drain (before := feedbackWritten) 3 (by decide +kernel) (by
      intro _ absent
      have present : feedbackWritten.localControl = some 3 := by decide +kernel
      rw [present] at absent
      cases absent) (by unfold Output.Bounded; decide +kernel)
  change (model capacity).step (serverConfig, feedbackWritten) (.drain 3 0) =
    some (serverConfig, feedbackFinished) at e8
  rw [model_run_append, blocked_model_run]
  simp only [Option.bind_some, feedbackEvents, Engine.run, e1, e2, e3, e4, e5, e6, e7, e8]

theorem feedback_delivered :
    dispatch serverConfig feedbackDrained .service = some .sendOpportunity ∧
    (model capacity).drive serverConfig (serverConfig, feedbackDrained) .service = some .sendOpportunity ∧
    feedbackRequested.lower = [.requestOpen ⟨0, 2, .uni⟩] ∧
    feedbackWritten.lower = [.prefix 7 3, .decoder 7 (.sectionAck 0), .decoder 7 (.streamCancel 0)] ∧
    feedbackWritten.qpack.feedback = [] ∧ feedbackWritten.qpack.reportedReceived = 1 ∧
    feedbackFinished.lower = [] := by
  have ready : feedbackDrained.closed = false ∧ InputReady serverConfig feedbackDrained .sendOpportunity ∧
      ((feedbackDrained.opening = none ∧ nextCritical feedbackDrained ≠ none) ∨
        (feedbackDrained.localDecoder ≠ none ∧ (feedbackDrained.qpack.feedback ≠ [] ∨
          feedbackDrained.qpack.reportedReceived < feedbackDrained.qpack.decoding.insertCount))) :=
    ⟨by decide +kernel, ready_of (by decide +kernel) (by decide +kernel),
      Or.inl ⟨by decide +kernel, by decide +kernel⟩⟩
  have selected : dispatch serverConfig feedbackDrained .service = some .sendOpportunity := by
    unfold dispatch
    rw [ite_eq_left ready]
  have taken := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.startup (c := serverConfig) feedbackDrained) rfl (by decide +kernel)
    (Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  exact ⟨selected, model_drive_taken selected taken, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def responseFields : List FieldLine := statusFields 200
def responseSection : Section := literalSection responseFields
def responseStarted := Http3Spec.MessageStream.send serverConfig.senderLimits
  (sendContext serverConfig deliveredFields none) (.response (requestMethod deliveredRow) 200)
  none {} (.headers responseFields)
def responseRow : Stream :=
  { deliveredRow with sending := { phase := .body, status := some 200 }, sender := responseStarted.2 }
def responseHeaders : Connection :=
  emit (putStream promiseRetired 0 responseRow) [.frame 0 (.headers responseSection)] []
def responseDataRow : Stream :=
  { responseRow with
    sending := { responseRow.sending with content := 2 }
    sender := (advanceSender serverConfig responseRow (.data [67, 68])).2 }
def responseData : Connection := emit (putStream responseHeaders 0 responseDataRow) [.frame 0 (.data [67, 68])] []
def responseFinishedRow : Stream :=
  { responseDataRow with
    sendingOpen := false
    sending := { responseDataRow.sending with phase := .finished, complete := true }
    sender := (advanceSender serverConfig responseDataRow .finish).2 }
def responseFinished : Connection := emit (putStream responseData 0 responseFinishedRow) [.finish 0] []

theorem response_encoding : EncodesFields serverConfig promiseRetired 0 responseFields responseSection := by
  refine ⟨?_, ?_, responseFields, [], by decide +kernel, rfl, rfl, ?_, rfl, ?_, by decide +kernel⟩
  · unfold SendPrefixValid
    decide +kernel
  · refine ⟨Qpack.Satisfiable.codec.writeSection 0 0 0 responseSection.lines,
      Qpack.Satisfiable.codec_meets.writeSection 0 0 0 responseSection.lines, ?_⟩
    unfold VarInt
    decide +kernel
  · intro pair member protection
    have flags : ∀ field ∈ responseFields, field.neverIndex = false := by decide +kernel
    rw [flags pair.2 (List.of_mem_zip member).2] at protection
    cases protection
  · rintro ⟨ids, _, many, blocked⟩
    cases ids with
    | nil => simp at many
    | cons id rest =>
      obtain ⟨outstanding, member, _⟩ := blocked id (by simp)
      have empty : promiseRetired.qpack.outstanding = [] := by decide +kernel
      simp only [empty, show responseSection.required = 0 from rfl, ite_true, List.append_nil,
        List.not_mem_nil] at member

theorem response_headers : sendHeaders serverConfig promiseRetired 0 responseFields responseSection false =
    some responseHeaders := by
  classical
  have found : promiseRetired.streams 0 = some deliveredRow := by decide +kernel
  have control : promiseRetired.localControl ≠ none := by decide +kernel
  have within : WithinPeerFieldLimit promiseRetired responseFields false := Or.inr (by intro n h; cases h)
  have valid : ResponseSendFields deliveredRow responseFields 200 := by
    refine ⟨⟨⟨by decide +kernel, by decide +kernel, fun _ => Or.inl (by decide +kernel)⟩,
      by decide +kernel, HttpSemantics.ascii "200", by decide +kernel, by decide +kernel⟩, ?_, ?_⟩
    · intro _
      decide +kernel
    · intro _
      decide +kernel
  have shared : responseStarted.1 = .emitted (.headers responseFields) := by decide +kernel
  have decoded : decodeSection serverConfig.staticTable promiseRetired.qpack.encoding responseSection =
      some (responseFields, []) := by decide +kernel
  unfold sendHeaders
  simp only [found, bind, Option.bind]
  rw [ite_eq_right (show ¬ (promiseRetired.localControl = none ∨ deliveredRow.sendingOpen = false ∨
      deliveredRow.tunnel = true ∨ ¬ EncodesFields serverConfig promiseRetired 0 responseFields responseSection ∨
      ¬ WithinPeerFieldLimit promiseRetired responseFields false) by
        simp [control, deliveredRow, requestStream, response_encoding, within])]
  have head : (values responseFields ":status").head? = some (ascii "200") := by decide +kernel
  have number : decimal (ascii "200") = some 200 := by decide +kernel
  have sending : SendingResponse serverConfig deliveredRow := ⟨rfl, Or.inl rfl⟩
  have nonempty : deliveredRow.requestFields.isEmpty = false := by decide +kernel
  change (if ¬ SendingResponse serverConfig deliveredRow ∨ deliveredRow.requestFields.isEmpty = true then _ else _) = _
  rw [ite_eq_right (by simp [sending, nonempty])]
  simp only [head, number]
  rw [ite_eq_right (not_not_intro valid)]
  change (if responseStarted.1 ≠ .emitted (.headers responseFields) then _ else _) = _
  rw [ite_eq_right (not_not_intro shared)]
  have notConnect : ¬ SuccessfulConnect deliveredRow 200 := by
    unfold SuccessfulConnect
    decide +kernel
  have notTunnel : decide (SuccessfulConnect deliveredRow 200) = false := by simp [notConnect]
  simp only [notTunnel, show 200 ≤ 200 from Nat.le_refl _, ite_true]
  unfold afterSendSection
  simp only [putStream]
  rw [decoded]
  rfl

theorem response_data : sendData serverConfig responseHeaders 0 [67, 68] = some responseData := by
  classical
  have found : responseHeaders.streams 0 = some responseRow := by decide +kernel
  have may : MaySendContent serverConfig responseRow := by
    refine Or.inr (Or.inr ⟨by decide +kernel, ?_⟩)
    intro status found
    have same : status = 200 := Option.some.inj found.symm
    subst status
    decide +kernel
  have shared : (advanceSender serverConfig responseRow (.data [67, 68])).1 = .emitted (.data [67, 68]) := by
    decide +kernel
  have varint : VarInt (responseRow.sending.content + 2) := by unfold VarInt; decide +kernel
  have ready : ¬ (responseRow.sendingOpen = false ∨ responseRow.sending.phase ≠ .body ∨
      (([67, 68] : Bytes) ≠ [] ∧ ¬ MaySendContent serverConfig responseRow) ∨
      ¬ VarInt (responseRow.sending.content + ([67, 68] : Bytes).length)) := by
    simp [show responseRow.sendingOpen = true from rfl,
      show responseRow.sending.phase = .body from rfl, may]
    exact varint
  unfold sendData
  rw [ite_eq_right (show ¬ ¬ VarInt ([67, 68] : Bytes).length by unfold VarInt; decide)]
  simp only [found, bind, Option.bind]
  rw [ite_eq_right ready]
  simp only [shared, ne_eq, not_true_eq_false, and_false, ite_false,
    show responseRow.tunnel = false from rfl, Bool.false_eq_true]
  rfl

theorem response_finish : finishSending serverConfig responseData 0 false = some responseFinished := by
  have found : responseData.streams 0 = some responseDataRow := by decide +kernel
  have checked : SenderComplete serverConfig responseDataRow = true := by decide +kernel
  have shared : (advanceSender serverConfig responseDataRow .finish).1 = .emitted .finish := by decide +kernel
  have ready : ¬ (responseDataRow.sendingOpen = false ∨ responseDataRow.sending.phase = .initial ∨
      (responseDataRow.tunnel = true ∧ false = true) ∨ SenderComplete serverConfig responseDataRow = false ∨
      (advanceSender serverConfig responseDataRow .finish).1 ≠ .emitted .finish) := by
    simp [show responseDataRow.sendingOpen = true from rfl,
      show responseDataRow.sending.phase = .body from rfl, checked, shared]
  unfold finishSending
  simp only [found, bind, Option.bind]
  rw [ite_eq_right ready]
  rfl

def responseEvents : List Event :=
  [.headers 0 responseFields responseSection false, .data 0 [67, 68], .finishSending 0 false]

theorem response_model_run :
    (model capacity).run ((model capacity).start serverConfig negotiated) (promiseEvents ++ responseEvents) =
      some (serverConfig, responseFinished) := by
  have e1 := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.headers promiseRetired responseHeaders 0 responseFields responseSection false response_headers)
    (by simp [coreNext, response_headers]) (by decide +kernel)
    (Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  have e2 := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.data responseHeaders responseData 0 [67, 68] response_data)
    (by simp [coreNext, response_data]) (by decide +kernel)
    (Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  have e3 := model_core_edge (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (CoreStep.finishSending responseData responseFinished 0 false response_finish)
    (by simp [coreNext, response_finish]) (by decide +kernel)
    (Output.Capacity.withFloor_bounded (by unfold Output.Bounded; decide +kernel) serverConfig)
  rw [model_run_append, promise_model_run]
  simp only [Option.bind_some, responseEvents, Engine.run, e1, e2, e3]

theorem response_delivered :
    responseFinished.lower = promiseRetired.lower ++
      [.frame 0 (.headers responseSection), .frame 0 (.data [67, 68]), .finish 0] ∧
    SenderComplete serverConfig responseDataRow = true ∧ responseDataRow.sender.count = 2 ∧
    (responseFinished.streams 0).map (fun row => (row.sendingOpen, row.sending.complete)) = some (false, true) := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [responseFinished, responseData, responseHeaders, emit, putStream, List.append_assoc]

/-- Shared HTTP semantics on the actual response fields and the exact two
content octets emitted by the engine run. -/
def ResponseValid : Prop :=
  HttpSemantics.SentMessageValid .http3
    (sendContext serverConfig responseDataRow.requestFields responseDataRow.requestTarget)
    (senderKind serverConfig responseDataRow)
    (serverConfig.http.representation responseDataRow.requestFields responseDataRow.sender.headers)
    ⟨Http3Spec.Fields.projectFields responseDataRow.sender.headers, Http3Spec.semanticsBytes [67, 68],
      Http3Spec.Fields.projectFields responseDataRow.sender.trailers⟩

theorem response_shared : ResponseValid :=
  senderComplete_shared response_delivered.2.1 (Http3Spec.semanticsBytes [67, 68]) (by decide +kernel)

/-- The full specification and concrete successful delivery and reclamation
executions all use the same engine, with no premise supplied by the caller. -/
theorem satisfiable :
    AllObligations ∧
    (model capacity).run ((model capacity).start serverConfig negotiated)
      [.peerOpen 0, .frame 0 (.headers deliveredSection) false false false,
        .dataChunk 0 [65, 66], .finish 0, .stop 0 .noError, .sendOpportunity, .retireStream 0] =
      some (serverConfig, deliveredRetired) ∧
    deliveredFinish.upper = [.request 0 (applicationFields deliveredFields), .data 0 [65, 66], .complete 0] ∧
    (model capacity).drive serverConfig (serverConfig, deliveredStartup) .service = some (.retireStream 0) ∧
    deliveredRetired.streams 0 = none ∧
    (model capacity).run ((model capacity).start serverConfig negotiated) promiseEvents =
      some (serverConfig, promiseRetired) ∧
    (model capacity).drive serverConfig (serverConfig, promisePending) .service = some (.retirePush 0) ∧
    promiseRetired.pushes 0 = none ∧
    (model capacity).run ((model capacity).start serverConfig negotiated) (blockedEvents ++ feedbackEvents) =
      some (serverConfig, feedbackFinished) ∧
    feedbackWritten.lower = [.prefix 7 3, .decoder 7 (.sectionAck 0), .decoder 7 (.streamCancel 0)] ∧
    feedbackFinished.lower = [] ∧
    (model capacity).run ((model capacity).start serverConfig negotiated) (promiseEvents ++ responseEvents) =
      some (serverConfig, responseFinished) ∧
    SenderComplete serverConfig responseDataRow = true ∧ ResponseValid :=
  ⟨all_obligations, delivery_model_run, delivery_effects.1, delivery_reclaimed.1,
    delivery_reclaimed.2.2.1, promise_model_run, promise_reclaimed.1, promise_reclaimed.2.2.1,
    feedback_model_run, feedback_delivered.2.2.2.1, feedback_delivered.2.2.2.2.2.2,
    response_model_run, response_delivered.2.1, response_shared⟩

#print axioms delivery_effects
#print axioms delivered_retire_selected
#print axioms delivery_model_run
#print axioms zero_capacity_rejected
#print axioms delivery_reclaimed
#print axioms promise_model_run
#print axioms promise_reclaimed
#print axioms promise_retire_selected
#print axioms feedback_model_run
#print axioms feedback_delivered
#print axioms response_model_run
#print axioms response_delivered
#print axioms response_shared
#print axioms satisfiable

end Http3Engine.Satisfiable
