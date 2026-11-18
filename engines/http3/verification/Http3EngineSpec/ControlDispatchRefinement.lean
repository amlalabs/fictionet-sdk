import Http3EngineSpec.SettingsRun
import Http3EngineSpec.PlacementRefinement

namespace Http3Engine.Refinement

theorem control_early_context (connection : Http3Spec.ConnState) (seen : Bool)
    (raw : Http3Spec.RawFrame) (early : Option (List Setting)) (outcome : Http3Spec.Outcome)
    (notSettings : raw.type ≠ Http3Spec.FrameType.settings) :
    Http3Spec.Allowed (Http3Spec.controlFrame { connection with zeroRttAccepted := early } seen raw) outcome ↔
      Http3Spec.Allowed (Http3Spec.controlFrame connection seen raw) outcome := by
  cases payload : (Http3Spec.checkPayload raw).frame with
  | none => cases outcome <;> simp [Http3Spec.Allowed, Http3Spec.controlFrame, payload]
  | some frame =>
    have type := payload_frame_type raw frame payload
    cases frame
    case settings settings => exact False.elim (notSettings type.symm)
    all_goals cases role : connection.role <;> cases outcome <;>
      simp_all [Http3Spec.Allowed, Http3Spec.controlFrame]

theorem control_settings_context {c : Config} {state after : Connection} {seen : Bool}
    {raw : Http3Spec.RawFrame} (notSettings : raw.type ≠ Http3Spec.FrameType.settings)
    (refined : ControlRefines state after (Http3Spec.controlFrame (controlMeaning c state) seen raw)) :
    ControlRefines state after (Http3Spec.controlFrame (settingsMeaning c state) seen raw) := by
  rcases refined with ⟨allowed, unchanged⟩ | ⟨error, code, allowed, same, actual⟩ |
    ⟨⟨allowed, excessive⟩, actual⟩
  · exact Or.inl ⟨(control_early_context _ _ _ _ _ notSettings).mpr allowed, unchanged⟩
  · exact Or.inr (Or.inl ⟨error, code, (control_early_context _ _ _ _ _ notSettings).mpr allowed, same, actual⟩)
  · exact Or.inr (Or.inr ⟨⟨(control_early_context _ _ _ _ _ notSettings).mpr allowed, excessive⟩, actual⟩)

theorem single_varint_bound {bytes : Bytes} {value : Nat}
    (parsed : Http3Spec.exactlyOneVarint bytes = some value) : VarInt value := by
  unfold Http3Spec.exactlyOneVarint at parsed
  cases wire : Http3Spec.decodeVarint bytes with
  | none => simp [wire] at parsed
  | some pair =>
    rcases pair with ⟨decoded, rest⟩
    cases rest with
    | nil =>
      simp only [wire, Option.some.injEq] at parsed
      subst value
      exact parsed_varint_admitted wire
    | cons first tail => simp [wire] at parsed

theorem scalar_payload_clean {raw : Http3Spec.RawFrame} {value : Nat} {frame : Http3Spec.Frame}
    (scalar : frame = .cancelPush value ∨ frame = .goaway value ∨ frame = .maxPushId value)
    (parsed : (Http3Spec.checkPayload raw).frame = some frame) :
    Http3Spec.checkPayload raw = { frame := some frame } ∧ VarInt value := by
  have type := payload_frame_type raw frame parsed
  rcases scalar with rfl | rfl | rfl
  all_goals
    simp only [Http3Spec.Frame.type] at type
    simp only [Http3Spec.checkPayload, ← type, Http3Spec.isReservedH2FrameType,
      Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId,
      Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
      Http3Spec.FrameType.pushPromise] at parsed ⊢
    norm_num at parsed ⊢
    cases integer : Http3Spec.exactlyOneVarint raw.payload with
    | none => simp [integer] at parsed
    | some decoded =>
      simp only [integer, Option.some.injEq, Http3Spec.Frame.cancelPush.injEq,
        Http3Spec.Frame.goaway.injEq, Http3Spec.Frame.maxPushId.injEq] at parsed
      subst decoded
      exact ⟨by simp, single_varint_bound integer⟩

theorem settings_payload_parsed {raw : Http3Spec.RawFrame} {settings : List Setting}
    (parsed : (Http3Spec.checkPayload raw).frame = some (.settings settings)) :
    Http3Spec.settingsParams raw.payload = (settings, true) := by
  have type := payload_frame_type raw (.settings settings) parsed
  simp only [Http3Spec.Frame.type] at type
  simp [Http3Spec.checkPayload, ← type, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.settings, Http3Spec.FrameType.data, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.cancelPush] at parsed
  split at parsed
  · simp_all only [Option.some.injEq, Http3Spec.Frame.settings.injEq]
    exact Prod.ext parsed (by assumption)
  · cases parsed

theorem control_message_refines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (frame : Frame) (duplicates : Bool) (raw : Http3Spec.RawFrame)
    (shape : (∃ bytes, frame = .data bytes) ∨ (∃ sec, frame = .headers sec) ∨
      ∃ push sec, frame = .pushPromise push sec)
    (type : frameType frame = raw.type) :
    ControlRefines state (controlFrame c state id row frame duplicates)
      (Http3Spec.controlFrame (settingsMeaning c state) row.settingsSeen raw) := by
  have notSettings : raw.type ≠ Http3Spec.FrameType.settings := by
    rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp only [frameType] at type <;> rw [← type] <;> decide
  have message : raw.type = Http3Spec.FrameType.data ∨ raw.type = Http3Spec.FrameType.headers ∨
      raw.type = Http3Spec.FrameType.pushPromise := by
    rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp only [frameType] at type <;> simp [← type]
  cases seen : row.settingsSeen with
  | false =>
    refine Or.inr (Or.inl ⟨.missingSettings, .missingSettings, ?_, rfl, ?_⟩)
    · exact Or.inl (List.mem_append_left _ (control_missing_settings _ raw notSettings))
    · rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [controlFrame, seen]
  | true =>
    refine Or.inr (Or.inl ⟨.frameUnexpected, .frameUnexpected, ?_, rfl, ?_⟩)
    · exact Or.inl (List.mem_append_left _ (control_message_frame _ true raw message))
    · rcases shape with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [controlFrame, seen]

theorem control_unknown_refines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (kind : Nat) (bytes : Bytes) (duplicates : Bool)
    (classified : Http3Spec.isReservedH2FrameType kind = true ∨ UnknownFrame kind) :
    ControlRefines state (controlFrame c state id row (.unknown kind bytes) duplicates)
      (Http3Spec.controlFrame (settingsMeaning c state) row.settingsSeen ⟨kind, bytes⟩) := by
  have notSettings : kind ≠ Http3Spec.FrameType.settings := by
    intro same
    subst kind
    rcases classified with reserved | unknown
    · simp [Http3Spec.isReservedH2FrameType, Http3Spec.FrameType.settings] at reserved
    · have := unknown.2.1
      simp [Http3Spec.isDefinedFrameType, Http3Spec.FrameType.settings] at this
  cases seen : row.settingsSeen with
  | false =>
    refine Or.inr (Or.inl ⟨.missingSettings, .missingSettings, ?_, rfl, ?_⟩)
    · exact Or.inl (List.mem_append_left _ (control_missing_settings _ _ notSettings))
    · simp [controlFrame, seen]
  | true =>
    rcases classified with reserved | unknown
    · have forbidden : ¬ UnknownFrame kind := fun valid => Bool.noConfusion (reserved.symm.trans valid.2.2)
      refine Or.inr (Or.inl ⟨.frameUnexpected, .frameUnexpected, ?_, rfl, ?_⟩)
      · exact Or.inl (List.mem_append_left _ (control_reserved_frame _ true _ reserved))
      · simp [controlFrame, seen, forbidden]
    · have allowed := (unknown_control_allowed (settingsMeaning c state) kind bytes unknown).1
      have effect : controlFrame c state id row (.unknown kind bytes) duplicates =
          receiveUnknown c state bytes.length := by
        simp [controlFrame, seen, unknown]
      rw [effect]
      unfold receiveUnknown
      split
      · exact Or.inl ⟨allowed, rfl⟩
      · exact Or.inr (Or.inr ⟨⟨allowed, rfl⟩, rfl⟩)

/-- All control input uses one HTTP connection view. The separate QPACK
SETTINGS failure is the error named by its capacity rule. -/
def ControlDispatchRefines (c : Config) (state after : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) : Prop :=
  ControlRefines state after (Http3Spec.controlFrame (settingsMeaning c state) row.settingsSeen raw) ∨
    ∃ settings, (Http3Spec.checkPayload raw).frame = some (.settings settings) ∧
      ¬ Qpack.zeroRttSettingOk state.peerSettings.table (Http3Spec.lookupSetting settings 1) ∧
      Error.decoderStream.code = Qpack.zeroRttSettingError.code.value ∧
      after = connectionError state .decoderStream

theorem run_control_frame_refines {c : Config} {negotiated : Negotiated}
    (negotiation : NegotiatedValid c negotiated) {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (frame : Frame)
    (duplicates excess recover : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (control : row.kind = .control) (bounded : VarInt raw.type)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) :
    ControlDispatchRefines c state (receiveFrame c state id frame duplicates excess recover) row raw := by
  rw [receive_control_dispatch c state id row frame duplicates excess recover found reading control]
  have type := decoded_frame_type limits c state row raw frame parsed
  unfold decodePeerFrame at parsed
  split_ifs at parsed with reserved
  · cases parsed
    exact Or.inl (control_unknown_refines c state id row raw.type raw.payload duplicates (Or.inl reserved))
  · cases payload : (Http3Spec.checkPayload raw).frame with
    | none => simp [payload] at parsed
    | some protocolFrame =>
      have wireType := payload_frame_type raw protocolFrame payload
      cases protocolFrame with
      | data bytes =>
        simp only [payload, Except.ok.injEq] at parsed
        subst frame
        exact Or.inl (control_message_refines c state id row _ duplicates raw (Or.inl ⟨bytes, rfl⟩) type)
      | headers bytes =>
        simp [payload, decodePeerFields, control] at parsed
        subst frame
        exact Or.inl (control_message_refines c state id row _ duplicates raw (Or.inr (Or.inl ⟨_, rfl⟩)) type)
      | pushPromise push bytes =>
        simp [payload, decodePeerFields, control] at parsed
        subst frame
        exact Or.inl (control_message_refines c state id row _ duplicates raw (Or.inr (Or.inr ⟨_, _, rfl⟩)) type)
      | settings settings =>
        simp only [payload, Except.ok.injEq] at parsed
        subst frame
        have joined := run_settings_protocol negotiation execution id row settings duplicates raw wireType.symm
          (settings_payload_parsed payload)
        rcases joined with http | qpack
        · exact Or.inl http
        · exact Or.inr ⟨settings, payload, qpack⟩
      | cancelPush value =>
        simp only [payload, Except.ok.injEq] at parsed
        subst frame
        have clean := scalar_payload_clean (Or.inl rfl) payload
        apply Or.inl
        exact control_settings_context (by rw [← wireType]; change 3 ≠ 4; decide)
          (cancel_push_protocol c state id row value duplicates raw clean.2 wireType.symm clean.1)
      | goaway value =>
        simp only [payload, Except.ok.injEq] at parsed
        subst frame
        have clean := scalar_payload_clean (Or.inr (Or.inl rfl)) payload
        apply Or.inl
        exact control_settings_context (by rw [← wireType]; change 7 ≠ 4; decide)
          (goaway_protocol c state id row value duplicates raw clean.2 wireType.symm clean.1)
      | maxPushId value =>
        simp only [payload, Except.ok.injEq] at parsed
        subst frame
        have clean := scalar_payload_clean (Or.inr (Or.inr rfl)) payload
        apply Or.inl
        exact control_settings_context (by rw [← wireType]; change 13 ≠ 4; decide)
          (max_push_protocol c state id row value duplicates raw clean.2 wireType.symm clean.1)
      | unknown kind bytes =>
        simp only [payload, Except.ok.injEq] at parsed
        subst frame
        obtain ⟨sameType, sameBytes, unassigned, notReserved⟩ := payload_unknown raw kind bytes payload
        have rawSame : raw = ⟨kind, bytes⟩ := by cases raw; simp_all
        subst raw
        exact Or.inl (control_unknown_refines c state id row kind bytes duplicates
          (Or.inr ⟨bounded, unassigned, notReserved⟩))

#print axioms control_early_context
#print axioms control_settings_context
#print axioms single_varint_bound
#print axioms scalar_payload_clean
#print axioms settings_payload_parsed
#print axioms control_message_refines
#print axioms control_unknown_refines
#print axioms run_control_frame_refines

end Http3Engine.Refinement
