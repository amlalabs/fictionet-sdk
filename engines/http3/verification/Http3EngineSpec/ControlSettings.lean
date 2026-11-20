import Http3EngineSpec.ControlRefinement
import Http3EngineSpec.SettingsRefinement

namespace Http3Engine.Refinement

def settingsParameters (settings : Settings) : List Setting :=
  (match settings.fields with | none => [] | some maximum => [⟨6, maximum⟩]) ++
    [⟨1, settings.table⟩, ⟨7, settings.blocked⟩]

theorem settings_parameters_values (settings : Settings) :
    settingsValues (settingsParameters settings) = settings := by
  cases settings with
  | mk fields table blocked =>
    cases fields <;> simp [settingsParameters, settingsValues]

theorem settings_parameters_lookup (settings : Settings) :
    Http3Spec.lookupSetting (settingsParameters settings) 6 = settings.fields ∧
    Http3Spec.lookupSetting (settingsParameters settings) 7 = some settings.blocked ∧
    Http3Spec.lookupSetting (settingsParameters settings) 1 = some settings.table := by
  cases settings with
  | mk fields table blocked =>
    cases fields <;> simp [settingsParameters, Http3Spec.lookupSetting]

/-- RFC 9114 section 7.2.4.2: the engine's early-data admission is the
protocol's. A server whose local SETTINGS are `EarlyCompatible` with the
remembered ones may accept 0-RTT (`Http3Spec.CanAcceptZeroRtt`): the remembered
settings are compatible with its current ones, and its own SETTINGS frame is
the frame the protocol requires to exist. -/
theorem early_acceptance_protocol (old : Settings) (fresh : List Setting)
    (compatible : EarlyCompatible old (settingsValues fresh)) :
    Http3Spec.CanAcceptZeroRtt
      { role := .server, settings := Http3Spec.SettingsValues.ofParams fresh }
      (some (settingsParameters old)) := by
  have joined := early_settings_protocol (settingsParameters old) fresh
  rw [settings_parameters_values] at joined
  obtain ⟨six, seven, one⟩ := settings_parameters_lookup old
  have fieldRule : (match old.fields, Http3Spec.lookupSetting fresh 6 with
      | none, none => True
      | some n, some m => n ≤ m
      | _, _ => False) := compatible.1
  have blockedRule : old.blocked ≤ (Http3Spec.lookupSetting fresh 7).getD 0 := compatible.2.1
  have tableRule : old.table ≠ 0 → (Http3Spec.lookupSetting fresh 1).getD 0 = old.table :=
    compatible.2.2
  refine ⟨rfl, ?_, fresh, rfl, (joined.mp compatible).1, fun _ present => present⟩
  unfold Http3Spec.rememberedCompatible
  simp only [Http3Spec.SettingsValues.ofParams, Http3Spec.SettingId.maxFieldSectionSize,
    Http3Spec.SettingId.qpackBlockedStreams, Http3Spec.SettingId.qpackMaxTableCapacity,
    six, seven, one, Option.getD_some]
  cases current : Http3Spec.lookupSetting fresh 6 <;> cases remembered : old.fields <;>
    simp only [current, remembered] at fieldRule <;>
    simp <;> omega

/-- RFC 9114 section 7.2.4.2: every valid server start that accepted early
data satisfies the protocol's acceptance rule for its local SETTINGS. -/
theorem negotiated_early_protocol {c : Config} {n : Negotiated} (valid : NegotiatedValid c n)
    (server : c.role = .server) (accepted : n.earlyAccepted = true) :
    ∃ old, n.remembered = some old ∧
      Http3Spec.CanAcceptZeroRtt
        { role := .server, settings := Http3Spec.SettingsValues.ofParams c.localSettings }
        (some (settingsParameters old)) := by
  obtain ⟨old, remembered, compatible⟩ := valid.2.2.2.2 server accepted
  exact ⟨old, remembered, early_acceptance_protocol old c.localSettings compatible⟩

def settingsMeaning (c : Config) (state : Connection) : Http3Spec.ConnState :=
  { controlMeaning c state with zeroRttAccepted :=
      if state.negotiated.earlyAccepted then some (settingsParameters (state.negotiated.remembered.getD {})) else none }

theorem settings_parameters_bounds (bytes : Bytes) :
    ∀ setting ∈ (Http3Spec.settingsParams bytes).1, VarInt setting.id ∧ VarInt setting.value := by
  have aux (fuel : Nat) : ∀ bytes setting,
      setting ∈ (Http3Spec.settingsParamsAux fuel bytes).1 →
        VarInt setting.id ∧ VarInt setting.value := by
    induction fuel with
    | zero => simp [Http3Spec.settingsParamsAux]
    | succ fuel ih =>
      intro bytes setting member
      cases bytes with
      | nil => simp [Http3Spec.settingsParamsAux] at member
      | cons first rest =>
        simp only [Http3Spec.settingsParamsAux] at member
        cases identifier : Http3Spec.decodeVarint (first :: rest) with
        | none => simp [identifier] at member
        | some pair =>
          rcases pair with ⟨id, suffix⟩
          simp only [identifier] at member
          cases value : Http3Spec.decodeVarint suffix with
          | none => simp [value] at member
          | some pair =>
            rcases pair with ⟨number, suffix⟩
            simp only [value, List.mem_cons] at member
            rcases member with rfl | member
            · exact ⟨parsed_varint_admitted identifier, parsed_varint_admitted value⟩
            · exact ih suffix setting member
  exact aux bytes.length bytes

theorem has_dup_false (ids : List Nat) : Http3Spec.hasDup ids = false ↔ ids.Nodup := by
  induction ids with
  | nil => simp [Http3Spec.hasDup]
  | cons id rest ih => simp [Http3Spec.hasDup, ih, List.nodup_cons]

theorem settings_well_formed (settings : List Setting)
    (bounds : ∀ setting ∈ settings, VarInt setting.id ∧ VarInt setting.value) :
    SettingsWellFormed settings ↔ settings.any (fun setting => Http3Spec.isReservedH2Setting setting.id) = false := by
  simp only [SettingsWellFormed, List.any_eq_false]
  constructor
  · intro valid setting member
    simpa using (valid setting member).2.2
  · intro reserved setting member
    exact ⟨(bounds setting member).1, (bounds setting member).2, by simpa using reserved setting member⟩

theorem settings_payload (raw : Http3Spec.RawFrame) (settings : List Setting)
    (type : raw.type = Http3Spec.FrameType.settings)
    (parsed : Http3Spec.settingsParams raw.payload = (settings, true)) :
    Http3Spec.checkPayload raw =
      { frame := some (.settings settings)
        must := if settings.any (fun setting => Http3Spec.isReservedH2Setting setting.id)
          then [.conn .settingsError] else []
        may := if Http3Spec.hasDup (settings.map (·.id)) then [.conn .settingsError] else [] } := by
  simp [Http3Spec.checkPayload, type, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.settings, Http3Spec.FrameType.data, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.cancelPush, parsed]

theorem qpack_setting_compatible (previous : Nat) (settings : List Setting) :
    Qpack.zeroRttSettingOk previous (Http3Spec.lookupSetting settings 1) ↔
      ¬ (previous ≠ 0 ∧ (settingsValues settings).table ≠ previous) := by
  unfold Qpack.zeroRttSettingOk
  change (previous = 0 ∨ Http3Spec.lookupSetting settings 1 = some previous) ↔
    ¬ (previous ≠ 0 ∧ (Http3Spec.lookupSetting settings 1).getD 0 ≠ previous)
  cases Http3Spec.lookupSetting settings 1 <;> simp; omega

/-- The joint HTTP/3 and QPACK SETTINGS verdict. QPACK uses the specific
decoder-stream error for changing a nonzero maximum (RFC 9204 3.2.3). -/
def SettingsControlRefines (c : Config) (state after : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) (settings : List Setting) : Prop :=
  ControlRefines state after (Http3Spec.controlFrame (settingsMeaning c state) row.settingsSeen raw) ∨
    (¬ Qpack.zeroRttSettingOk state.peerSettings.table (Http3Spec.lookupSetting settings 1) ∧
      Error.decoderStream.code = Qpack.zeroRttSettingError.code.value ∧
      after = connectionError state .decoderStream)

theorem settings_control_ok (connection : Http3Spec.ConnState) (raw : Http3Spec.RawFrame)
    (settings : List Setting) (type : raw.type = Http3Spec.FrameType.settings)
    (parsed : Http3Spec.settingsParams raw.payload = (settings, true))
    (reserved : settings.any (fun setting => Http3Spec.isReservedH2Setting setting.id) = false)
    (early : connection.role = .client → ∀ previous, connection.zeroRttAccepted = some previous →
      Http3Spec.zeroRttSettingsViolation previous settings = false) :
    Http3Spec.Allowed (Http3Spec.controlFrame connection false raw) .ok := by
  cases role : connection.role <;> cases remembered : connection.zeroRttAccepted
  all_goals
    simp [Http3Spec.Allowed, Http3Spec.controlFrame, settings_payload raw settings type parsed,
      type, reserved, role, remembered, early, Http3Spec.errIf,
      Http3Spec.FrameType.settings, Http3Spec.FrameType.data, Http3Spec.FrameType.headers,
      Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.maxPushId]

theorem settings_control_error (connection : Http3Spec.ConnState) (seen : Bool)
    (raw : Http3Spec.RawFrame) (settings : List Setting)
    (type : raw.type = Http3Spec.FrameType.settings)
    (parsed : Http3Spec.settingsParams raw.payload = (settings, true))
    (violation : settings.any (fun setting => Http3Spec.isReservedH2Setting setting.id) = true ∨
      Http3Spec.hasDup (settings.map (·.id)) = true ∨
      (seen = false ∧ connection.role = .client ∧ ∃ previous,
        connection.zeroRttAccepted = some previous ∧
        Http3Spec.zeroRttSettingsViolation previous settings = true)) :
    Http3Spec.Allowed (Http3Spec.controlFrame connection seen raw) (.connError .settingsError) := by
  rcases violation with reserved | duplicate | ⟨rfl, role, previous, remembered, bad⟩
  · simp [Http3Spec.Allowed, Http3Spec.controlFrame, settings_payload raw settings type parsed,
      reserved]
  · simp [Http3Spec.Allowed, Http3Spec.controlFrame, settings_payload raw settings type parsed,
      duplicate]
  · simp [Http3Spec.Allowed, Http3Spec.controlFrame, settings_payload raw settings type parsed,
      type, role, remembered, bad, Http3Spec.errIf]

theorem settings_protocol (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (settings : List Setting) (duplicates : Bool) (raw : Http3Spec.RawFrame)
    (type : raw.type = Http3Spec.FrameType.settings)
    (parsed : Http3Spec.settingsParams raw.payload = (settings, true))
    (remembered : c.role = .client → state.negotiated.earlyAccepted = true →
      (state.negotiated.remembered.getD {}).table ≠ 0 →
      state.peerSettings.table = (state.negotiated.remembered.getD {}).table) :
    SettingsControlRefines c state (controlFrame c state id row (.settings settings) duplicates)
      row raw settings := by
  classical
  have bounds := settings_parameters_bounds raw.payload
  rw [parsed] at bounds
  have wellFormed := settings_well_formed settings bounds
  cases seen : row.settingsSeen with
  | true =>
    apply Or.inl ∘ Or.inr ∘ Or.inl
    refine ⟨.frameUnexpected, .frameUnexpected, ?_, rfl, ?_⟩
    · simp [Http3Spec.Allowed, Http3Spec.controlFrame, settings_payload raw settings type parsed,
        seen, type, Http3Spec.errIf, Http3Spec.FrameType.settings]
    · simp [controlFrame, seen]
  | false =>
    by_cases bad : ¬ SettingsWellFormed settings ∨
        (duplicates = true ∧ ¬ (settings.map Http3Spec.Setting.id).Nodup)
    · apply Or.inl ∘ Or.inr ∘ Or.inl
      refine ⟨.settings, .settingsError, ?_, rfl, ?_⟩
      · apply settings_control_error _ _ raw settings type parsed
        rcases bad with reserved | duplicate
        · apply Or.inl
          exact Bool.eq_true_of_not_eq_false (fun h => reserved (wellFormed.mpr h))
        · apply Or.inr ∘ Or.inl
          exact Bool.eq_true_of_not_eq_false (fun h => duplicate.2 ((has_dup_false _).mp h))
      · simp [controlFrame, seen, bad]
    · by_cases capacity : state.peerSettings.table ≠ 0 ∧
          (settingsValues settings).table ≠ state.peerSettings.table
      · apply Or.inr
        refine ⟨fun allowed => (qpack_setting_compatible _ _).mp allowed capacity, rfl, ?_⟩
        simp [controlFrame, seen, bad, capacity]
      · by_cases early : c.role = .client ∧ state.negotiated.earlyAccepted = true ∧
            ¬ EarlyCompatible (state.negotiated.remembered.getD {}) (settingsValues settings)
        · apply Or.inl ∘ Or.inr ∘ Or.inl
          refine ⟨.settings, .settingsError, ?_, rfl, ?_⟩
          · apply settings_control_error _ _ raw settings type parsed
            apply Or.inr ∘ Or.inr
            refine ⟨seen, early.1, settingsParameters (state.negotiated.remembered.getD {}), ?_, ?_⟩
            · simp [settingsMeaning, early.2.1]
            · apply Bool.eq_true_of_not_eq_false
              intro compatible
              apply early.2.2
              have same := early_settings_protocol
                (settingsParameters (state.negotiated.remembered.getD {})) settings
              rw [settings_parameters_values] at same
              apply same.mpr
              refine ⟨compatible, ?_⟩
              by_cases zero : (state.negotiated.remembered.getD {}).table = 0
              · simp [Qpack.zeroRttSettingOk, zero]
              · rw [← remembered early.1 early.2.1 zero]
                exact (qpack_setting_compatible _ _).mpr capacity
          · simp [controlFrame, seen, bad, capacity, early]
        · apply Or.inl ∘ Or.inl
          constructor
          · rw [seen]
            apply settings_control_ok _ raw settings type parsed
            · exact wellFormed.mp (by
                by_contra no
                exact bad (Or.inl no))
            · intro role previous accepted
              have role : c.role = .client := role
              cases announced : state.negotiated.earlyAccepted with
              | false => simp [settingsMeaning, announced] at accepted
              | true =>
                simp only [settingsMeaning, announced, ite_true, Option.some.injEq] at accepted
                subst previous
                have compatible : EarlyCompatible (state.negotiated.remembered.getD {})
                    (settingsValues settings) := by
                  by_contra no
                  exact early ⟨role, announced, no⟩
                have same := early_settings_protocol
                  (settingsParameters (state.negotiated.remembered.getD {})) settings
                rw [settings_parameters_values] at same
                exact (same.mp compatible).1
          · simp [controlFrame, seen, bad, capacity, early, putStream]

#print axioms settings_parameters_values
#print axioms settings_parameters_lookup
#print axioms early_acceptance_protocol
#print axioms negotiated_early_protocol
#print axioms settings_parameters_bounds
#print axioms settings_well_formed
#print axioms settings_payload
#print axioms qpack_setting_compatible
#print axioms settings_control_ok
#print axioms settings_control_error
#print axioms settings_protocol

end Http3Engine.Refinement
