import Http3EngineSpec

/-! Accepted early data must respect every remembered understood limit,
including defaults when no previous settings were retained. RFC 9114
section 7.2.4.2 and RFC 9204 section 3.2.3. -/

namespace Http3Engine.Refinement

/-- HTTP's field-size and blocked-stream rules combine with QPACK's
separate nonzero maximum-capacity rule. Both use actual setting parameters. -/
theorem early_settings_protocol (remembered fresh : List Setting) :
    EarlyCompatible (settingsValues remembered) (settingsValues fresh) ↔
      Http3Spec.zeroRttSettingsViolation remembered fresh = false ∧
      Qpack.zeroRttSettingOk (settingsValues remembered).table
        (Http3Spec.lookupSetting fresh 1) := by
  change ((match Http3Spec.lookupSetting remembered 6, Http3Spec.lookupSetting fresh 6 with
      | none, none => True
      | some old, some next => old ≤ next
      | _, _ => False) ∧
    (Http3Spec.lookupSetting remembered 7).getD 0 ≤ (Http3Spec.lookupSetting fresh 7).getD 0 ∧
    ((Http3Spec.lookupSetting remembered 1).getD 0 ≠ 0 →
      (Http3Spec.lookupSetting fresh 1).getD 0 = (Http3Spec.lookupSetting remembered 1).getD 0)) ↔ _
  unfold Http3Spec.zeroRttSettingsViolation Qpack.zeroRttSettingOk
  change _ ↔ _ ∧ ((Http3Spec.lookupSetting remembered 1).getD 0 = 0 ∨
    Http3Spec.lookupSetting fresh 1 = some ((Http3Spec.lookupSetting remembered 1).getD 0))
  cases oldFields : Http3Spec.lookupSetting remembered 6 <;>
    cases newFields : Http3Spec.lookupSetting fresh 6 <;>
    cases table : Http3Spec.lookupSetting fresh 1 <;>
    simp [Http3Spec.SettingId.maxFieldSectionSize, Http3Spec.SettingId.qpackBlockedStreams,
      Http3Spec.SettingId.qpackMaxTableCapacity, oldFields, newFields] <;> omega

/-- A remembered nonzero blocked-stream limit cannot disappear after
0-RTT acceptance. The earlier protocol check omitted this understood limit. -/
theorem missing_early_blocked_limit :
    Http3Spec.zeroRttSettingsViolation [⟨7, 1⟩] [] = true := by decide +kernel

/-- RFC 9114 section 7.2.4.2: a reduced or omitted remembered table capacity
is a reduced limit under HTTP/3's own rule as well as a change under RFC 9204
section 3.2.3. -/
theorem reduced_early_table_capacity :
    Http3Spec.zeroRttSettingsViolation [⟨1, 64⟩] [⟨1, 32⟩] = true ∧
      Http3Spec.zeroRttSettingsViolation [⟨1, 64⟩] [] = true ∧
      Http3Spec.zeroRttSettingsViolation [⟨1, 64⟩] [⟨1, 64⟩] = false := by decide +kernel

/-- With no retained settings, the previous understanding is the protocol
default (unlimited field size), not permission to skip compatibility checks. -/
theorem default_early_fields_reduce :
    ¬ EarlyCompatible {} (settingsValues [⟨6, 4096⟩]) ∧
      Http3Spec.zeroRttSettingsViolation [] [⟨6, 4096⟩] = true := by
  constructor
  · simp [EarlyCompatible, settingsValues]
  · decide +kernel

#print axioms early_settings_protocol
#print axioms missing_early_blocked_limit
#print axioms reduced_early_table_capacity
#print axioms default_early_fields_reduce

end Http3Engine.Refinement
