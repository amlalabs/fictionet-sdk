module

public import Qpack.Facts.DecodeTable
public import Qpack.Spec.DecodeState
public import Qpack.Spec.DecodeState.DecoderRules
public import Qpack.Spec.DecodeState.Encoder
public import Qpack.Spec.DecodeState.Histories

section

@[expose] public section

namespace Qpack
/-- RFC 9204 Appendix B.1: a section on stream 0 with a literal field line
with a static name reference, `:path=/index.html`. -/
example :
    decodeSection floorLimits strictPolicy ⟨0, 0, {}, 0, [], [], []⟩ 0
      [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] =
    .decoded 0 [⟨ascii ":path", ascii "/index.html", false⟩] := by decide +kernel
example : processEncoderStream floorLimits 220 {} b2Encoder =
    .ok b2Table
      [.setCapacity 220, .insertNameRef (.static 0) (ascii "www.example.com"),
       .insertNameRef (.static 1) (ascii "/sample/path")] [] := by decide +kernel
example : b2Table.size = 106 := by decide +kernel
/-- Appendix B.2, stream 4: Required Insert Count 2, Base 0, two post-Base
indexed lines. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 0, b2Table, 0, [], [], []⟩ 4 [0x03, 0x81, 0x10, 0x11] =
    .decoded 2 [⟨ascii ":authority", ascii "www.example.com", false⟩,
                ⟨ascii ":path", ascii "/sample/path", false⟩] := by decide +kernel
/-- With an empty table the same section blocks, and with
SETTINGS_QPACK_BLOCKED_STREAMS = 0 that is a connection error. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [], [], []⟩ 4 [0x03, 0x81, 0x10, 0x11] =
    .blocked ⟨4, 2, 0, [0x10, 0x11]⟩ := by decide +kernel
example :
    decodeSection floorLimits strictPolicy ⟨220, 0, {}, 0, [], [], []⟩ 4 [0x03, 0x81, 0x10, 0x11] =
    .error dfConnection := by decide +kernel

example :
    applyDecoderInstr ⟨220, 0, b2Table, 0, [⟨4, 2, [0, 1], false⟩]⟩ (.sectionAck 4) =
    some ⟨220, 0, b2Table, 2, []⟩ := by decide +kernel
/-- A second acknowledgment for stream 4 is a decoder stream error. -/
example :
    processDecoderStream floorLimits ⟨220, 0, b2Table, 0, [⟨4, 2, [0, 1], false⟩]⟩ [0x84, 0x84] =
    .error decoderStreamError := by decide +kernel
/-- A Stream Cancellation for stream 4 followed by a Section Acknowledgment
for it is not an error: the cancelled section was never acknowledged. -/
example :
    processDecoderStream floorLimits ⟨220, 0, b2Table, 0, [⟨4, 2, [0, 1], false⟩]⟩ [0x44, 0x84] =
    .ok ⟨220, 0, b2Table, 2, []⟩ [.streamCancel 4, .sectionAck 4] [] := by decide +kernel
/-- After the cancellation the section's references no longer hold its
entries. -/
example :
    ({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table, knownReceived := 2,
       outstanding := [⟨4, 2, [0, 1], true⟩] } : EncoderState).evictable 0 := by
  simp [EncoderState.evictable]

/-- Section 2.2.1: while stream 4 holds a blocked section, a later section on
stream 4 is blocked too, even with Required Insert Count 0 (`:method GET`,
static 17). The same section on stream 8 decodes at once. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 4
      [0x00, 0x00, 0xd1] = .blocked ⟨4, 0, 0, [0xd1]⟩ := by decide +kernel
example :
    decodeSection floorLimits strictPolicy ⟨220, 2, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 8
      [0x00, 0x00, 0xd1] = .decoded 0 [⟨ascii ":method", ascii "GET", false⟩] := by decide +kernel
/-- Once both inserts arrive, stream 4 resumes with its earliest held
section. -/
example :
    resumeSection floorLimits strictPolicy
      ⟨220, 1, b2Table, 0, [⟨4, 2, 0, [0x10, 0x11]⟩, ⟨4, 0, 0, [0xd1]⟩], [], []⟩ 4 =
    some (.decoded 2 [⟨ascii ":authority", ascii "www.example.com", false⟩,
                      ⟨ascii ":path", ascii "/sample/path", false⟩]) := by decide +kernel
example :
    resumeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 4 =
    none := by decide +kernel

/-- Section 2.1.2 with SETTINGS_QPACK_BLOCKED_STREAMS = 1: stream 4 holds a
section with Required Insert Count 2 and both inserts have arrived, so stream
4 is unblocked though not yet resumed. A section on stream 8 that needs a
third insert blocks stream 8 alone: one blocked stream, which is allowed. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, b2Table, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 8
      [0x04, 0x00, 0x80] = .blocked ⟨8, 3, 3, [0x80]⟩ := by decide +kernel
/-- With stream 4 still blocked (empty table), the same section on stream 8
would be a second blocked stream: a connection error. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 8
      [0x04, 0x00, 0x80] = .error dfConnection := by decide +kernel

/-- Sections 2.2.2.2, 4.4.2: a decoder may cancel only a stream it reset or
abandoned, and with a non-zero maximum capacity it must. -/
example : ¬ DecoderMaySend ({ maxTableCapacity := 220, blockedStreams := 1 } : DecoderState)
    (.streamCancel 4) := by
  simp [DecoderMaySend]
example : (({ maxTableCapacity := 220, blockedStreams := 1 } : DecoderState).onAbandon 4).owes
    (.streamCancel 4) := by
  simp [DecoderState.owes, DecoderState.onAbandon]
/-- Section 2.2.2.1: a decoded section with a non-zero Required Insert Count
is owed an acknowledgment. -/
example : (({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table } : DecoderState).afterSection 4
    (.decoded 2 [])).owes (.sectionAck 4) := by
  simp [DecoderState.owes, DecoderState.afterSection]

/-- Sections 4.5.4, 7.1.3: a never-indexed field line may not be inserted. -/
example :
    ¬ EncoderMayInsertField
      ({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table } : EncoderState)
      ⟨ascii "custom-key", ascii "custom-value", true⟩
      (.insertLiteral (ascii "custom-key") (ascii "custom-value")) := by
  intro h
  exact Bool.noConfusion h.1
example : processEncoderStream floorLimits 220 b2Table
    [0x4a, 0x63, 0x75, 0x73, 0x74, 0x6f, 0x6d, 0x2d, 0x6b, 0x65, 0x79, 0x0c, 0x63, 0x75, 0x73,
     0x74, 0x6f, 0x6d, 0x2d, 0x76, 0x61, 0x6c, 0x75, 0x65] =
    .ok b3Table [.insertLiteral (ascii "custom-key") (ascii "custom-value")] [] := by decide +kernel
example : b3Table.size = 160 := by decide +kernel
/-- An increment past the encoder's insert count is a decoder stream error. -/
example : processDecoderStream floorLimits ⟨220, 0, b3Table, 2, []⟩ [0x02] =
    .error decoderStreamError := by decide +kernel
/-- An increment of zero is a decoder stream error. -/
example : processDecoderStream floorLimits ⟨220, 0, b3Table, 2, []⟩ [0x00] =
    .error decoderStreamError := by decide +kernel

example : processEncoderStream floorLimits 220 b3Table [0x02] = .ok b4Table [.duplicate 2] [] := by
  decide +kernel
example : b4Table.size = 217 := by decide +kernel
example :
    decodeSection floorLimits strictPolicy ⟨220, 0, b4Table, 3, [], [], []⟩ 8 [0x05, 0x00, 0x80, 0xc1, 0x81] =
    .decoded 4 [⟨ascii ":authority", ascii "www.example.com", false⟩, ⟨ascii ":path", ascii "/", false⟩,
                ⟨ascii "custom-key", ascii "custom-value", false⟩] := by decide +kernel
example : processEncoderStream floorLimits 220 b4Table
    [0x81, 0x0d, 0x63, 0x75, 0x73, 0x74, 0x6f, 0x6d, 0x2d, 0x76, 0x61, 0x6c, 0x75, 0x65, 0x32] =
    .ok b5Table [.insertNameRef (.dynamic 1) (ascii "custom-value2")] [] := by decide +kernel
example : b5Table.size = 215 := by decide +kernel
/-- An invalid static index in a field section is a connection error. -/
example : decodeSection floorLimits strictPolicy ⟨0, 0, {}, 0, [], [], []⟩ 0 [0x00, 0x00, 0xff, 0x24] =
    .error dfConnection := by decide +kernel
/-- On the encoder stream, a capacity above the maximum is an encoder stream
error. -/
example : processEncoderStream floorLimits 100 {} [0x3f, 0xbd, 0x01] = .error encoderStreamError := by
  decide +kernel
/-- A partial instruction waits. -/
example : processEncoderStream floorLimits 220 {} [0x3f, 0xbd] = .ok {} [] [0x3f, 0xbd] := by decide +kernel
/-- Section 4.5.1.2: an empty section may use Base 127, including a
nonminimal encoding of Delta Base. No representation or reference is hidden. -/
example : EncoderMaySendSection (EncoderState.initial 0 0) 0 [] [0, 0x7f, 0x80, 0] := by
  refine ⟨[], 127, [], [], [0, 0x7f, 0x80, 0], rfl, rfl, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · simp
  · simp
  · simp [EncoderState.blockingOk, EncoderState.initial, requiredInsertCount]
  · exact ⟨floorLimits, 0, [0x7f, 0x80, 0], 0, [0x7f, 0x80, 0], 0x7f,
      [0x80, 0], 127, by decide +kernel⟩

/-- Sections 2.1.1 and 4.5: the dynamic references used on the wire become
outstanding even when their insertions were previously acknowledged. -/
example : EncoderStep floorLimits ⟨220, 0, b2Table, 2, []⟩
    (.section 4 [⟨ascii ":authority", ascii "www.example.com", false⟩,
                 ⟨ascii ":path", ascii "/sample/path", false⟩] [0x03, 0x81, 0x10, 0x11])
    ⟨220, 0, b2Table, 2, [⟨4, 2, [0, 1], false⟩]⟩ := by
  apply EncoderStep.section (refs := [0, 1])
  refine ⟨0, [.indexed (.postBase 0), .indexed (.postBase 1)],
    [[0x10], [0x11]], [0x03, 0x81], rfl, rfl, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · simp [RepFor, lookupFieldRef, DynTable.getAbs_eq_entry, b2Table]
  · intro p hp
    have h : p = (.indexed (.postBase 0), [0x10]) ∨
        p = (.indexed (.postBase 1), [0x11]) := by simpa using hp
    rcases h with rfl | rfl <;> exact ⟨floorLimits, by decide +kernel⟩
  · simp [EncoderState.blockingOk, requiredInsertCount]
  · exact ⟨floorLimits, 3, [0x81], 3, [0x81], 0x81, [], 1, by decide +kernel⟩
example : ¬ (EncoderState.afterSection ⟨220, 0, b2Table, 2, []⟩ 4 [0, 1]).evictable 0 := by
  simp [EncoderState.afterSection, requiredInsertCount, EncoderState.evictable]

/-- Section 3.2.3: nonzero remembered capacity must be sent unchanged;
omission is an error, while a previously zero value may increase. -/
example : ¬ zeroRttSettingOk 220 none := by simp [zeroRttSettingOk]
example : ¬ zeroRttSettingOk 220 (some 221) := by simp [zeroRttSettingOk]
example : EncoderTrace floorLimits none [.settings (some 220) 1]
    (EncoderState.initial 220 1) := by
  refine ⟨by decide, EncoderRun.cons (EncoderStep.settings ?_) EncoderRun.nil⟩
  exact Or.inl rfl

/-- Sections 2.1.2 and 5, RFC 9114 Section 7.2.4.2: without 0-RTT, an encoder
starts from the default settings, so before SETTINGS arrives it may not risk
any blocked stream. -/
example (lim : Limits) (st : EncoderState) (h : EncoderTrace lim none [] st) :
    st.blockedStreams = 0 ∧ st.maxTableCapacity = 0 := by
  obtain ⟨-, run⟩ := h
  cases run
  exact ⟨rfl, rfl⟩

/-- Sections 3.2.2, 3.2.3 and 4.3.1: under a zero maximum the encoder may send
no instruction, and a decoder must reject any insert (larger than the zero
capacity) or capacity above zero, while a capacity of zero exceeds nothing. -/
example : ¬ EncoderMaySend (EncoderState.initial 0 0) (.setCapacity 0) ∧
    processEncoderStream floorLimits 0 {} [0x20] = .ok {} [.setCapacity 0] [] ∧
    processEncoderStream floorLimits 0 {} [0x21] = .error encoderStreamError ∧
    processEncoderStream floorLimits 0 {} [0xc1, 0x01, 0x61] = .error encoderStreamError := by
  refine ⟨fun h => h.1 rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Section 7.4 distinguishes a request stream from a push stream. -/
example : decodeSection floorLimits strictPolicy (DecoderState.initial 0 0) 0
    [0, 0, 0x50, 0x7f, 0x89, 0x26] = .error ⟨.decompressionFailed, .stream⟩ := by decide +kernel
example : decodeSection floorLimits strictPolicy (DecoderState.initial 0 0) 3
    [0, 0, 0x50, 0x7f, 0x89, 0x26] = .error dfEither := by decide +kernel

/-- Sections 3.1 and 7.4: this section has both an invalid static name
index and an over-limit value. Either fault may be detected first; the
connection scope for the static-index fault is preserved. -/
example : sectionFaults floorLimits (DecoderState.initial 0 0) 0
    [0, 0, 0x5f, 0x54, 0x7f, 0x89, 0x26] =
    [dfConnection, ⟨.decompressionFailed, .stream⟩] := by decide +kernel
example : SectionOutcomeAllowed floorLimits strictPolicy (DecoderState.initial 0 0) 0
    [0, 0, 0x5f, 0x54, 0x7f, 0x89, 0x26] (.error dfConnection) := by
  exact Or.inr ⟨dfConnection, by decide +kernel, by simp [QpackError.allows, dfConnection]⟩
example : SectionOutcomeAllowed floorLimits strictPolicy (DecoderState.initial 0 0) 0
    [0, 0, 0x5f, 0x54, 0x7f, 0x89, 0x26] (.error ⟨.decompressionFailed, .stream⟩) := by
  exact Or.inr ⟨⟨.decompressionFailed, .stream⟩, by decide +kernel, by simp [QpackError.allows]⟩
/-- Sections 2.2.1, 3.1 and 7.4: competing faults remain independently
reportable when a held section is resumed, using its saved prefix values. -/
example : ResumeOutcomeAllowed floorLimits strictPolicy
    ⟨220, 1, b2Table, 0, [⟨4, 2, 0, [0x5f, 0x54, 0x7f, 0x89, 0x26]⟩], [], []⟩ 4
    (some (.error dfConnection)) := by
  refine ⟨.error dfConnection, rfl, Or.inr ?_⟩
  exact ⟨dfConnection, by decide +kernel, by simp [QpackError.allows, dfConnection]⟩

namespace Examples
example : DecoderTraceComplete floorLimits strictPolicy 0 0 literalRun
    (DecoderState.initial 0 0) := by
  refine ⟨DecoderRun.cons (DecoderStep.section (by decide) ?_) DecoderRun.nil,
    rfl, ?_⟩
  · intro e h
    cases h
  · simp [DecoderState.settled, DecoderState.initial]

example : ¬ DecoderTrace floorLimits strictPolicy 0 0 emptyLiteralRun
    (DecoderState.initial 0 0) := by
  intro h
  cases h with
  | cons step tail =>
    cases step with
    | «section» decoded _ =>
      have mismatch : decodeSection floorLimits strictPolicy (DecoderState.initial 0 0)
          0 literalBytes ≠ .decoded 0 [] := by decide
      exact mismatch decoded

end Examples
end Qpack

end
