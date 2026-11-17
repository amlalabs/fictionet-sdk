import Http3ProtoSpec
import Http3Writing
import Http3Streaming

/-!
The HTTP/3 wire relations and parsers agree, including nonminimal integer
widths and duplicate or reserved SETTINGS parameters. Sender legality is
separate from parsing: a receiver must still recognize a forbidden setting.
RFC 9114 sections 7.1 and 7.2.4; RFC 9000 section 16.
-/

namespace Http3Spec

private theorem beValue_cons (first : UInt8) (rest : Bytes) :
    beValue (first :: rest) = first.toNat * 256 ^ rest.length + beValue rest := by
  simp only [beValue, List.map_cons, Wire.beNat_cons, List.length_map]
  rfl

private theorem beValue_lt (bytes : Bytes) : beValue bytes < 256 ^ bytes.length := by
  simpa [beValue] using Wire.beNat_lt (bytes.map fun b => ⟨b.toBitVec⟩)

/-- Every permitted varint encoding reads back with exactly its suffix. -/
theorem varint_encoding_reads {value : Nat} {bytes : Bytes}
    (encoded : VarintEncoding value bytes) (rest : Bytes) :
    decodeVarint (bytes ++ rest) = some (value, rest) := by
  obtain ⟨tag, tagBound, length, fits, meaning⟩ := encoded
  cases bytes with
  | nil => simp at length
  | cons first tail =>
    have tailBound := beValue_lt tail
    rw [beValue_cons] at meaning
    have width : varintLength first = (first :: tail).length := by
      have tailLength : tail.length = 2 ^ tag - 1 := by
        simp only [List.length_cons] at length
        omega
      suffices high : first.toNat / 64 = tag by simp only [varintLength, high, length]
      rw [tailLength] at tailBound meaning
      have tags : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
      rcases tags with rfl | rfl | rfl | rfl
      all_goals norm_num at fits meaning tailBound
      all_goals omega
    have whole : decodeVarint (first :: tail) = some (value, []) := by
      simp only [decodeVarint, width, Nat.lt_irrefl, ite_false,
        List.take_length, List.drop_length]
      rw [length]
      have original : beValue (first :: tail) =
          tag * 2 ^ (8 * 2 ^ tag - 2) + value := by
        rw [beValue_cons]
        exact meaning
      simp [original, Nat.add_mod, Nat.mod_eq_of_lt fits]
    simpa using Streaming.decodeVarint_append whole rest

theorem settings_encoding_reads {settings : List Setting} {bytes : Bytes}
    (encoded : SettingsEncoding settings bytes) : settingsParams bytes = (settings, true) := by
  have count : settings.length ≤ bytes.length := by
    induction encoded with
    | nil => simp
    | @cons setting settings identifier value tail idEncoding _ _ ih =>
      obtain ⟨tag, _, length, _⟩ := idEncoding
      have positive := Nat.two_pow_pos tag
      simp only [List.length_cons, List.length_append]
      omega
  have aux : ∀ fuel, settings.length ≤ fuel → settingsParamsAux fuel bytes = (settings, true) := by
    clear count
    induction encoded with
    | nil => intro fuel _; cases fuel <;> rfl
    | @cons setting settings identifier value tail idEncoding valueEncoding tailEncoding ih =>
      intro fuel enough
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
        have nonempty : identifier ≠ [] := by
          obtain ⟨k, _, length, _⟩ := idEncoding
          intro empty
          simp [empty] at length
        cases identifier with
        | nil => exact False.elim (nonempty rfl)
        | cons first suffix =>
          simp only [List.cons_append, settingsParamsAux]
          rw [show first :: (suffix ++ value ++ tail) = (first :: suffix) ++ (value ++ tail) by simp]
          simp only [varint_encoding_reads idEncoding, varint_encoding_reads valueEncoding]
          rw [ih fuel (by simp only [List.length_cons] at enough; omega)]
  exact aux bytes.length count

/-- Layout-valid frames preserve their precise typed value. Semantic errors
such as a reserved setting remain in `must`; they do not destroy the parse. -/
theorem payload_encoding_reads {frame : Frame} {payload : Bytes}
    (encoded : PayloadEncoding frame payload) :
    (checkPayload ⟨frame.type, payload⟩).frame = some frame := by
  cases frame with
  | data bytes | headers bytes => cases encoded; rfl
  | cancelPush value | goaway value | maxPushId value =>
    have parsed := varint_encoding_reads encoded []
    simp only [List.append_nil] at parsed
    simp [checkPayload, Frame.type, FrameType.cancelPush, FrameType.goaway,
      FrameType.maxPushId, FrameType.data, FrameType.headers, FrameType.settings,
      FrameType.pushPromise, isReservedH2FrameType, exactlyOneVarint, parsed]
  | settings settings =>
    simp [checkPayload, Frame.type, FrameType.settings, FrameType.data, FrameType.headers,
      FrameType.cancelPush, isReservedH2FrameType, settings_encoding_reads encoded]
  | pushPromise push fields =>
    obtain ⟨header, encoded, rfl⟩ := encoded
    simp [checkPayload, Frame.type, FrameType.pushPromise, FrameType.data, FrameType.headers,
      FrameType.cancelPush, FrameType.settings, isReservedH2FrameType,
      varint_encoding_reads encoded]
  | unknown kind bytes =>
    obtain ⟨defined, reserved, rfl⟩ := encoded
    simp only [isDefinedFrameType] at defined
    simp_all [checkPayload, Frame.type]

/-- The full frame relation refines both framing and payload parsing. -/
theorem frame_encoding_reads {frame : Frame} {bytes : Bytes}
    (encoded : EncodesFrame frame bytes) (rest : Bytes) :
    ∃ raw, splitFrame (bytes ++ rest) = some (raw, rest) ∧
      (checkPayload raw).frame = some frame := by
  obtain ⟨typeBytes, lengthBytes, payload, typeEncoding, payloadEncoding, lengthEncoding, rfl⟩ := encoded
  refine ⟨⟨frame.type, payload⟩, ?_, payload_encoding_reads payloadEncoding⟩
  simp only [List.append_assoc, splitFrame, varint_encoding_reads typeEncoding,
    varint_encoding_reads lengthEncoding, List.length_append]
  rw [ite_eq_right (by omega), List.take_left, List.drop_left]

/-- Raw frames include malformed payloads and reserved types. Framing
does not pre-judge the payload's acceptance or required error. -/
theorem raw_frame_reads (raw : RawFrame) (typeBound : raw.type < 2 ^ 62)
    (lengthBound : raw.payload.length < 2 ^ 62) (rest : Bytes) :
    splitFrame ((Writing.integer raw.type ++ Writing.integer raw.payload.length ++ raw.payload) ++ rest) =
      some (raw, rest) := by
  have typeEncoding := Writing.integer_encoding raw.type typeBound
  have lengthEncoding := Writing.integer_encoding raw.payload.length lengthBound
  simp only [List.append_assoc, splitFrame, varint_encoding_reads typeEncoding,
    varint_encoding_reads lengthEncoding, List.length_append]
  rw [ite_eq_right (by omega), List.take_left, List.drop_left]

theorem split_frame_bounds {bytes rest : Bytes} {raw : RawFrame}
    (parsed : splitFrame bytes = some (raw, rest)) :
    raw.type < 2 ^ 62 ∧ raw.payload.length < 2 ^ 62 := by
  unfold splitFrame at parsed
  cases typeRead : decodeVarint bytes with
  | none => simp [typeRead] at parsed
  | some typeResult =>
    obtain ⟨kind, tail⟩ := typeResult
    simp only [typeRead] at parsed
    cases lengthRead : decodeVarint tail with
    | none => simp [lengthRead] at parsed
    | some lengthResult =>
      obtain ⟨length, payload⟩ := lengthResult
      simp only [lengthRead] at parsed
      split at parsed
      · cases parsed
      · cases parsed
        have kindBound := Streaming.decodeVarint_bound typeRead
        have lengthBound := Streaming.decodeVarint_bound lengthRead
        simp only [List.length_take]
        exact ⟨kindBound, lt_of_le_of_lt (Nat.min_le_left _ _) lengthBound⟩

#print axioms varint_encoding_reads
#print axioms settings_encoding_reads
#print axioms payload_encoding_reads
#print axioms frame_encoding_reads
#print axioms raw_frame_reads
#print axioms split_frame_bounds

end Http3Spec
