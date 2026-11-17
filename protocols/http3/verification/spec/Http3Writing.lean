import Http3ProtoSpec

/-!
Constructive HTTP/3 wire writing. RFC 9000 section 16 permits any fitting
integer width. The reference chooses the smallest width. Its finite header
uses the shared wire byte meaning. It refuses exactly the values without an
encoding; refusal is distinct from output backpressure.
-/

namespace Http3Spec.Writing

def widthTag (value : Nat) : Nat :=
  if value < 2 ^ 6 then 0 else if value < 2 ^ 14 then 1
  else if value < 2 ^ 30 then 2 else 3

def integer (value : Nat) : Bytes :=
  let tag := widthTag value
  protocolBytes (Wire.beBytes (2 ^ tag) (tag * 2 ^ (8 * 2 ^ tag - 2) + value))

theorem widthTag_bound (value : Nat) : widthTag value < 4 := by
  unfold widthTag
  split <;> try decide
  split <;> try decide
  split <;> decide

theorem integer_length (value : Nat) : (integer value).length = 2 ^ widthTag value := by
  simp [integer, protocolBytes]

theorem integer_fits (value : Nat) (bound : value < 2 ^ 62) :
    value < 2 ^ (8 * 2 ^ widthTag value - 2) := by
  unfold widthTag
  split <;> try assumption
  split <;> try assumption
  split <;> assumption

private theorem beValue_protocolBytes (bytes : Wire.Bytes) :
    beValue (protocolBytes bytes) = Wire.beNat bytes := by
  change Wire.beNat (semanticsBytes (protocolBytes bytes)) = Wire.beNat bytes
  rw [semantics_protocol_bytes]

/-- Every admitted value has an actual finite encoding. This derives the
encoding from the shared integer writer, rather than assuming its existence. -/
theorem integer_encoding (value : Nat) (bound : value < 2 ^ 62) :
    VarintEncoding value (integer value) := by
  have tag := widthTag_bound value
  have fits := integer_fits value bound
  refine ⟨widthTag value, tag, integer_length value, fits, ?_⟩
  rw [integer, beValue_protocolBytes, Wire.beNat_beBytes]
  apply Nat.mod_eq_of_lt
  have cases : widthTag value = 0 ∨ widthTag value = 1 ∨
      widthTag value = 2 ∨ widthTag value = 3 := by omega
  rcases cases with h | h | h | h <;> rw [h] at fits ⊢ <;> norm_num at fits ⊢ <;> omega

/-- Minimal width is needed for exact frame refusal: a wider chosen integer
must not make a representable payload appear too long. -/
theorem integer_shortest {value : Nat} {bytes : Bytes} (encoded : VarintEncoding value bytes) :
    (integer value).length ≤ bytes.length := by
  obtain ⟨tag, tagBound, length, fits, _⟩ := encoded
  rw [integer_length, length]
  unfold widthTag
  have cases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at fits ⊢
  all_goals repeat' split
  all_goals norm_num at *

def writeInteger (value : Nat) : Option Bytes :=
  if value < 2 ^ 62 then some (integer value) else none

theorem writeInteger_sound {value : Nat} {bytes : Bytes}
    (written : writeInteger value = some bytes) : VarintEncoding value bytes := by
  unfold writeInteger at written
  split at written
  · cases written
    exact integer_encoding _ (by assumption)
  · cases written

theorem writeInteger_complete {value : Nat} {bytes : Bytes} (encoded : VarintEncoding value bytes) :
    writeInteger value = some (integer value) := by
  exact ite_eq_left (varintEncoding_bound encoded)

theorem writeInteger_refuses (value : Nat) :
    writeInteger value = none ↔ ¬∃ bytes, VarintEncoding value bytes := by
  constructor
  · intro refused ⟨bytes, encoded⟩
    rw [writeInteger_complete encoded] at refused
    cases refused
  · intro impossible
    unfold writeInteger
    split
    · exact False.elim (impossible ⟨integer value, integer_encoding _ (by assumption)⟩)
    · rfl

/-- RFC 9114 section 7.2.4: the whole-output meaning of SETTINGS writing.
The runtime iterates the caller's admitted setting span. It need not copy this
mathematical result before emitting pairs. -/
def writeSettings : List Setting → Option Bytes
  | [] => some []
  | setting :: rest => do
    let identifier ← writeInteger setting.id
    let value ← writeInteger setting.value
    let tail ← writeSettings rest
    pure (identifier ++ value ++ tail)

theorem writeSettings_sound {settings : List Setting} {bytes : Bytes}
    (written : writeSettings settings = some bytes) : SettingsEncoding settings bytes := by
  induction settings generalizing bytes with
  | nil => cases written; exact .nil
  | cons setting rest ih =>
    cases hn : writeInteger setting.id with
    | none => simp [writeSettings, hn] at written
    | some identifier =>
      cases hv : writeInteger setting.value with
      | none => simp [writeSettings, hn, hv] at written
      | some value =>
        cases ht : writeSettings rest with
        | none => simp [writeSettings, hn, hv, ht] at written
        | some tail =>
          simp only [writeSettings, hn, hv, ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at written
          subst bytes
          exact .cons (writeInteger_sound hn) (writeInteger_sound hv) (ih ht)

theorem writeSettings_complete {settings : List Setting} {bytes : Bytes}
    (encoded : SettingsEncoding settings bytes) :
    ∃ actual, writeSettings settings = some actual ∧ actual.length ≤ bytes.length := by
  induction encoded with
  | nil => exact ⟨[], rfl, Nat.le_refl _⟩
  | @cons setting rest identifier value tail hn hv _ ih =>
    obtain ⟨actual, written, small⟩ := ih
    refine ⟨integer setting.id ++ integer setting.value ++ actual, ?_, ?_⟩
    · simp only [writeSettings, writeInteger_complete hn, writeInteger_complete hv,
        written, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · have ns := integer_shortest hn
      have vs := integer_shortest hv
      simp only [List.length_append]
      omega

/-- Payload bytes are a mathematical view over the admitted source spans.
Integer fields use the constructive finite writer. Undefined types retain
their payload exactly; reserved HTTP/2 and defined types cannot be disguised
as an unknown frame (RFC 9114 sections 7.2.8 and 9). -/
def writePayload : Frame → Option Bytes
  | .data bytes | .headers bytes => some bytes
  | .cancelPush value | .goaway value | .maxPushId value => writeInteger value
  | .settings settings => writeSettings settings
  | .pushPromise push fields => (writeInteger push).map (fun header => header ++ fields)
  | .unknown kind bytes =>
    if isDefinedFrameType kind = false ∧ isReservedH2FrameType kind = false then some bytes else none

theorem writePayload_sound {frame : Frame} {bytes : Bytes}
    (written : writePayload frame = some bytes) : PayloadEncoding frame bytes := by
  cases frame with
  | data source | headers source => cases written; rfl
  | cancelPush value | goaway value | maxPushId value => exact writeInteger_sound written
  | settings settings => exact writeSettings_sound written
  | pushPromise push fields =>
    cases h : writeInteger push with
    | none => simp [writePayload, h] at written
    | some header =>
      simp only [writePayload, h, Option.map_some, Option.some.injEq] at written
      exact ⟨header, writeInteger_sound h, written.symm⟩
  | unknown kind source =>
    change (if isDefinedFrameType kind = false ∧ isReservedH2FrameType kind = false
      then some source else none) = some bytes at written
    split at written
    · rename_i allowed
      cases written
      exact ⟨allowed.1, allowed.2, rfl⟩
    · cases written

/-- Every encodable payload has a canonical output no longer than any other
permitted encoding. This prevents a false refusal at the outer length field. -/
theorem writePayload_complete {frame : Frame} {bytes : Bytes}
    (encoded : PayloadEncoding frame bytes) :
    ∃ actual, writePayload frame = some actual ∧ actual.length ≤ bytes.length := by
  cases frame with
  | data source | headers source =>
    exact ⟨source, rfl, by cases encoded; exact Nat.le_refl _⟩
  | cancelPush value | goaway value | maxPushId value =>
    exact ⟨integer value, writeInteger_complete encoded, integer_shortest encoded⟩
  | settings settings => exact writeSettings_complete encoded
  | pushPromise push fields =>
    obtain ⟨header, encoded, rfl⟩ := encoded
    refine ⟨integer push ++ fields, ?_, ?_⟩
    · simp only [writePayload, writeInteger_complete encoded, Option.map_some]
    · have small := integer_shortest encoded
      simp only [List.length_append]
      omega
  | unknown kind source =>
    obtain ⟨defined, reserved, rfl⟩ := encoded
    exact ⟨bytes, by simp only [writePayload, defined, reserved, and_self, ite_true], Nat.le_refl _⟩

/-- RFC 9114 section 7.1: exact frame writing, including representability
of the actual canonical payload length. Contextual sender rules remain with
the engine; for example, wire encoding alone does not permit duplicate SETTINGS. -/
def writeFrame (frame : Frame) : Option Bytes := do
  let kind ← writeInteger frame.type
  let payload ← writePayload frame
  let length ← writeInteger payload.length
  pure (kind ++ length ++ payload)

theorem writeFrame_sound {frame : Frame} {bytes : Bytes}
    (written : writeFrame frame = some bytes) : EncodesFrame frame bytes := by
  cases ht : writeInteger frame.type with
  | none => simp [writeFrame, ht] at written
  | some kind =>
    cases hp : writePayload frame with
    | none => simp [writeFrame, ht, hp] at written
    | some payload =>
      cases hl : writeInteger payload.length with
      | none => simp [writeFrame, ht, hp, hl] at written
      | some length =>
        simp only [writeFrame, ht, hp, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at written
        exact ⟨kind, length, payload, writeInteger_sound ht, writePayload_sound hp,
          writeInteger_sound hl, written.symm⟩

theorem writeFrame_complete {frame : Frame} {bytes : Bytes} (encoded : EncodesFrame frame bytes) :
    ∃ actual, writeFrame frame = some actual := by
  obtain ⟨kind, length, payload, ht, hp, hl, _⟩ := encoded
  obtain ⟨actual, wrote, small⟩ := writePayload_complete hp
  have bound : actual.length < 2 ^ 62 := Nat.lt_of_le_of_lt small (varintEncoding_bound hl)
  refine ⟨integer frame.type ++ integer actual.length ++ actual, ?_⟩
  have lengthWritten : writeInteger actual.length = some (integer actual.length) := ite_eq_left bound
  simp only [writeFrame, writeInteger_complete ht, wrote, lengthWritten,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem writeFrame_refuses (frame : Frame) :
    writeFrame frame = none ↔ ¬∃ bytes, EncodesFrame frame bytes := by
  constructor
  · intro refused ⟨bytes, encoded⟩
    obtain ⟨actual, written⟩ := writeFrame_complete encoded
    rw [refused] at written
    cases written
  · intro impossible
    cases written : writeFrame frame with
    | none => rfl
    | some bytes => exact False.elim (impossible ⟨bytes, writeFrame_sound written⟩)

def writeUniHeader : UniHeader → Option Bytes
  | .control => writeInteger StreamType.control
  | .push value => (writeInteger value).map (fun bytes => [0x01] ++ bytes)
  | .qpack encoder => writeInteger (if encoder then StreamType.qpackEncoder else StreamType.qpackDecoder)
  | .reserved kind => if isGrease kind = true then writeInteger kind else none
  | .unknown kind =>
    if kind ≠ StreamType.control ∧ kind ≠ StreamType.push ∧
        kind ≠ StreamType.qpackEncoder ∧ kind ≠ StreamType.qpackDecoder then
      writeInteger kind else none

theorem writeUniHeader_sound {header : UniHeader} {bytes : Bytes}
    (written : writeUniHeader header = some bytes) : EncodesUniHeader header bytes := by
  cases header with
  | control => exact writeInteger_sound written
  | push value =>
    cases h : writeInteger value with
    | none => simp [writeUniHeader, h] at written
    | some payload =>
      simp only [writeUniHeader, h, Option.map_some, Option.some.injEq] at written
      exact ⟨[1], payload, integer_encoding 1 (by decide), writeInteger_sound h, written.symm⟩
  | qpack encoder =>
    cases encoder <;> exact writeInteger_sound written
  | reserved kind =>
    change (if isGrease kind = true then writeInteger kind else none) = some bytes at written
    split at written
    · exact ⟨by assumption, writeInteger_sound written⟩
    · cases written
  | unknown kind =>
    change (if kind ≠ StreamType.control ∧ kind ≠ StreamType.push ∧
        kind ≠ StreamType.qpackEncoder ∧ kind ≠ StreamType.qpackDecoder then
      writeInteger kind else none) = some bytes at written
    split at written
    · rename_i valid
      exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2, writeInteger_sound written⟩
    · cases written

theorem writeUniHeader_complete {header : UniHeader} {bytes : Bytes}
    (encoded : EncodesUniHeader header bytes) : ∃ actual, writeUniHeader header = some actual := by
  cases header with
  | control => exact ⟨_, writeInteger_complete encoded⟩
  | push value =>
    obtain ⟨_, _, _, valueEncoding, _⟩ := encoded
    exact ⟨[1] ++ integer value, by simp only [writeUniHeader, writeInteger_complete valueEncoding,
      Option.map_some]⟩
  | qpack encoder =>
    cases encoder <;> exact ⟨_, writeInteger_complete encoded⟩
  | reserved kind =>
    exact ⟨integer kind, by
      simp only [writeUniHeader, encoded.1, ite_true, writeInteger_complete encoded.2]⟩
  | unknown kind =>
    obtain ⟨a, b, c, d, encoded⟩ := encoded
    exact ⟨integer kind, by
      change (if kind ≠ StreamType.control ∧ kind ≠ StreamType.push ∧
          kind ≠ StreamType.qpackEncoder ∧ kind ≠ StreamType.qpackDecoder then
        writeInteger kind else none) = some (integer kind)
      rw [ite_eq_left ⟨a, b, c, d⟩]
      exact writeInteger_complete encoded⟩

theorem writeUniHeader_refuses (header : UniHeader) :
    writeUniHeader header = none ↔ ¬∃ bytes, EncodesUniHeader header bytes := by
  constructor
  · intro refused ⟨bytes, encoded⟩
    obtain ⟨actual, written⟩ := writeUniHeader_complete encoded
    rw [refused] at written
    cases written
  · intro impossible
    cases written : writeUniHeader header with
    | none => rfl
    | some bytes => exact False.elim (impossible ⟨bytes, writeUniHeader_sound written⟩)

/-- A concrete witness for every whole-input codec obligation. These byte
lists are mathematical views. The runtime writer retains source spans and
finite encoding cursors and proves its incremental output has this meaning. -/
def referenceCodec : Interface.Codec where
  readVarint := decodeVarint
  splitFrame := splitFrame
  checkPayload := checkPayload
  writeFrame := writeFrame
  writeUniHeader := writeUniHeader

theorem referenceCodec_meets : Interface.CodecObligations referenceCodec where
  readVarint := fun _ => rfl
  splitFrame := fun _ => rfl
  checkPayload := fun _ => rfl
  writeFrameSound := fun _ _ => writeFrame_sound
  writeFrameComplete := fun _ ⟨_, encoded⟩ => writeFrame_complete encoded
  writeUniHeaderSound := fun _ _ => writeUniHeader_sound
  writeUniHeaderComplete := fun _ ⟨_, encoded⟩ => writeUniHeader_complete encoded

/-- Incremental writing reuses the shared QPACK byte-cursor contract. The
`remaining` field is a mathematical view of source spans, encoding choices,
and offsets. It is not an allocation of all remaining wire bytes. Start returns
none only for an unencodable input. Physical admission and occupied output
slots are separate engine/service outcomes; neither permits codec refusal. -/
structure StreamWriter (σ : Type) extends Qpack.Streaming.Writer σ where
  startFrame : Frame → Option σ
  startUniHeader : UniHeader → Option σ

structure StreamWriterObligations {σ : Type} (writer : StreamWriter σ) : Prop where
  emit : Qpack.Streaming.WriterObligations writer.toWriter
  frameSound : ∀ frame state, writer.startFrame frame = some state →
    EncodesFrame frame (writer.remaining state)
  frameComplete : ∀ frame, (∃ bytes, EncodesFrame frame bytes) →
    ∃ state, writer.startFrame frame = some state
  headerSound : ∀ header state, writer.startUniHeader header = some state →
    EncodesUniHeader header (writer.remaining state)
  headerComplete : ∀ header, (∃ bytes, EncodesUniHeader header bytes) →
    ∃ state, writer.startUniHeader header = some state

def referenceStreamWriter : StreamWriter Bytes where
  toWriter := Qpack.Streaming.referenceWriter
  startFrame := writeFrame
  startUniHeader := writeUniHeader

theorem referenceStreamWriter_meets : StreamWriterObligations referenceStreamWriter where
  emit := Qpack.Streaming.referenceWriter_meets
  frameSound := fun _ _ => writeFrame_sound
  frameComplete := fun _ ⟨_, encoded⟩ => writeFrame_complete encoded
  headerSound := fun _ _ => writeUniHeader_sound
  headerComplete := fun _ ⟨_, encoded⟩ => writeUniHeader_complete encoded

/-- Every admitted frame retains an exact encoding under every output
schedule. The consumed source need not be held in an output queue: its prefix
appears only in this ghost observation of the actual calls. -/
theorem stream_frame_conserves {σ : Type} {writer : StreamWriter σ}
    (correct : StreamWriterObligations writer) {frame : Frame} {state : σ}
    (started : writer.startFrame frame = some state) (rooms : List Nat) :
    EncodesFrame frame ((writer.toWriter.run state rooms).1 ++
      writer.remaining (writer.toWriter.run state rooms).2) := by
  rw [Qpack.Streaming.Writer.run_conserves correct.emit state rooms]
  exact correct.frameSound frame state started

theorem stream_frame_complete {σ : Type} {writer : StreamWriter σ}
    (correct : StreamWriterObligations writer) {frame : Frame} {state : σ}
    (started : writer.startFrame frame = some state) (rooms : List Nat)
    (finished : writer.remaining (writer.toWriter.run state rooms).2 = []) :
    EncodesFrame frame (writer.toWriter.run state rooms).1 := by
  have exactBytes := stream_frame_conserves correct started rooms
  simpa only [finished, List.append_nil] using exactBytes

theorem stream_header_complete {σ : Type} {writer : StreamWriter σ}
    (correct : StreamWriterObligations writer) {header : UniHeader} {state : σ}
    (started : writer.startUniHeader header = some state) (rooms : List Nat)
    (finished : writer.remaining (writer.toWriter.run state rooms).2 = []) :
    EncodesUniHeader header (writer.toWriter.run state rooms).1 := by
  have same := Qpack.Streaming.Writer.run_conserves correct.emit state rooms
  rw [finished, List.append_nil] at same
  rw [same]
  exact correct.headerSound header state started

example : referenceStreamWriter.startFrame (.data [1, 2, 3]) = some [0, 3, 1, 2, 3] ∧
    referenceStreamWriter.toWriter.run [0, 3, 1, 2, 3] [0, 1, 2, 0, 1, 1] =
      ([0, 3, 1, 2, 3], []) := by decide +kernel

example : referenceStreamWriter.startFrame (.goaway (2 ^ 62)) = none ∧
    (referenceStreamWriter.toWriter.run [0, 3, 1, 2, 3] [0, 1]).2 ≠ [] := by decide +kernel

example : writeFrame (.data [1, 2, 3]) = some [0, 3, 1, 2, 3] ∧
    writeFrame (.settings [⟨1, 220⟩, ⟨7, 1⟩]) = some [4, 5, 1, 0x40, 220, 7, 1] ∧
    writeFrame (.goaway (2 ^ 62)) = none ∧
    writeFrame (.unknown 2 []) = none ∧
    writeFrame (.unknown 0 []) = none := by decide +kernel

example : writeUniHeader .control = some [0] ∧
    writeUniHeader (.push 37) = some [1, 37] ∧
    writeUniHeader (.qpack true) = some [2] ∧
    writeUniHeader (.qpack false) = some [3] ∧
    writeUniHeader (.reserved 0x21) = some [0x21] ∧
    writeUniHeader (.reserved 0x22) = none ∧
    writeUniHeader (.unknown 0) = none ∧
    writeUniHeader (.push (2 ^ 62)) = none := by decide +kernel

example : writeInteger 37 = some [0x25] ∧
    writeInteger 15293 = some [0x7b, 0xbd] ∧
    writeInteger 494878333 = some [0x9d, 0x7f, 0x3e, 0x7d] ∧
    writeInteger 151288809941952652 = some [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] := by
  decide +kernel

example : writeInteger (2 ^ 62 - 1) = some [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] ∧
    writeInteger (2 ^ 62) = none := by decide +kernel

example : ¬VarintEncoding 64 [0x40] := by
  intro ⟨tag, bound, length, fits, _⟩
  have cases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at *

#print axioms integer_encoding
#print axioms integer_shortest
#print axioms writeInteger_refuses
#print axioms writeSettings_sound
#print axioms writePayload_complete
#print axioms writeFrame_refuses
#print axioms writeUniHeader_refuses
#print axioms referenceCodec_meets
#print axioms referenceStreamWriter_meets
#print axioms stream_frame_complete
#print axioms stream_header_complete

end Http3Spec.Writing
