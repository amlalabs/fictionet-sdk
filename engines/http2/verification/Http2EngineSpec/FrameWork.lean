import Http2EngineSpec
import Http2EngineSpec.SenderWork

namespace Http2Spec.Interface.FrameWork

/-- Every continuation produced by the writer corresponds to one fragment. -/
theorem continuations_length (id : Nat) (chunks : List Bytes) :
    (continuations id chunks).length = chunks.length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
    cases rest with
    | nil => rfl
    | cons next tail => simpa only [continuations, List.length_cons] using congrArg Nat.succ ih

theorem nonempty_chunks_bound (chunks : List Bytes)
    (nonempty : ∀ chunk ∈ chunks, chunk ≠ []) :
    chunks.length ≤ chunks.flatten.length := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
    have positive : 0 < chunk.length := by
      have present := nonempty chunk (by simp)
      cases chunk <;> simp_all
    have tail := ih (fun next member => nonempty next (by simp [member]))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- The actual writer relation permits at most one framing event per block
    octet, plus its mandatory HEADERS or PUSH_PROMISE. Empty blocks still
    have one initial frame; an empty-CONTINUATION flood is not a writer step. -/
theorem block_frames_bound (transmission : Transmission) (block : Bytes) (frames : List Frame)
    (written : BlockFrames transmission block frames) : frames.length ≤ block.length + 1 := by
  cases transmission with
  | closeTransport => exact False.elim written
  | frame _ => exact False.elim written
  | headers id last fields =>
    obtain ⟨first, rest, padding, priority, same, _, _, nonempty, rfl⟩ := written
    have count := nonempty_chunks_bound rest nonempty
    simp only [List.length_cons, continuations_length, same, List.length_append]
    omega

  | pushPromise id promised fields =>
    obtain ⟨first, rest, padding, same, _, nonempty, rfl⟩ := written
    have count := nonempty_chunks_bound rest nonempty
    simp only [List.length_cons, continuations_length, same, List.length_append]
    omega

/-- A received SETTINGS payload contributes one entry for each complete six
    octets. Truncated trailing bytes create no extra processing events. -/
theorem settings_count_bound (payload : Bytes) :
    6 * (Http2.decodeSettings payload).length ≤ payload.length := by
  induction payload using Http2.decodeSettings.induct <;>
    simp_all [Http2.decodeSettings]; omega

theorem encode_length (frame : Frame) :
    (Http2.encode frame).length = 9 + frame.payload.length := by
  simp [Http2.encode, Http2.encodeHeader, Http2.beBytes, Wire.length_beBytes]
  omega

theorem encoded_frames_bound (frames : List Frame) (maximum : Nat)
    (valid : ∀ frame ∈ frames, frame.header.sendValid maximum = true) :
    (frames.flatMap Http2.encode).length ≤ (maximum + 9) * frames.length := by
  induction frames with
  | nil => simp
  | cons frame frames ih =>
    have header := valid frame (by simp)
    simp only [Http2.FrameHeader.sendValid, Bool.and_eq_true, decide_eq_true_eq] at header
    have size : frame.payload.length ≤ maximum := header.1.2
    have tail := ih (fun next member => valid next (by simp [member]))
    simp only [List.flatMap_cons, List.length_append, encode_length, List.length_cons,
      Nat.mul_succ]
    omega

/-- Bounds the actual serialized framing result, including every nine-octet
    header and all permitted first-frame padding and priority metadata. -/
theorem block_wire_bound (transmission : Transmission) (block : Bytes) (frames : List Frame)
    (maximum : Nat) (written : BlockFrames transmission block frames)
    (valid : ∀ frame ∈ frames, frame.header.sendValid maximum = true) :
    (frames.flatMap Http2.encode).length ≤ (maximum + 9) * (block.length + 1) :=
  (encoded_frames_bound frames maximum valid).trans
    (Nat.mul_le_mul_left _ (block_frames_bound transmission block frames written))

theorem sender_input_bound (inputs : List Hpack.Input) (fields : List Field)
    (same : inputs.map (·.field) = fields) :
    inputs.length ≤ fieldBytes fields ∧ Hpack.Sender.inputOctets inputs ≤ fieldBytes fields := by
  subst fields
  induction inputs with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons input inputs ih =>
    simp only [fieldBytes, List.map_cons, List.sum_cons, List.length_cons,
      Hpack.Sender.inputOctets, Hpack.Sender.fieldOctets] at ih ⊢
    omega

/-- A field-section transmission has no padding, continuation, size-update
    or integer-encoding amplification beyond its offered fields and the
    negotiated frame and compression capacities. -/
theorem field_transmission_bound (state : State) (ctx next : Hpack.Ctx)
    (transmission : Transmission) (bytes : Bytes) (limit : Nat)
    (fieldSection : match transmission with | .headers .. | .pushPromise .. => True | _ => False)
    (bounded : Hpack.Memory.Bounded limit ctx)
    (written : TransmissionOctets state ctx transmission bytes next) :
    bytes.length ≤ (state.engine.peerSettings.maxFrameSize + 9) *
      (Hpack.Sender.instructionLimit limit * (transmissionBytes transmission + 2) +
        8 * transmissionBytes transmission + 1) := by
  cases transmission with
  | frame _ => cases fieldSection
  | closeTransport => cases fieldSection
  | headers _ _ fields | pushPromise _ _ fields =>
    obtain ⟨inputs, block, frames, ⟨same, encoded⟩, framing, valid, rfl⟩ := written
    have fieldsBound := sender_input_bound inputs fields same
    have compressed := encoded.length_bound bounded
    have framed := block_wire_bound _ block frames _ framing valid
    have count := Nat.mul_le_mul_left (Hpack.Sender.instructionLimit limit)
      (Nat.add_le_add_right fieldsBound.1 2)
    have octets := Nat.mul_le_mul_left 8 fieldsBound.2
    apply framed.trans
    apply Nat.mul_le_mul_left
    change block.length + 1 ≤ Hpack.Sender.instructionLimit limit * (fieldBytes fields + 2) +
      8 * fieldBytes fields + 1
    omega

#print axioms continuations_length
#print axioms block_frames_bound
#print axioms settings_count_bound
#print axioms block_wire_bound
#print axioms field_transmission_bound

end Http2Spec.Interface.FrameWork
