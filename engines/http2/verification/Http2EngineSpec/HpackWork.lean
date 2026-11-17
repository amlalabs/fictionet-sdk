import Http2EngineSpec.HpackTraversalWork
import Http2EngineSpec.ContextMemory
import Http2EngineSpec.Memory


namespace Http2Spec.Interface.HpackMemory

/-- No context-size premise is imposed on an adversarial engine input: the
    existing reachable-context theorem supplies both compression bounds.
    Parsing/Huffman codec execution has its separate codec work obligation;
    this theorem covers instruction interpretation and table churn. -/
theorem reachable_hpack_work {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) (policy : Hpack.IntPolicy)
    (reps : List Hpack.Rep) (bytes : Bytes) (wire : Hpack.BlockWire policy reps bytes) :
    (Hpack.Work.runWork (engine.decoder state) reps).1 = Hpack.run (engine.decoder state) reps ∧
    (Hpack.Work.runWork (engine.decoder state) reps).2 ≤
      (Hpack.Work.perInstruction tableLimit + 2) * (8 * bytes.length) + 1 ∧
    (Hpack.Work.runWork (engine.encoder state) reps).1 = Hpack.run (engine.encoder state) reps ∧
    (Hpack.Work.runWork (engine.encoder state) reps).2 ≤
      (Hpack.Work.perInstruction tableLimit + 2) * (8 * bytes.length) + 1 := by
  obtain ⟨decoder, encoder⟩ := reachable_contexts_bounded engine obligations cfg state reachable
  have cap : cfg.encoderLimit ≤ tableLimit := Nat.min_le_right _ _
  have encoderWord : Hpack.Memory.Bounded tableLimit (engine.encoder state) :=
    ⟨encoder.1, encoder.2.1.trans cap, encoder.2.2.1.trans cap,
      fun size member => (encoder.2.2.2 size member).trans cap⟩
  exact ⟨Hpack.Work.runWork_result _ _, Hpack.Work.wire_work_bound decoder wire,
    Hpack.Work.runWork_result _ _, Hpack.Work.wire_work_bound encoderWord wire⟩

theorem fragment_lengths (frames : List Frame) :
    (frames.flatMap Layers.fragmentBytes).length = (frames.map fragmentSize).sum := by
  induction frames with
  | nil => rfl
  | cons frame frames ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
    have same : (Layers.fragmentBytes frame).length = fragmentSize frame := by
      cases frame <;> rfl
    rw [same]

/-- Completing a field block visits the configured saved fragments and this
    frame's fragment. Earlier fragments are not charged to an unbounded
    connection history or repeatedly decompressed at intermediate frames. -/
theorem block_bytes_bound {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state) (frame : Frame) :
    (Layers.blockBytes (engine.view state) frame).length ≤
      cfg.fieldBlockLimit + fragmentSize frame := by
  have stored := (Http2Spec.Interface.Memory.memory_bound engine obligations cfg state reachable).2.2.2
  cases frame <;>
    simp only [Layers.blockBytes, Layers.fragmentBytes, fragmentSize, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_nil, fragment_lengths]
  all_goals omega

/-- The real completed-block boundary has a work bound in configuration and
    the newly received fragment. Reachability supplies the context and saved
    block bounds; neither is a premise delegated to the caller. -/
theorem decoder_report_work {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state)
    (frame : Frame) (fields : List Field) (final : Hpack.Ctx)
    (live : (engine.view state).engine.failure.isSome = false)
    (openTransport : (engine.view state).engine.transportClosed = false)
    (complete : Layers.completesBlock frame = true)
    (reported : Layers.DecoderReports cfg.hpack (engine.decoder state) (engine.view state)
      frame (some fields) final) :
    ∃ reps decoded mid,
      Hpack.BlockWire cfg.hpack.policy reps (Layers.blockBytes (engine.view state) frame) ∧
      (Hpack.Work.runWork (engine.decoder state) reps).1 = some (decoded, mid) ∧
      decoded.map (·.field) = fields ∧ final = mid.endBlock ∧
      (Hpack.Work.runWork (engine.decoder state) reps).2 ≤
        (Hpack.Work.perInstruction tableLimit + 2) *
          (8 * (cfg.fieldBlockLimit + fragmentSize frame)) + 1 := by
  simp only [Layers.DecoderReports, live, openTransport, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, complete] at reported
  obtain ⟨decoded, decodedAs, same⟩ := reported
  have bounded := (reachable_contexts_bounded engine obligations cfg state reachable).1
  obtain ⟨reps, mid, wire, result, finalAs, work⟩ := Hpack.Work.decodes_work_bound bounded decodedAs
  have bytes := block_bytes_bound engine obligations cfg state reachable frame
  have scaled := Nat.mul_le_mul_left (Hpack.Work.perInstruction tableLimit + 2)
    (Nat.mul_le_mul_left 8 bytes)
  exact ⟨reps, decoded, mid, wire, result, same, finalAs,
    Nat.le_trans work (Nat.add_le_add_right scaled 1)⟩

#print axioms reachable_hpack_work
#print axioms block_bytes_bound
#print axioms decoder_report_work

end Http2Spec.Interface.HpackMemory
