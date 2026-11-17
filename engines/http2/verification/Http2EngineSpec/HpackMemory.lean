import Http2EngineSpec
import Http2EngineSpec.HpackTableMemory

namespace Http2Spec.Interface.HpackMemory

/-- Only HEADER_TABLE_SIZE changes HPACK allocation. The other settings
    affect other resources (RFC 9113 section 6.5.2). -/
def SettingsWithin (limit : Nat) (entries : List Http2Spec.Setting) : Prop :=
  ∀ entry ∈ entries, match entry with
    | .headerTableSize size => size ≤ limit
    | _ => True

theorem applyTableSizes_bounded {limit : Nat} {ctx : Hpack.Ctx}
    (entries : List Http2Spec.Setting) (bounded : Hpack.Memory.Bounded limit ctx)
    (within : SettingsWithin limit entries) :
    Hpack.Memory.Bounded limit (Layers.applyTableSizes ctx entries) := by
  unfold Layers.applyTableSizes
  induction entries generalizing ctx with
  | nil => exact bounded
  | cons entry entries ih =>
    simp only [List.foldl_cons]
    apply ih
    · cases entry <;> first
        | exact bounded
        | exact Hpack.Memory.setLimit_bounded bounded _ (within (.headerTableSize _) (by simp))
    · intro entry member
      exact within entry (by simp [member])

def NoticeWithin (limit : Nat) (notice : Notice) : Prop :=
  match notice.event with
  | .decoderSettings entries | .encoderSettings entries => SettingsWithin limit entries
  | _ => True

theorem decoderAfter_bounded {limit : Nat} {ctx : Hpack.Ctx} (notice : Notice)
    (bounded : Hpack.Memory.Bounded limit ctx) (within : NoticeWithin limit notice) :
    Hpack.Memory.Bounded limit (Layers.decoderAfter ctx notice) := by
  unfold Layers.decoderAfter
  cases event : notice.event <;> first
    | exact bounded
    | exact applyTableSizes_bounded _ bounded (by simpa [NoticeWithin, event] using within)

theorem encoderAfter_bounded {limit cap : Nat} {ctx : Hpack.Ctx} (notice : Notice)
    (bounded : Hpack.Memory.Bounded limit ctx) (within : cap ≤ limit) :
    Hpack.Memory.Bounded limit (Layers.encoderAfter cap ctx notice) := by
  unfold Layers.encoderAfter
  cases notice.event <;> try exact bounded
  rename_i entries
  induction entries generalizing ctx with
  | nil => exact bounded
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    apply ih
    cases entry <;> first
      | exact bounded
      | exact Hpack.Memory.setLimit_bounded bounded _ (Nat.le_trans (Nat.min_le_left _ _) within)

theorem decoderNotices_bounded {limit : Nat} {ctx : Hpack.Ctx} (notices : List Notice)
    (bounded : Hpack.Memory.Bounded limit ctx)
    (within : ∀ notice ∈ notices, NoticeWithin limit notice) :
    Hpack.Memory.Bounded limit (notices.foldl Layers.decoderAfter ctx) := by
  induction notices generalizing ctx with
  | nil => exact bounded
  | cons notice rest ih =>
    exact ih (decoderAfter_bounded notice bounded (within notice (by simp)))
      (fun note member => within note (by simp [member]))

theorem encoderNotices_bounded {limit cap : Nat} {ctx : Hpack.Ctx} (notices : List Notice)
    (bounded : Hpack.Memory.Bounded limit ctx) (within : cap ≤ limit) :
    Hpack.Memory.Bounded limit (notices.foldl (Layers.encoderAfter cap) ctx) := by
  induction notices generalizing ctx with
  | nil => exact bounded
  | cons notice rest ih =>
    exact ih (encoderAfter_bounded notice bounded within)

/-- Polling and draining never invent encoder table state: ordinary frames
    preserve it and field sections perform the HPACK encoding relation. -/
theorem pending_encoder_bounded {limit : Nat} {ctx next : Hpack.Ctx} {state : State}
    {out : Outgoing} (bounded : Hpack.Memory.Bounded limit ctx)
    (pending : Pending state ctx out next) : Hpack.Memory.Bounded limit next := by
  cases queue : state.wire with
  | nil =>
    simp only [Pending, queue] at pending
    rw [pending.2]
    exact bounded
  | cons transmission rest =>
    cases transmission <;> simp only [Pending, queue, TransmissionOctets] at pending
    case frame =>
      obtain ⟨_, _, _, rfl⟩ := pending
      exact bounded
    case closeTransport =>
      rw [pending.2]
      exact bounded
    all_goals
      obtain ⟨_, _, fields, _, _, encoded, _⟩ := pending
      exact Hpack.Memory.encoder_bounded bounded encoded.2.allowed

#print axioms pending_encoder_bounded

/-- The operational codec obligations preserve HPACK allocation through one
    step once the SETTINGS instructions emitted by that step fit their wire
    words. The caller supplies instruction validity, not a context bound. -/
theorem step_contexts_bounded {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (input : Input) (limit : Nat)
    (reachable : engine.Reachable cfg state)
    (decoder : Hpack.Memory.Bounded limit (engine.decoder state))
    (encoder : Hpack.Memory.Bounded cfg.encoderLimit (engine.encoder state))
    (within : ∀ note ∈ newNotices (engine.view state)
      (engine.view (engine.step state input).2) input, NoticeWithin limit note) :
    Hpack.Memory.Bounded limit (engine.decoder (engine.step state input).2) ∧
      Hpack.Memory.Bounded cfg.encoderLimit (engine.encoder (engine.step state input).2) := by
  constructor
  · cases input with
    | receive frame decoded =>
      obtain ⟨ctx, effect, result⟩ := obligations.decoderReceive cfg state frame decoded reachable
      rw [result]
      apply decoderNotices_bounded _ _ within
      rcases effect with rfl | ⟨fields, decoded⟩
      · exact decoder
      · exact Hpack.Memory.decodes_bounded decoder decoded
    | _ =>
      rw [obligations.decoder cfg state _ reachable (by intro f d impossible; cases impossible)]
      exact decoderNotices_bounded _ decoder within
  · by_cases draining : input = .drainWire
    · subst input
      exact pending_encoder_bounded encoder (obligations.poll cfg state reachable)
    · rw [obligations.encoder cfg state input reachable draining]
      exact encoderNotices_bounded _ encoder (Nat.le_refl _)

/-- The largest value of a SETTINGS word, not a new implementation cap
    (RFC 9113 sections 6.5.1 and 6.5.2). -/
def tableLimit : Nat := 2^32 - 1

theorem encoderInitial_bounded (cap : Nat) : Hpack.Memory.Bounded cap (Layers.encoderInitial cap) := by
  have fits := Nat.min_le_left cap Http2.defaultHeaderTableSize
  simp only [Layers.encoderInitial, Hpack.Memory.Bounded, Hpack.Ctx.initial, Hpack.tableSize,
    List.map_nil, List.sum_nil, Nat.zero_le, true_and]
  refine ⟨fits, fits, ?_⟩
  intro size member
  split at member
  · have same : min cap Http2.defaultHeaderTableSize = size := by simpa using member
    exact same ▸ fits
  · cases member

/-- The live decoder's delivery is charged before its field list is passed
    to the engine. Include per-field descriptors in the same block budget. -/
theorem read_field_bytes_bounded {limits : Hpack.Limits} {ctx next : Hpack.Ctx}
    {s : State} {h : Http2.FrameHeader} {frame : Frame} {fields : List Field}
    (read : FrameInput limits ctx s h (.ok frame) (.receive frame (some fields)) next) :
    fieldBytes fields ≤ s.blockLimit := by
  rcases read with ⟨_, impossible, _⟩ | ⟨decoded, same, _, fits⟩
  · cases impossible
  · cases same
    exact fits fields rfl

theorem start_contexts_bounded {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (started : engine.start cfg = some state) :
    Hpack.Memory.Bounded tableLimit (engine.decoder state) ∧
      Hpack.Memory.Bounded cfg.encoderLimit (engine.encoder state) := by
  obtain ⟨decoder, encoder⟩ := obligations.contexts cfg state started
  rw [decoder, encoder]
  exact ⟨by norm_num [Hpack.Memory.Bounded, Hpack.Ctx.initial, Hpack.tableSize,
    tableLimit, Http2.defaultHeaderTableSize], encoderInitial_bounded _⟩

#print axioms step_contexts_bounded
#print axioms start_contexts_bounded

end Http2Spec.Interface.HpackMemory
