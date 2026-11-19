import Http3EngineSpec
import Http3EngineSpec.SatisfiableCodec

/-!
QPACK feedback is interpreted by the same state rules on both sides of
the engine boundary. In particular a cancellation releases references but
does not acknowledge a section. RFC 9204 sections 2.1.4, 2.2.2 and 4.4.
-/

namespace Http3Engine.Refinement

def encoderView (settings : Settings) (state : QpackState) : Qpack.EncoderState :=
  { maxTableCapacity := settings.table, blockedStreams := settings.blocked,
    table := tableView state.encoding, knownReceived := state.knownReceived,
    outstanding := state.outstanding }

/-- With no dynamic-table capacity advertised, even a zero capacity update
is a forbidden encoder instruction (RFC 9204 section 3.2.3). Previously the
protocol receiver accepted it while the engine reported its stream error. -/
theorem zero_capacity_encoder_rejected (staticTable : List FieldLine) (table : Table)
    (instruction : EncoderInstr) :
    applyEncoder staticTable 0 table instruction = none ∧
      Qpack.applyEncoderInstr 0 (tableView table) instruction = none := by
  simp [applyEncoder, Qpack.applyEncoderInstr]

private theorem entries_size (entries : List Entry) :
    ((entries.reverse.map entryView).map Qpack.Entry.size).sum =
      (entries.map Entry.size).sum :=
  view_size ⟨0, 0, entries⟩

/-- Opposite list orders implement the same oldest-entry eviction rule. -/
theorem evict_entries (capacity : Nat) (entries : List Entry) :
    Qpack.evictUntil capacity (entries.reverse.map entryView) =
      (fitEntries capacity entries).reverse.map entryView :=
  view_fit capacity entries

theorem resize_table (table : Table) (capacity : Nat) :
    tableView (table.resize capacity) = (tableView table).setCapacity capacity := by
  rw [Qpack.DynTable.setCapacity, view_resize, view_resize, view_tableOf]

private theorem fit_append (entries : List Entry) (entry : Entry) (capacity : Nat)
    (fits : entry.size ≤ capacity) :
    fitEntries capacity (entries ++ [entry]) =
      fitEntries (capacity - entry.size) entries ++ [entry] :=
  Admission.trimOldest_append_of_le Entry.size entries fits

theorem insert_table (table : Table) (field : FieldLine)
    (fits : field.name.length + field.value.length + 32 ≤ table.capacity) :
    tableView (table.insert field) =
      (tableView table).insert ⟨field.name, field.value⟩ := by
  rw [Qpack.DynTable.insert, view_insert _ _ fits, view_insert (tableOf (tableView table)) ⟨field.name, field.value, false⟩ fits, view_tableOf]
  rfl

/-- Capacity updates, including evictions, have the protocol's exact effect. -/
theorem capacity_update (staticTable : List FieldLine) (maximum : Nat) (table : Table)
    (capacity : Nat) :
    (applyEncoder staticTable maximum table (.setCapacity capacity)).map tableView =
      Qpack.applyEncoderInstr maximum (tableView table) (.setCapacity capacity) := by
  simp only [applyEncoder, Qpack.applyEncoderInstr]
  split
  · rfl
  · split <;> simp only [Option.map_none, Option.map_some, resize_table]

/-- Literal insertions use the same size check, retain the same octets and
evict the same old entries in both state machines. -/
theorem literal_update (staticTable : List FieldLine) (maximum : Nat) (table : Table)
    (nameBytes value : Bytes) :
    (applyEncoder staticTable maximum table (.insertLiteral nameBytes value)).map tableView =
      Qpack.applyEncoderInstr maximum (tableView table) (.insertLiteral nameBytes value) := by
  simp only [applyEncoder, Qpack.applyEncoderInstr]
  split
  · rfl
  · simp only [Qpack.insertedEntry, Qpack.Entry.size, tableView]
    split
    · rename_i fits
      simpa only [fits, ite_true, Option.map_some, tableView] using
        congrArg some (insert_table table ⟨nameBytes, value, false⟩ fits)
    · rename_i exceeds
      simp only [exceeds, ite_false, Option.map_none]

theorem static_reference (table : Table) (index : Nat) :
    (nameReference normativeStaticTable table (.static index)).map fieldView =
      Qpack.staticEntry index := by
  simp only [nameReference, normativeStaticTable, Qpack.staticEntry, List.getElem?_map]
  cases Qpack.staticTable[index]? <;> rfl

theorem dynamic_reference (table : Table) (index : Nat) :
    (nameReference normativeStaticTable table (.dynamic index)).map fieldView =
      (tableView table).getRel index := by
  rw [Qpack.DynTable.getRel_eq_entry]
  simp only [nameReference, tableView, List.getElem?_map,
    Option.map_map]
  rfl

theorem inserted_reference (table : Table) (reference : InsRef) (value : Bytes) :
    Qpack.insertedEntry (tableView table) (.insertNameRef reference value) =
      (nameReference normativeStaticTable table reference).map (fun field => ⟨field.name, value⟩) := by
  cases reference with
  | static index =>
    simp only [Qpack.insertedEntry, ← static_reference table index, Option.map_map]
    rfl
  | dynamic index =>
    simp only [Qpack.insertedEntry, ← dynamic_reference table index, Option.map_map]
    rfl

/-- Every encoder instruction has exactly the same table effect, or the
same failure, as the protocol state machine. Relative encoder references
are read from the newest table entry in both specifications. -/
theorem encoder_update (maximum : Nat) (table : Table) (instruction : EncoderInstr) :
    (applyEncoder normativeStaticTable maximum table instruction).map tableView =
      Qpack.applyEncoderInstr maximum (tableView table) instruction := by
  cases instruction with
  | setCapacity capacity => exact capacity_update _ _ _ _
  | insertLiteral nameBytes value => exact literal_update _ _ _ _ _
  | insertNameRef reference value =>
    simp only [applyEncoder, Qpack.applyEncoderInstr]
    split
    · rfl
    · rw [inserted_reference]
      cases found : nameReference normativeStaticTable table reference with
      | none => simp
      | some field =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some,
          Qpack.Entry.size, tableView]
        split
        · rename_i fits
          simpa only [fits, ite_true, Option.map_some, tableView] using
            congrArg some (insert_table table ⟨field.name, value, false⟩ fits)
        · rename_i exceeds
          simp only [exceeds, ite_false, Option.map_none]
  | duplicate index =>
    simp only [applyEncoder, Qpack.applyEncoderInstr]
    split
    · rfl
    · simp only [Qpack.insertedEntry, ← dynamic_reference table index]
      cases found : nameReference normativeStaticTable table (.dynamic index) with
      | none => simp
      | some field =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some,
          fieldView, Qpack.Entry.size, tableView]
        split
        · rename_i fits
          simpa only [fits, ite_true, Option.map_some, tableView] using
            congrArg some (insert_table table field fits)
        · rename_i exceeds
          simp only [exceeds, ite_false, Option.map_none]

/-- Instruction acceptance is a protocol transition on concrete octets.
Unrelated decoder state (blocked sections and owed feedback) is retained. -/
theorem encoder_accepted {maximum : Nat} {before after : Table} {instruction : EncoderInstr}
    (accepted : applyEncoder normativeStaticTable maximum before instruction = some after)
    (decoder : Qpack.DecoderState) (capacity : decoder.maxTableCapacity = maximum)
    (table : decoder.table = tableView before) (policy : Qpack.DecoderPolicy) :
    Qpack.DecoderStep (Qpack.Satisfiable.wide (Qpack.Satisfiable.encoderSize instruction)) policy
      decoder (.instruction (instruction.encode false false)) { decoder with table := tableView after } := by
  apply Qpack.DecoderStep.instruction (i := instruction)
  · simpa using Qpack.Satisfiable.encoder_reads instruction []
  · rw [capacity, table, ← encoder_update, accepted]
    rfl

theorem encoder_rejected (maximum : Nat) (before : Table) (instruction : EncoderInstr) :
    applyEncoder normativeStaticTable maximum before instruction = none ↔
      Qpack.applyEncoderInstr maximum (tableView before) instruction = none := by
  rw [← encoder_update]
  simp

theorem receive_encoder_error {c : Config} {before : Connection} {stream : Nat}
    {instruction : EncoderInstr} (static : c.staticTable = normativeStaticTable)
    (peer : before.peerEncoder = some stream)
    (rejected : Qpack.applyEncoderInstr (settingsValues c.localSettings).table
      (tableView before.qpack.decoding) instruction = none) :
    (receiveEncoder c before stream instruction).lower = before.lower ++ [.close .encoderStream] ∧
    (receiveEncoder c before stream instruction).closed = true ∧
    Error.encoderStream.code = Qpack.encoderStreamError.code.value := by
  have rejected := (encoder_rejected _ _ _).mpr rejected
  simp [receiveEncoder, peer, static, rejected, connectionError, emit, Error.code,
    Qpack.encoderStreamError, Qpack.ErrorCode.value]

/-- The engine feedback update commutes with the protocol-state projection.
No validity of the instruction is assumed: invalid acknowledgments and
increments return `none` in both specifications. -/
theorem decoder_update (settings : Settings) (state : QpackState) (instruction : DecoderInstr) :
    (applyDecoder state instruction).map (encoderView settings) =
      Qpack.applyDecoderInstr (encoderView settings state) instruction := by
  cases instruction with
  | sectionAck stream =>
    simp only [applyDecoder, Qpack.applyDecoderInstr, encoderView]
    cases state.outstanding.find? (fun o => o.stream == stream) <;> simp [encoderView]
  | streamCancel stream => rfl
  | insertCountIncrement amount =>
    simp only [applyDecoder, Qpack.applyDecoderInstr, encoderView, tableView]
    by_cases valid : 0 < amount ∧ state.knownReceived + amount ≤ state.encoding.insertCount
    · simp [valid, show ¬ (amount = 0 ∨ state.knownReceived + amount > state.encoding.insertCount) by omega,
        encoderView, tableView]
    · simp [valid, show amount = 0 ∨ state.knownReceived + amount > state.encoding.insertCount by omega]

/-- A successful engine update is a protocol transition on actual instruction
octets. The concrete encoder and its round-trip proof supply the wire witness. -/
theorem decoder_accepted {settings : Settings} {before after : QpackState} {instruction : DecoderInstr}
    (accepted : applyDecoder before instruction = some after) :
    Qpack.EncoderStep (Qpack.Satisfiable.wide (Qpack.Satisfiable.decoderSize instruction))
      (encoderView settings before) (.feedback instruction.encode) (encoderView settings after) := by
  apply Qpack.EncoderStep.feedback (i := instruction)
  · simpa using Qpack.Satisfiable.decoder_reads instruction []
  · have same := decoder_update settings before instruction
    simpa [accepted] using same.symm

/-- The engine and protocol reject exactly the same feedback values. -/
theorem decoder_rejected (settings : Settings) (before : QpackState) (instruction : DecoderInstr) :
    applyDecoder before instruction = none ↔
      Qpack.applyDecoderInstr (encoderView settings before) instruction = none := by
  rw [← decoder_update]
  simp

/-- Failure on the peer's decoder stream produces the protocol's required
connection error, rather than a stream reset or an acknowledgment. -/
theorem receive_decoder_error {before : Connection} {stream : Nat} {instruction : DecoderInstr}
    (peer : before.peerDecoder = some stream)
    (rejected : Qpack.applyDecoderInstr (encoderView before.peerSettings before.qpack) instruction = none) :
    (receiveDecoder before stream instruction).lower = before.lower ++ [.close .decoderStream] ∧
    (receiveDecoder before stream instruction).closed = true ∧
    Error.decoderStream.code = Qpack.decoderStreamError.code.value := by
  have rejected := (decoder_rejected before.peerSettings before.qpack instruction).mpr rejected
  simp [receiveDecoder, peer, rejected, connectionError, emit, Error.code,
    Qpack.decoderStreamError, Qpack.ErrorCode.value]

#print axioms decoder_update
#print axioms zero_capacity_encoder_rejected
#print axioms capacity_update
#print axioms literal_update
#print axioms encoder_update
#print axioms encoder_accepted
#print axioms encoder_rejected
#print axioms receive_encoder_error
#print axioms decoder_accepted
#print axioms decoder_rejected
#print axioms receive_decoder_error

end Http3Engine.Refinement
