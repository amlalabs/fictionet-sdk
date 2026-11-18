import Http3EngineSpec.EncoderEviction

namespace Http3Engine.Refinement

/-- Admission's explicit-entry eviction check implies the protocol's
positional-index rule once the reachable table order is established. -/
theorem encoder_admission_permission {state : QpackState} (ordered : TableOrder state.encoding)
    {settings : Settings} {instruction : EncoderInstr} {next : Table}
    (accepted : applyEncoder normativeStaticTable settings.table state.encoding instruction = some next)
    (safe : EvictionAllowed state next) :
    Qpack.EncoderMaySend (encoderView settings state) instruction := by
  have nonzero : settings.table ≠ 0 := by
    intro zero
    simp [applyEncoder, zero] at accepted
  refine ⟨nonzero, ?_⟩
  cases instruction with
  | setCapacity capacity =>
      simp only [applyEncoder, nonzero, ite_false] at accepted
      split at accepted
      · rename_i within
        cases accepted
        exact ⟨within, encoding_resize_eviction ordered safe⟩
      · contradiction
  | insertLiteral nameBytes value =>
      simp only [applyEncoder, nonzero, ite_false] at accepted
      split at accepted
      · rename_i fits
        cases accepted
        exact ⟨⟨nameBytes, value⟩, rfl, fits, encoding_insert_eviction ordered fits safe⟩
      · contradiction
  | insertNameRef reference value =>
      simp only [applyEncoder, nonzero, ite_false] at accepted
      cases found : nameReference normativeStaticTable state.encoding reference with
      | none => simp [found] at accepted
      | some field =>
          simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
          split at accepted
          · rename_i fits
            cases accepted
            refine ⟨⟨field.name, value⟩, ?_, fits, encoding_insert_eviction ordered fits safe⟩
            exact (inserted_reference state.encoding reference value).trans (by simp [found])
          · contradiction
  | duplicate index =>
      simp only [applyEncoder, nonzero, ite_false] at accepted
      cases found : nameReference normativeStaticTable state.encoding (.dynamic index) with
      | none => simp [found] at accepted
      | some field =>
          simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
          split at accepted
          · rename_i fits
            cases accepted
            refine ⟨⟨field.name, field.value⟩, ?_, fits, encoding_insert_eviction ordered fits safe⟩
            simp only [encoderView, Qpack.insertedEntry, ← dynamic_reference, found, Option.map_some, fieldView]
          · contradiction

theorem encoder_admission_transition {state : QpackState} (ordered : TableOrder state.encoding)
    {settings : Settings} {instruction : EncoderInstr} {next : Table}
    (accepted : applyEncoder normativeStaticTable settings.table state.encoding instruction = some next)
    (safe : EvictionAllowed state next) (limits : Qpack.Limits) :
    Qpack.EncoderStep limits (encoderView settings state)
      (.instruction instruction (instruction.encode false false))
      (encoderView settings { state with encoding := next }) := by
  have permission := encoder_admission_permission ordered accepted safe
  have bytes : Qpack.EncoderInstrOctets instruction (instruction.encode false false) :=
    ⟨Qpack.Satisfiable.wide (Qpack.Satisfiable.encoderSize instruction), by
      simpa only [List.append_nil] using Qpack.Satisfiable.encoder_reads instruction []⟩
  have parsed : Qpack.applyEncoderInstr settings.table (tableView state.encoding) instruction = some (tableView next) := by
    rw [← encoder_update, accepted]
    rfl
  have effect : (encoderView settings state).afterSend instruction =
      encoderView settings { state with encoding := next } := by
    simp only [Qpack.EncoderState.afterSend, encoderView, parsed]
  rw [← effect]
  exact .instruction permission bytes

/-- An application occurrence authorizes only its own unprotected field.
This is stronger than an untyped speculative insertion permission. -/
theorem encoder_source_permission {c : Config} (static : c.staticTable = normativeStaticTable)
    {state : Connection} (ordered : TableOrder state.qpack.encoding)
    {instruction : EncoderInstr} {field : FieldLine} {next : Table}
    (admitted : CanEncodeInstruction c state instruction (some field) next) :
    Qpack.EncoderMayInsertField (encoderView state.peerSettings state.qpack) field instruction := by
  have accepted := admitted.2.1
  rw [static] at accepted
  obtain ⟨unprotected, source⟩ := admitted.2.2.2 field rfl
  refine ⟨unprotected, ?_, encoder_admission_permission ordered accepted admitted.2.2.1⟩
  cases instruction with
  | setCapacity capacity => contradiction
  | duplicate index => contradiction
  | insertLiteral nameBytes value =>
      obtain ⟨rfl, rfl⟩ := source
      rfl
  | insertNameRef reference value =>
      obtain ⟨rfl, old, found, same⟩ := source
      rw [static] at found
      change Qpack.insertedEntry (tableView state.qpack.encoding)
        (.insertNameRef reference field.value) = some ⟨field.name, field.value⟩
      rw [inserted_reference, found]
      simp only [Option.map_some, same]

theorem encoder_source_transition {c : Config} (static : c.staticTable = normativeStaticTable)
    {state : Connection} (ordered : TableOrder state.qpack.encoding)
    {instruction : EncoderInstr} {field : FieldLine} {next : Table}
    (admitted : CanEncodeInstruction c state instruction (some field) next) (limits : Qpack.Limits) :
    Qpack.EncoderStep limits (encoderView state.peerSettings state.qpack)
      (.insertField field instruction (instruction.encode false false))
      (encoderView state.peerSettings { state.qpack with encoding := next }) := by
  have accepted := admitted.2.1
  rw [static] at accepted
  have parsed : Qpack.applyEncoderInstr state.peerSettings.table (tableView state.qpack.encoding) instruction =
      some (tableView next) := by
    rw [← encoder_update, accepted]
    rfl
  have effect : (encoderView state.peerSettings state.qpack).afterSend instruction =
      encoderView state.peerSettings { state.qpack with encoding := next } := by
    simp only [Qpack.EncoderState.afterSend, encoderView, parsed]
  rw [← effect]
  apply Qpack.EncoderStep.insertField (encoder_source_permission static ordered admitted)
  exact ⟨Qpack.Satisfiable.wide (Qpack.Satisfiable.encoderSize instruction), by
    simpa only [List.append_nil] using Qpack.Satisfiable.encoder_reads instruction []⟩

#print axioms encoder_admission_permission
#print axioms encoder_admission_transition
#print axioms encoder_source_permission
#print axioms encoder_source_transition

end Http3Engine.Refinement
