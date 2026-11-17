import Http2EngineSpec.StorageInvariant
import Http2EngineSpec.SettingsMemory
import Http2EngineSpec.Memory
import Http2EngineSpec.RecordsWork

namespace Http2Spec.Interface.StorageEngine

open StorageInvariant

theorem sendSettings (connection : Connection) (entries : List Setting)
    (stored : Stored connection) : Stored (Interface.sendSettings connection entries).2 := by
  unfold Interface.sendSettings
  dsimp only
  split
  · exact stored
  · apply stored_ite <;> intro _
    · exact stored
    · exact stored.same rfl rfl rfl

theorem receive_post (state : State) (result : Output × Connection) (stored : Stored result.2) :
    let next := result.2
    let newReservations := (next.streams.keys next.remoteHigh).filter
      (fun id => (next.streams id).state == .reservedRemote &&
        (state.engine.streams id).state != .reservedRemote)
    Stored (if next.failure.isSome || reservedCount next ≤ state.engine.reservedLimit then result else
      match newReservations with
      | [] => result
      | id :: _ =>
        let (reset, after) := Reset next id .enhanceYourCalm true
        ({ wire := result.1.wire ++ reset.wire,
           events := result.1.events.filter (fun event => match event with
             | .promised child _ => child != id | _ => true) ++ reset.events,
           processFields := result.1.processFields }, after)).2 := by
  dsimp only
  apply stored_ite <;> intro _
  · exact stored
  · split
    · exact stored
    · exact stored.reset _ .enhanceYourCalm true

theorem receive (choice : Choice) (state : State) (frame : Frame)
    (decoded : Option (List Field)) (stored : Stored state.engine) :
    Stored (Interface.receive choice state frame decoded).2 := by
  unfold Interface.receive
  dsimp only
  apply receive_post
  apply stored_ite <;> intro _
  · exact stored.fail .compressionError
  · exact stored.advance choice _

theorem receiveChecked (choice : Choice) (state : State) (frame : Frame)
    (decoded : Option (List Field)) (stored : Stored state.engine) :
    Stored (Interface.receiveChecked choice state frame decoded).2 := by
  unfold Interface.receiveChecked
  dsimp only
  apply stored_ite <;> intro _
  · exact receive choice state frame decoded stored
  · repeat' split
    all_goals exact stored.advance choice _

theorem pushPromise (state : State) (id promised : Nat) (fields : List Field)
    (stored : Stored state.engine) :
    Stored (SettingsMemory.kernelResult {} state (.pushPromise id promised fields)).2 := by
  simp only [SettingsMemory.kernelResult]
  apply stored_ite <;> intro _
  · exact stored
  · have after := stored.advance {} (.frame .send id (.pushPromise promised))
    generalize resultEq : Advance {} state.engine (.frame .send id (.pushPromise promised)) = result
      at after ⊢
    obtain ⟨output, next⟩ := result
    dsimp only
    apply stored_ite
    · intro sent
      have present : .frame id (.pushPromise promised) ∈ output.wire := by
        simpa only [List.contains_iff_mem] using sent
      have covered := sent_promise_covers state.engine id promised
      rw [resultEq] at covered
      exact after.put promised _ (fun _ => covered present)
    · intro _
      exact after

theorem kernelResult (choice : Choice) (state : State) (input : Input)
    (stored : Stored state.engine) : Stored (SettingsMemory.kernelResult choice state input).2 := by
  cases input with
  | receive frame decoded => exact receiveChecked choice state frame decoded stored
  | settings entries => exact sendSettings state.engine entries stored
  | pushPromise id promised fields => exact pushPromise state id promised fields stored
  | _ =>
    dsimp only [SettingsMemory.kernelResult]
    all_goals repeat' first
      | exact stored
      | exact stored.advance _ _
      | (apply stored_ite <;> intro _)

/-- Every typed input preserves authoritative finite stream storage. -/
theorem baseAdvance (choice : Choice) (state : State) (input : Input)
    (stored : Stored state.engine) : Stored (Interface.baseAdvance choice state input).engine := by
  rw [SettingsMemory.kernelResult_engine]
  exact kernelResult choice state input stored

theorem state_ite {condition : Prop} [Decidable condition] {yes no : State}
    (left : condition → Stored yes.engine) (right : ¬condition → Stored no.engine) :
    Stored (if condition then yes else no).engine := by
  split
  · apply left; assumption
  · apply right; assumption

theorem attempted (options : Options) (state : State) (input : Input)
    (stored : Stored state.engine) : Stored (Interface.attempted options state input).engine := by
  classical
  unfold Interface.attempted
  split
  all_goals try exact baseAdvance options.receiver state _ stored
  try dsimp only
  apply state_ite <;> intro _
  · exact stored
  · let safeBatch : State :=
      if (SettingsMemory.paddingErrorFor options input || SettingsMemory.overloadedFor state input) &&
          state.engine.failure.isNone && !state.engine.transportClosed then
        { state with
          engine := (Fail state.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).2
          wire := (Fail state.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.wire.map (transmission input)
          events := (Fail state.engine (if SettingsMemory.paddingErrorFor options input then
            .protocolError else .enhanceYourCalm)).1.events.map (fun event => Notice.mk event none [])
          processFields := [] }
      else Interface.baseAdvance options.receiver
        { state with wire := [], events := [], processFields := [] } input
    have safe : Stored safeBatch.engine := by
      dsimp only [safeBatch]
      apply state_ite <;> intro _
      · exact stored.fail _
      · exact baseAdvance options.receiver
          { state with wire := [], events := [], processFields := [] } input stored
    exact safe.same rfl rfl rfl

theorem proposed (options : Options) (state : State) (input : Input)
    (stored : Stored state.engine) : Stored (Interface.proposed options state input).engine := by
  unfold Interface.proposed
  repeat' apply state_ite <;> intro _
  all_goals first
    | exact stored.fail .enhanceYourCalm
    | exact attempted options state input stored

theorem advance (options : Options) (state : State) (input : Input)
    (stored : Stored state.engine) : Stored (Interface.advance options state input).engine := by
  unfold Interface.advance
  split
  · exact (proposed options state input stored).changed _ rfl rfl rfl
  · exact stored

theorem start (cfg : Config) (state : State) (started : cfg.start = some state) : Stored state.engine := by
  unfold Config.start initial at started
  split at started
  · injection started with same
    subst state
    exact Records.within_empty _
  · cases started

/-- Actual engine reachability excludes the arbitrary-function fixture case
    and accounts for every physical nondefault stream row. -/
theorem reachable_stored {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state) : Stored (engine.view state).engine := by
  induction reachable with
  | start state started =>
    have initialized := obligations.start cfg
    rw [started] at initialized
    exact start cfg (engine.view state) initialized.symm
  | step state input reachable before =>
    obtain ⟨options, _, after⟩ := obligations.step cfg state input reachable
    rw [← after]
    exact advance options (engine.view state) input before

theorem reachable_stream_rows_bound {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state) :
    (engine.view state).engine.streams.slots ≤ cfg.storedStreamLimit := by
  have shape := reachable_stored engine obligations cfg state reachable
  have bound := (Memory.memory_bound engine obligations cfg state reachable).1
  rw [Records.stored_length shape] at bound
  exact bound

theorem reachable_stream_storage {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state) :
    ∃ rows : Std.ExtTreeMap Nat Stream,
      (engine.view state).engine.streams = .finite rows ∧
      rows.size ≤ cfg.storedStreamLimit ∧
      ∀ id ∈ rows.keys, id ≤ high (engine.view state).engine ∧
        rows.getD id default ≠ default := by
  have shape := reachable_stored engine obligations cfg state reachable
  have bound := reachable_stream_rows_bound engine obligations cfg state reachable
  cases records : (engine.view state).engine.streams with
  | arbitrary read => simp only [Stored, Records.Within, records] at shape
  | finite rows =>
    refine ⟨rows, rfl, ?_, ?_⟩
    · simpa only [records, Records.slots] using bound
    · simpa only [Stored, Records.Within, records] using shape

/-- A counted predicate walk over actual stream storage has a configured row
    budget. The predicate is one charged operation; its own internal work is
    separate from this table-traversal theorem. -/
theorem reachable_stream_scan {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state)
    (test : Nat → Stream → Bool) :
    ∃ rows : Std.ExtTreeMap Nat Stream,
      (engine.view state).engine.streams = .finite rows ∧
      (Records.Work.finite rows test).1 = (engine.view state).engine.streams.every test ∧
      (Records.Work.finite rows test).2 ≤ cfg.storedStreamLimit +
        (cfg.storedStreamLimit + 2) * cfg.storedStreamLimit + 1 := by
  obtain ⟨rows, same, bound, _⟩ := reachable_stream_storage engine obligations cfg state reachable
  have work := Records.Work.finite_work rows test
  have product := Nat.mul_le_mul (Nat.add_le_add_right bound 2) bound
  refine ⟨rows, same, ?_, ?_⟩
  · rw [same]
    exact Records.Work.finite_result rows test
  · exact Nat.le_trans work (Nat.add_le_add_right (Nat.add_le_add bound product) 1)

#print axioms baseAdvance
#print axioms reachable_stored
#print axioms reachable_stream_rows_bound
#print axioms reachable_stream_storage
#print axioms reachable_stream_scan

end Http2Spec.Interface.StorageEngine
