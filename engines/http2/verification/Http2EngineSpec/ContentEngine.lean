import Http2EngineSpec.ContentMemory
import Http2EngineSpec.StorageEngine
import Http2EngineSpec.HighWaterEngine
import Http2EngineSpec.Resources
import Http2EngineSpec.SettingsMemory

namespace Http2Spec.Interface.ContentMemory

theorem baseAdvance_within (choice : Choice) (s : State) (input : Input)
    (stored : StorageInvariant.Stored s.engine) (within : Within s) :
    Within (baseAdvance choice s input) := by
  have streams := StorageEngine.baseAdvance choice s input stored
  have marks := (HighWater.baseAdvance choice s input).maximum
  exact contentAfter_within s input (baseAdvance choice s input).engine within marks streams

theorem attempted_within (options : Options) (s : State) (input : Input)
    (stored : StorageInvariant.Stored s.engine) (within : Within s) :
    Within (attempted options s input) := by
  let raw := baseAdvance options.receiver
    { s with wire := [], events := [], processFields := [] } input
  have rawWithin : Within raw := baseAdvance_within options.receiver _ input stored within
  let paddingError := SettingsMemory.paddingErrorFor options input
  let overloaded := SettingsMemory.overloadedFor s input
  let batch := if (paddingError || overloaded) && s.engine.failure.isNone &&
      !s.engine.transportClosed then
      let failed := Fail s.engine (if paddingError then .protocolError else .enhanceYourCalm)
      { s with
        engine := failed.2
        wire := failed.1.wire.map (transmission input)
        events := failed.1.events.map (fun event => Notice.mk event none [])
        processFields := [] }
    else raw
  have batchWithin : Within batch := by
    unfold batch
    split
    · exact within.same rfl rfl rfl
    · exact rawWithin
  cases input
  case drainWire => exact baseAdvance_within _ _ _ stored within
  case drainEvent => exact baseAdvance_within _ _ _ stored within
  case drainFields => exact baseAdvance_within _ _ _ stored within
  case shutdown last =>
    by_cases blocked : (s.engine.role == Http2.Role.server &&
      ((s.engine.goawaySent.isNone && last != MaxWindow) ||
        (s.engine.goawaySent == some MaxWindow && last < MaxWindow &&
          s.engine.firstGoawayAt.any (fun sent => s.engine.now < sent + s.engine.rtt)))) = true
    · simpa only [attempted, blocked, ↓reduceIte] using within
    · simp only [attempted, blocked, Bool.false_eq_true, ↓reduceIte]
      exact batchWithin.same rfl rfl rfl
  all_goals simp only [attempted, Bool.false_eq_true, ↓reduceIte]
  all_goals exact batchWithin.same rfl rfl rfl

theorem overflowed_within (s : State) (within : Within s) : Within (overflowed s) :=
  within.same rfl rfl rfl

theorem proposed_within (options : Options) (s : State) (input : Input)
    (stored : StorageInvariant.Stored s.engine) (within : Within s) :
    Within (proposed options s input) := by
  by_cases overflow : (input.peerDriven && !fits s (attempted options s input)) = true
  · by_cases healthy : (s.engine.failure.isNone && !s.engine.transportClosed) = true
    · simp only [proposed, overflow, healthy, ↓reduceIte]
      exact within.same rfl rfl rfl
    · simpa only [proposed, overflow, healthy, Bool.false_eq_true, ↓reduceIte] using within
  · simpa only [proposed, overflow, Bool.false_eq_true, ↓reduceIte] using
      attempted_within options s input stored within

theorem sweep_within (s : State) (within : Within s) : Within (sweep s) :=
  Records.Within.change within _

theorem advance_within (options : Options) (s : State) (input : Input)
    (stored : StorageInvariant.Stored s.engine) (within : Within s) :
    Within (advance options s input) := by
  unfold advance
  split
  · exact sweep_within _ (proposed_within options s input stored within)
  · exact within

theorem start_within (cfg : Config) (s : State) (started : cfg.start = some s) : Within s := by
  unfold Config.start initial at started
  split at started
  · cases started
    exact Records.within_empty _
  · cases started

/-- Every content row is a nonempty byte buffer on an established stream.
    Support follows the actual typed engine steps and constructor. -/
theorem reachable_content {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state) : Within (engine.view state) := by
  induction reachable with
  | start state started =>
    have constructor := obligations.start cfg
    rw [started] at constructor
    exact start_within cfg (engine.view state) constructor.symm
  | step state input reachable before =>
    obtain ⟨options, _, advanced⟩ := obligations.step cfg state input reachable
    rw [← advanced]
    exact advance_within options (engine.view state) input
      (StorageEngine.reachable_stored engine obligations cfg state reachable) before

/-- The receive reservation bounds every physically retained content octet
    and every allocated content row, including identifiers outside any
    enumeration used by an earlier accounting proof. -/
theorem reachable_content_storage {σ : Type} (engine : Engine σ) (obligations : Obligations engine)
    (cfg : Config) (state : σ) (reachable : engine.Reachable cfg state) :
    Within (engine.view state) ∧ retained (engine.view state) ≤ cfg.receiveBufferLimit ∧
      (engine.view state).content.slots ≤ cfg.receiveBufferLimit := by
  have within := reachable_content engine obligations cfg state reachable
  have reservation := (Resources.reachable_receive_bound engine obligations cfg state reachable).1
  unfold receiveReservation at reservation
  have rows := rows_le_bytes (engine.view state) within
  have same := content_bytes_exact (engine.view state) within
  refine ⟨within, ?_, ?_⟩ <;> omega

#print axioms reachable_content
#print axioms reachable_content_storage

end Http2Spec.Interface.ContentMemory
