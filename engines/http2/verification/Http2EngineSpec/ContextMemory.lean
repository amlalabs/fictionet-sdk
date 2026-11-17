import Http2EngineSpec.SettingsMemory

namespace Http2Spec.Interface.HpackMemory

/-- RFC 7541 sections 3.2 and 4; RFC 9113 sections 4.3.1 and 6.5:
    both actual codec contexts remain bounded after arbitrary typed inputs.
    SETTINGS word validity is proved over the transition, not assumed. -/
theorem reachable_contexts_bounded {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    Hpack.Memory.Bounded tableLimit (engine.decoder state) ∧
      Hpack.Memory.Bounded tableLimit (engine.encoder state) := by
  induction reachable with
  | start state started => exact start_contexts_bounded engine obligations cfg state started
  | step state input reachable before =>
    exact step_contexts_bounded engine obligations cfg state input tableLimit reachable
      before.1 before.2
      (SettingsMemory.reachable_settings_notices_within engine obligations cfg state reachable input)

/-- Complete HPACK context allocation accounting: the number of dynamic
    entries, every name/value octet, the current maximum, the allowed limit,
    and pending minimum-size updates. The fixed table is immutable. -/
theorem context_memory_bound {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    Hpack.Memory.Bounded tableLimit (engine.decoder state) ∧
    Hpack.Memory.Bounded tableLimit (engine.encoder state) ∧
    32 * (engine.decoder state).table.length +
      ((engine.decoder state).table.map (fun field => field.name.length + field.value.length)).sum ≤
        tableLimit ∧
    32 * (engine.encoder state).table.length +
      ((engine.encoder state).table.map (fun field => field.name.length + field.value.length)).sum ≤
        tableLimit := by
  obtain ⟨decoder, encoder⟩ := reachable_contexts_bounded engine obligations cfg state reachable
  exact ⟨decoder, encoder, Hpack.Memory.allocation_bound decoder,
    Hpack.Memory.allocation_bound encoder⟩

#print axioms reachable_contexts_bounded
#print axioms context_memory_bound

end Http2Spec.Interface.HpackMemory
