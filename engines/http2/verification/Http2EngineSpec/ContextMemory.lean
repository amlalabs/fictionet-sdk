import Http2EngineSpec.SettingsMemory
import Http2EngineSpec.Memory

namespace Http2Spec.Interface.HpackMemory

/-- RFC 7541 sections 3.2 and 4; RFC 9113 sections 4.3.1 and 6.5:
    both actual codec contexts remain bounded after arbitrary typed inputs.
    SETTINGS word validity is proved over the transition, not assumed. -/
theorem reachable_contexts_bounded {σ : Type} (engine : Engine σ)
    (obligations : Obligations engine) (cfg : Config) (state : σ)
    (reachable : engine.Reachable cfg state) :
    Hpack.Memory.Bounded tableLimit (engine.decoder state) ∧
      Hpack.Memory.Bounded cfg.encoderLimit (engine.encoder state) := by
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
    Hpack.Memory.Bounded cfg.encoderLimit (engine.encoder state) ∧
    32 * (engine.decoder state).table.length +
      ((engine.decoder state).table.map (fun field => field.name.length + field.value.length)).sum ≤
        tableLimit ∧
    32 * (engine.encoder state).table.length +
      ((engine.encoder state).table.map (fun field => field.name.length + field.value.length)).sum ≤
        cfg.encoderLimit := by
  obtain ⟨decoder, encoder⟩ := reachable_contexts_bounded engine obligations cfg state reachable
  exact ⟨decoder, encoder, Hpack.Memory.allocation_bound decoder,
    Hpack.Memory.allocation_bound encoder⟩

/-- Charge the decoder's expanded list in addition to the memory retained
    before the read. The same configuration bounds both framed and decoded
    field sections. -/
theorem reachable_decoded_charge {σ : Type} (e : Engine σ) (h : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s)
    (bytes : Bytes) (frame : Frame) (fields : List Field) (used : Nat)
    (read : e.read s bytes = some (.receive frame (some fields), used)) :
    fieldBytes fields ≤ cfg.fieldBlockLimit := by
  cases magic : MagicRejected (e.view s) bytes with
  | true =>
    rw [h.magic cfg s bytes reachable magic] at read
    cases read
  | false =>
    obtain ⟨header, decoded, _, _, reported, _⟩ :=
      h.read cfg s bytes _ used reachable magic read
    rw [← (Memory.reachable_bounded e h cfg s reachable).2.2.2]
    cases decoded with
    | error violation =>
      obtain ⟨impossible, _⟩ := reported
      unfold violationInput at impossible
      split at impossible <;> cases impossible
    | ok actual =>
      rcases reported with ⟨_, impossible, _⟩ | ⟨proposed, same, _, fits⟩
      · cases impossible
      · cases same
        exact fits fields rfl

#print axioms reachable_contexts_bounded
#print axioms context_memory_bound
#print axioms reachable_decoded_charge

end Http2Spec.Interface.HpackMemory
