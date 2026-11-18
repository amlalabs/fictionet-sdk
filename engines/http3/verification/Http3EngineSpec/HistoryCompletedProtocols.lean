import Http3EngineSpec.HistoryParsedProtocols
import Http3EngineSpec.CompletedProtocolRefinement

namespace Http3Engine.Refinement

open Classical

/-- Completion retains the original representation octets and the prefix
frozen at arrival. Its processed branch includes the complete HTTP verdict
after QPACK, even though the pending-item removal is an internal state. -/
inductive CompletedProtocolAt (limits : Qpack.Limits) (body : Bytes) (c : Config)
    (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (sec : Section) (excess recover interim : Bool) : Connection → Prop where
  | oversized (row : Stream) (head : StartedSection)
      (found : state.streams id = some row) (held : row.pending = [.started head])
      (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
      (prefixValid : PrefixValid (settingsValues c.localSettings).table head.arrival sec)
      (error : Http3Spec.msgErr ∈ Http3Spec.fieldPrefixErrors
        (settingsValues c.localSettings).fields limits body) :
      CompletedProtocolAt limits body c state history id sec excess recover interim
        (oversizedHeaders c (putStream state id { row with pending := [] }) id { row with pending := [] })
  | processed (row : Stream) (head : StartedSection)
      (found : state.streams id = some row) (held : row.pending = [.started head])
      (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
      (prefixValid : PrefixValid (settingsValues c.localSettings).table head.arrival sec)
      (meaning : ParsedFieldProtocolAt limits body c
        (putStream state id { row with pending := [] }) history id { row with pending := [] }
        excess recover interim (head.frame sec) next) :
      CompletedProtocolAt limits body c state history id sec excess recover interim next

theorem run_completed_protocol_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    (id : Nat) (sec : Section) (limits : Qpack.Limits) (body : Bytes)
    (duplicates excess recover interim : Bool)
    (ready : SectionCompleteReady state id sec)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines) :
    CompletedProtocolAt limits body c state history id sec excess recover interim
      (receiveSectionComplete c state id sec duplicates excess recover) := by
  obtain ⟨row, head, found, live, held, same, covered, usable⟩ := ready
  have pending := run_pending_state execution id row found
  have order : PendingOrder [.started head] := held ▸ pending.1
  have bounded := order.started_bound
  have message := (pending.2 (by simp [held])).2
  have facts := run_message_certificates configuration execution found live message
  have frozen := run_prefix_state execution id row found live (.started head) (by simp [held])
  have prefixValid : PrefixValid (settingsValues c.localSettings).table head.arrival sec := by
    unfold PrefixValid
    rw [congrArg Section.encodedRequired same, congrArg Section.required same,
      congrArg Section.sign same, congrArg Section.delta same, congrArg Section.base same]
    exact frozen
  have admitted : SectionCompleteReady state id sec :=
    ⟨row, head, found, live, held, same, covered, usable⟩
  simp only [receiveSectionComplete, found, held, admitted, not_true_eq_false, ite_false]
  split
  · rename_i excessive
    apply CompletedProtocolAt.oversized row head found held parsed prefixValid
    obtain ⟨maximum, advertised, large⟩ := excessive
    have excessiveMinimum : maximum < Http3Spec.fieldPrefixMinimum sec.lines := large
    simp [Http3Spec.fieldPrefixErrors, advertised, parsed, excessiveMinimum, Http3Spec.errIf]
  · apply CompletedProtocolAt.processed row head found held parsed prefixValid
    apply parsed_field_protocol_with_history configuration _ id { row with pending := [] } _
      duplicates excess recover interim (facts.pending []) (historyValid.pending found []) (started_frame_field head sec bounded) limits body
    intro other actual
    rw [started_frame_section] at actual
    cases actual
    exact parsed

#print axioms run_completed_protocol_with_history

end Http3Engine.Refinement
