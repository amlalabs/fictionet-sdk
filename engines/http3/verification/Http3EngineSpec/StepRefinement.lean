import Http3EngineSpec.ProtocolAlternatives
import Http3EngineSpec.QueueInvariant

namespace Http3Engine.Refinement

/-- Notifications are internal observations; erasure preserves every
protocol state component and every queued provider command. -/
def withoutNotifications (state : Connection) : Connection := { state with upper := [] }

theorem close_notifications_protocol_state (c : Config) (before after : Connection) :
    withoutNotifications (closeNotifications c before after) = withoutNotifications after := by
  classical
  unfold closeNotifications
  split
  · generalize after.streamIds = ids
    suffices ∀ (ids : List Nat) (state : Connection), withoutNotifications
        (ids.foldl (fun s id =>
          match s.streams id with
          | none => s
          | some row =>
            let upper : List Upper := (if row.tunnel then [.tunnelClosed id true] else []) ++
              (if c.role = .client ∧ row.kind = .request ∧ row.receiving.complete = false ∧
                  row.cancellationNotified = false then
                [.cancelled id .general (decide (RetrySafe c row
                  (decide (∃ bound, s.peerGoaway = some bound ∧ bound ≤ id))))] else [])
            emit s [] upper) state) = withoutNotifications state from this ids after
    intro ids
    induction ids with
    | nil => intro state; rfl
    | cons id rest ih =>
      intro state
      rw [List.foldl_cons, ih]
      split
      · rfl
      · split_ifs <;> simp [withoutNotifications, emit, acceptedFloor,
          List.filterMap_cons, acceptedIdentifier]
  · rfl

structure PeerInputHasOctets (c : Config) (before : Connection) (event : Event) : Prop where
  scalar : ScalarInstructionParsed event
  fields : SectionPiecesParsed event
  frame : FrameParsed c before event
  transport : TransportInputParsed event
  incremental : IncrementalFrameParsed event
  malformed : MalformedParsed event

theorem step_peer_input_has_octets {c : Config} {before after : Connection} {event : Event}
    (step : Step c before event after) : PeerInputHasOctets c before event :=
  ⟨step_scalar_instruction_parsed step, step_section_pieces_parsed step,
    step_frame_parsed step, step_transport_input_parsed step,
    step_incremental_frame_parsed step, step_malformed_parsed step⟩

/-- A protocol interpretation of the complete observable engine step:
dispatch, any RFC response alternative, error-code selection, and the same
resulting protocol state. A drain only removes an already queued prefix.
Queue encodability covers all commands, including control/QPACK output and
provider operations, under the resulting peer table-capacity obligation. -/
structure ProtocolStepRefines (c : Config) (before : Connection) (event : Event)
    (after : Connection) : Prop where
  input : PeerInputHasOctets c before event
  output : QueueEncodable after
  effect :
    (∃ interpreted chosen, ProtocolAlternative c before event interpreted ∧
      ProtocolWireChoices before interpreted chosen ∧
      withoutNotifications after = withoutNotifications chosen) ∨
    (∃ lower upper, event = .drain lower upper ∧ lower ≤ before.lower.length ∧
      upper ≤ before.upper.length ∧ after.lower = before.lower.drop lower ∧
      withoutNotifications after = withoutNotifications { before with lower := before.lower.drop lower })

/-- One-direction refinement. All run facts used by receiver dispatch
are derived from initial state; the target relation assumes neither Step,
CoreStep, Result nor queue encodability. -/
theorem run_step_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events before)
    (step : Step c before event after) : ProtocolStepRefines c before event after := by
  refine ⟨step_peer_input_has_octets step,
    (((initial_encoding_state c negotiated).run configuration execution).step configuration step).queued, ?_⟩
  rcases step with ⟨_, _, interpreted, chosen, selected, choices, rfl⟩ |
    ⟨lower, upper, input, lowerBound, upperBound, _, rfl⟩
  · exact Or.inl ⟨interpreted, chosen,
      result_protocol_alternative configuration negotiation execution selected,
      wire_choices_protocol choices, close_notifications_protocol_state c before chosen⟩
  · exact Or.inr ⟨lower, upper, input, lowerBound, upperBound, rfl, rfl⟩

#print axioms close_notifications_protocol_state
#print axioms step_peer_input_has_octets
#print axioms run_step_protocol_refines

end Http3Engine.Refinement
