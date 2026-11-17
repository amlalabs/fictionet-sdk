import Http3EngineSpec

namespace Http3Engine.Refinement

/-- These are obligations on QUIC callback provenance, not conclusions of
HTTP parsing. QUIC rejects the corresponding invalid transport frame before
it becomes an application stream event (RFC 9000 sections 19.4, 19.5, 19.8). -/
def ProviderEventDirections (c : Config) : Event → Prop
  | .finish id | .reset id _ => ProviderReceiveDirection c.role id
  | .stop id _ => ProviderSendDirection c.role id
  | _ => True

theorem core_provider_directions {c : Config} {before after : Connection} {event : Event}
    (transition : CoreStep c before event after) : ProviderEventDirections c event := by
  cases transition <;> trivial

theorem result_provider_directions {c : Config} {before after : Connection} {event : Event}
    (transition : Result c before event after) : ProviderEventDirections c event := by
  cases transition <;> first
    | exact core_provider_directions (by assumption)
    | (subst event; assumption)

theorem step_provider_directions {c : Config} {before after : Connection} {event : Event}
    (transition : Step c before event after) : ProviderEventDirections c event := by
  rcases transition with ⟨_, _, _, _, selected, _, _⟩ | ⟨_, _, rfl, _⟩
  · exact result_provider_directions selected
  · trivial

theorem unidirectional_callback_direction (role : Role) (id : Nat) (uni : 2 ≤ id % 4) :
    ¬ (ProviderReceiveDirection role id ∧ ProviderSendDirection role id) := by
  cases role <;> unfold ProviderReceiveDirection ProviderSendDirection <;> simp <;> omega

theorem bidirectional_callback_directions (role : Role) (id : Nat) (bidi : id % 4 < 2) :
    ProviderReceiveDirection role id ∧ ProviderSendDirection role id := ⟨Or.inl bidi, Or.inl bidi⟩

theorem client_push_cannot_supply_stop (id : Nat) (peerPush : id % 4 = 3) :
    ¬ ProviderSendDirection .client id := by simp [ProviderSendDirection, peerPush]

theorem local_control_cannot_supply_reset (role : Role) (id : Nat)
    (localUni : id % 4 = if role = .client then 2 else 3) :
    ¬ ProviderReceiveDirection role id := by
  cases role <;> simp_all [ProviderReceiveDirection]

#print axioms step_provider_directions
#print axioms unidirectional_callback_direction
#print axioms bidirectional_callback_directions
#print axioms client_push_cannot_supply_stop
#print axioms local_control_cannot_supply_reset

end Http3Engine.Refinement
