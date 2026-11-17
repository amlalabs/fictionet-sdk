import Http3EngineSpec.PushHistory

namespace Http3Engine.Refinement

/-- Retained stream attachments still own their granted push permission.
Actual retirement removes the attachment and permission together. -/
def LinkedPermission (state : Connection) : Prop :=
  ∀ push previous, state.pushes push = some previous → previous.stream ≠ none → push ∈ state.pushPermissions

theorem initial_linked_permission (c : Config) (negotiated : Negotiated) :
    LinkedPermission (initial c negotiated) := by simp [LinkedPermission, initial]

theorem LinkedPermission.putPush {state : Connection} (valid : LinkedPermission state)
    (push : Nat) (next : Push) (permitted : next.stream ≠ none → push ∈ state.pushPermissions) :
    LinkedPermission (Http3Engine.putPush state push next) := by
  intro other previous found linked
  simp only [Http3Engine.putPush] at found
  split at found
  · rename_i equal
    subst other
    cases found
    exact permitted linked
  · exact valid other previous found linked

theorem LinkedPermission.default {state : Connection} (valid : LinkedPermission state)
    (push : Nat) (linked : ((state.pushes push).getD { firstSeen := state.now }).stream ≠ none) :
    push ∈ state.pushPermissions := by
  cases found : state.pushes push with
  | none => simp [found] at linked
  | some previous => exact valid push previous found (by simpa [found] using linked)

theorem LinkedPermission.putPushSame {state : Connection} (valid : LinkedPermission state)
    (push : Nat) (next : Push)
    (stream : next.stream = ((state.pushes push).getD { firstSeen := state.now }).stream) :
    LinkedPermission (Http3Engine.putPush state push next) :=
  valid.putPush push next (fun linked => valid.default push (stream ▸ linked))

theorem LinkedPermission.putPushCompatible {state : Connection} (valid : LinkedPermission state)
    (push : Nat) (next : Push)
    (stream : ((state.pushes push).getD { firstSeen := state.now }).stream = none ∨
      next.stream = ((state.pushes push).getD { firstSeen := state.now }).stream)
    (fresh : ((state.pushes push).getD { firstSeen := state.now }).stream = none →
      next.stream ≠ none → push ∈ state.pushPermissions) :
    LinkedPermission (Http3Engine.putPush state push next) := by
  apply valid.putPush push next
  intro linked
  rcases stream with absent | same
  · exact fresh absent linked
  · exact valid.default push (same ▸ linked)

theorem LinkedPermission.retirePush {state : Connection} (valid : LinkedPermission state) (push : Nat) :
    LinkedPermission (Http3Engine.retirePush state push) := by
  intro other previous found linked
  simp only [Http3Engine.retirePush] at found
  split at found
  · cases found
  · rename_i different
    exact List.mem_filter.mpr ⟨valid other previous found linked, by simpa using different⟩

theorem LinkedPermission.increasePush {state : Connection} (valid : LinkedPermission state) (maximum : Nat) :
    LinkedPermission (Http3Engine.increasePush state maximum) := by
  intro push previous found linked
  exact List.mem_append_left _ (valid push previous found linked)

theorem LinkedPermission.not_discarded {state : Connection} (valid : LinkedPermission state)
    {push : Nat} {previous : Push} (found : state.pushes push = some previous)
    (linked : previous.stream ≠ none) : ¬ DiscardedPush state push := by
  intro discarded
  exact discarded.2 (valid push previous found linked)

#print axioms LinkedPermission.putPushCompatible
#print axioms LinkedPermission.retirePush
#print axioms LinkedPermission.not_discarded

end Http3Engine.Refinement
