import Http3EngineSpec

namespace Http3Engine.Refinement

/-- A consumed push identity is represented either by its retained stream
backlink or by the complement of the remaining granted permissions. -/
def PushStreamUsed (state : Connection) (push : Nat) : Prop :=
  DiscardedPush state push ∨ ((state.pushes push).getD { firstSeen := state.now }).stream ≠ none

/-- The protocol's historical list and the engine's bounded representation
answer the same identity-membership question; list ordering has no meaning. -/
def PushStreamHistory (state : Connection) (connection : Http3Spec.ConnState) : Prop :=
  ∀ push, push ∈ connection.pushStreamIds ↔ PushStreamUsed state push

theorem push_beyond_max (maximum : Option Nat) (push : Nat) :
    Http3Spec.beyondMaxPushId maximum push = true ↔
      ¬ ∃ bound, maximum = some bound ∧ push ≤ bound := by
  cases maximum <;> simp [Http3Spec.beyondMaxPushId]

theorem peerPushId_ungranted (c : Config) (state : Connection) (id push : Nat) (row : Stream)
    (connection : Http3Spec.ConnState) (found : state.streams id = some row)
    (kindPrefix : row.kind = .pushPrefix) (client : c.role = .client)
    (maximum : connection.maxPushId = state.sentMaximumPush)
    (ungranted : ¬ ∃ bound, state.sentMaximumPush = some bound ∧ push ≤ bound) :
    peerPushId c state id push = connectionError state .id ∧
    Http3Spec.Err.conn .idError ∈
      (Http3Spec.streamStep connection .awaitingPushId (.pushId push)).must := by
  have beyond := (push_beyond_max state.sentMaximumPush push).2 ungranted
  simp [peerPushId, found, kindPrefix, client, ungranted, Http3Spec.streamStep,
    maximum, beyond, Http3Spec.errIf]

theorem peerPushId_duplicate (c : Config) (state : Connection) (id push : Nat) (row : Stream)
    (connection : Http3Spec.ConnState) (found : state.streams id = some row)
    (kindPrefix : row.kind = .pushPrefix) (client : c.role = .client)
    (history : PushStreamHistory state connection) (used : PushStreamUsed state push) :
    peerPushId c state id push = connectionError state .id ∧
    Http3Spec.Err.conn .idError ∈
      (Http3Spec.streamStep connection .awaitingPushId (.pushId push)).must := by
  have member := (history push).2 used
  constructor
  · rcases used with discarded | retained
    · simp [peerPushId, found, kindPrefix, client, discarded]
    · simp [peerPushId, found, kindPrefix, client, retained]
  · simp [Http3Spec.streamStep, member, Http3Spec.errIf]

noncomputable def attachedPush (state : Connection) (id push : Nat) (row : Stream) : Connection :=
  let previous := (state.pushes push).getD { firstSeen := state.now }
  let next := putPush state push { previous with stream := some id }
  let request := (previous.fields.getD []).map fun field => field
  let request := if previous.repaired then repairFields (normalize request) else normalize request
  let next := putStream next id { row with kind := .push push, requestFields := request }
  { next with pushCount := state.pushCount + if previous.fields = none then 1 else 0 }

theorem peerPushId_fresh (c : Config) (state : Connection) (id push : Nat) (row : Stream)
    (connection : Http3Spec.ConnState) (found : state.streams id = some row)
    (kindPrefix : row.kind = .pushPrefix) (client : c.role = .client)
    (wire : VarInt push) (maximum : connection.maxPushId = state.sentMaximumPush)
    (granted : ∃ bound, state.sentMaximumPush = some bound ∧ push ≤ bound)
    (history : PushStreamHistory state connection) (fresh : ¬ PushStreamUsed state push) :
    peerPushId c state id push =
      (if ((state.pushes push).getD { firstSeen := state.now }).cancelled = true ∨
          ∃ bound, state.sentGoaway = some bound ∧ bound ≤ push then
        cancelStream c (attachedPush state id push row) id .requestCancelled
       else attachedPush state id push row) ∧
    (Http3Spec.streamStep connection .awaitingPushId (.pushId push)).must = [] ∧
    (Http3Spec.streamStep connection .awaitingPushId (.pushId push)).next =
      ({ connection with pushStreamIds := connection.pushStreamIds ++ [push] },
        .push push { method := Http3Spec.promisedMethod connection.promised push }) := by
  classical
  have discarded : ¬ DiscardedPush state push := fun h => fresh (Or.inl h)
  have absent : ((state.pushes push).getD { firstSeen := state.now }).stream = none := by
    by_contra occupied
    exact fresh (Or.inr occupied)
  have unused : push ∉ connection.pushStreamIds := fun h => fresh ((history push).1 h)
  have within : Http3Spec.beyondMaxPushId state.sentMaximumPush push = false := by
    cases value : Http3Spec.beyondMaxPushId state.sentMaximumPush push
    · rfl
    · exact False.elim (((push_beyond_max _ _).1 value) granted)
  simp [peerPushId, found, kindPrefix, client, wire, granted, discarded, absent,
    attachedPush, Http3Spec.streamStep, maximum, within, unused, Http3Spec.errIf]

#print axioms push_beyond_max
#print axioms peerPushId_ungranted
#print axioms peerPushId_duplicate
#print axioms peerPushId_fresh

end Http3Engine.Refinement
