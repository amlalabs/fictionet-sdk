import Http3EngineSpec.ReceiveWindowSending
import Http3EngineSpec.RequestGoaway

namespace Http3Engine.Refinement

theorem ReceiveWindow.sendGoaway {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (encoding : EncodingState state)
    (bound : Nat) (allowed : CanGoaway c state bound) :
    ReceiveWindow c (Http3Engine.sendGoaway c state bound) := by
  classical
  let announced := Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)
  have streams : announced.streams = state.streams := by
    unfold announced Http3Engine.emitControl
    split <;> rfl
  have pushes : announced.pushes = state.pushes := by
    unfold announced Http3Engine.emitControl
    split <;> rfl
  have goaway : announced.sentGoaway = some bound := by
    unfold announced Http3Engine.emitControl
    split <;> rfl
  unfold Http3Engine.sendGoaway
  change ReceiveWindow c (if c.role = .client then _ else _)
  split
  · rename_i client
    let step := fun next push => if bound ≤ push then Http3Engine.rejectPush c next push else next
    have startContext : PushContext c announced := by
      apply PushContext.emitControl
      exact context
    have startActive : ActivePushes announced := by
      intro id row push promise found opened kind present
      exact valid.activePushes client id row push promise (streams ▸ found) opened kind (pushes ▸ present)
    have startWithin : PushesWithin bound state.pushIds announced := by
      intro id row push found _ kind
      obtain ⟨promise, present, _, _⟩ := (context.row (streams ▸ found)).2.1 client push kind
      exact Or.inr ((encoding.pushCatalog push).2 ⟨promise, present⟩)
    have result := push_goaway_fold client bound state.pushIds startContext startActive startWithin
    have finalBound : (state.pushIds.foldl step announced).sentGoaway = some bound := by
      rw [fold_sent_goaway step state.pushIds announced, goaway]
      intro next push
      dsimp only [step]
      split
      · exact reject_sent_goaway c next push
      · rfl
    change ReceiveWindow c (state.pushIds.foldl step announced)
    intro id row found opened
    constructor
    · intro server
      simp [client] at server
    · intro _ push kind
      have below : push < bound := by
        rcases result.2 id row push found opened kind with below | impossible
        · exact below
        · cases impossible
      constructor
      · intro maximum announcedBound
        rw [finalBound] at announcedBound
        cases announcedBound
        exact below
      · exact fun promise present => result.1 id row push promise found opened kind present
  · rename_i notClient
    have server : c.role = .server := by cases roleEq : c.role <;> simp_all
    let step := fun (next : Connection) (id : Nat) => match next.streams id with
      | some row => if row.kind = Kind.request ∧ bound ≤ id ∧ row.processed = false then
          Http3Engine.cancelStream c next id .requestRejected true else next
      | none => next
    have startWithin : RequestsWithin bound state.streamIds announced := by
      intro id row found _ _
      exact Or.inr ((encoding.streamCatalog id).2 ⟨row, streams ▸ found⟩)
    have startProcessed : ProcessedWithin bound announced := by
      intro id row found _ kind processed
      exact allowed.2.2.2.2.1 server id row (streams ▸ found) kind processed
    have result := request_goaway_fold c bound state.streamIds startWithin startProcessed
    have finalBound : (state.streamIds.foldl step announced).sentGoaway = some bound := by
      rw [fold_sent_goaway step state.streamIds announced, goaway]
      intro next id
      dsimp only [step]
      split
      · split
        · exact cancel_sent_goaway c next id .requestRejected true
        · rfl
      · rfl
    change ReceiveWindow c (state.streamIds.foldl step announced)
    intro id row found opened
    constructor
    · intro _ kind maximum announcedBound
      have below : id < bound := by
        rcases result id row found opened kind with below | impossible
        · exact below
        · cases impossible
      rw [finalBound] at announcedBound
      cases announcedBound
      exact below
    · intro client
      exact False.elim (notClient client)

#print axioms ReceiveWindow.sendGoaway

end Http3Engine.Refinement
