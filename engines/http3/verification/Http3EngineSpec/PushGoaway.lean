import Http3EngineSpec.CancellationRows
import Http3EngineSpec.QueueInvariant

namespace Http3Engine.Refinement

def ActivePushes (state : Connection) : Prop :=
  ∀ id row push promise, state.streams id = some row → row.receivingOpen = true →
    row.kind = .push push → state.pushes push = some promise → promise.cancelled = false

theorem ReceiveWindow.activePushes {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (client : c.role = .client) : ActivePushes state := by
  intro id row push promise found opened kind present
  exact ((valid id row found opened).2 client push kind).2 promise present

theorem rejected_push_closed {c : Config} {state : Connection}
    (context : PushContext c state) (active : ActivePushes state) (client : c.role = .client)
    (push : Nat) {id : Nat} {row : Stream}
    (found : (Http3Engine.rejectPush c state push).streams id = some row)
    (opened : row.receivingOpen = true) (kind : row.kind = .push push) : False := by
  have before := reject_open_before c state push found opened
  obtain ⟨promise, present, linked, _⟩ := (context.row before).2.1 client push kind
  have uncancelled := active id row push promise before opened kind present
  simp only [Http3Engine.rejectPush, present, uncancelled, Bool.false_eq_true, ↓reduceIte,
    linked, client] at found
  have closed := cancel_receiving_closed c _ id .requestCancelled false row found
  simp [opened] at closed

theorem reject_other_push {c : Config} {state : Connection}
    (context : PushContext c state) (client : c.role = .client) (push other : Nat)
    (different : other ≠ push) :
    (Http3Engine.rejectPush c state push).pushes other = state.pushes other := by
  unfold Http3Engine.rejectPush
  split
  · rfl
  · rename_i previous present
    split
    · rfl
    · dsimp only
      cases linked : previous.stream with
      | none => simp [emitControl_pushes, Http3Engine.putPush, different]
      | some id =>
        simp only [client, reduceCtorEq, Option.some_ne_none, or_self, ↓reduceIte]
        rw [cancel_other_push c _ id other .requestCancelled false]
        · simp [Http3Engine.putPush, different]
        · intro row found
          have actual : row.kind = .push push := (context.reference client present linked).2 row found
          simp [actual, Ne.symm different]

theorem ActivePushes.rejectPush {c : Config} {state : Connection}
    (active : ActivePushes state) (context : PushContext c state) (client : c.role = .client)
    (push : Nat) : ActivePushes (Http3Engine.rejectPush c state push) := by
  intro id row other promise found opened kind present
  by_cases same : other = push
  · subst other
    exact False.elim (rejected_push_closed context active client push found opened kind)
  · have previous := reject_open_before c state push found opened
    rw [reject_other_push context client push other same] at present
    exact active id row other promise previous opened kind present

def PushesWithin (bound : Nat) (pending : List Nat) (state : Connection) : Prop :=
  ∀ id row push, state.streams id = some row → row.receivingOpen = true →
    row.kind = .push push → push < bound ∨ push ∈ pending

theorem push_goaway_fold {c : Config} (client : c.role = .client) (bound : Nat)
    (ids : List Nat) {state : Connection} (context : PushContext c state)
    (active : ActivePushes state) (within : PushesWithin bound ids state) :
    ActivePushes (ids.foldl (fun next push => if bound ≤ push then Http3Engine.rejectPush c next push else next) state) ∧
    PushesWithin bound [] (ids.foldl
      (fun next push => if bound ≤ push then Http3Engine.rejectPush c next push else next) state) := by
  induction ids generalizing state with
  | nil => exact ⟨active, within⟩
  | cons push rest ih =>
    simp only [List.foldl_cons]
    split
    · rename_i covered
      apply ih (context.rejectPush push) (active.rejectPush context client push)
      intro id row other found opened kind
      have prior := within id row other (reject_open_before c state push found opened) opened kind
      rcases prior with below | member
      · exact Or.inl below
      · rcases List.mem_cons.mp member with same | tail
        · subst other
          exact False.elim (rejected_push_closed context active client push found opened kind)
        · exact Or.inr tail
    · rename_i uncovered
      apply ih context active
      intro id row other found opened kind
      rcases within id row other found opened kind with below | member
      · exact Or.inl below
      · rcases List.mem_cons.mp member with same | tail
        · subst other
          exact Or.inl (by omega)
        · exact Or.inr tail

#print axioms rejected_push_closed
#print axioms reject_other_push
#print axioms push_goaway_fold

end Http3Engine.Refinement
