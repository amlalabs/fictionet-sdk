import Http3EngineSpec.ReceiveWindow

namespace Http3Engine.Refinement

def ClosedPush (state : Connection) (push : Nat) : Prop :=
  ∀ id row, state.streams id = some row → row.kind = .push push → row.receivingOpen = false

def WindowOutside (c : Config) (state : Connection) (except : Nat) : Prop :=
  ∀ id row, state.streams id = some row → id ≠ except →
    WindowRow c state.pushes state.sentGoaway id row

theorem ReceiveWindow.outside {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) : WindowOutside c state id := by
  intro other row found _
  exact valid other row found

theorem WindowOutside.putClosed {c : Config} {state : Connection} {id : Nat}
    (valid : WindowOutside c state id) (row : Stream) (closed : row.receivingOpen = false) :
    ReceiveWindow c (Http3Engine.putStream state id row) := by
  intro other previous found
  simp only [Http3Engine.putStream] at found
  split at found
  · cases found
    exact WindowRow.closed c _ _ other row closed
  · rename_i different
    exact valid other previous found different

theorem WindowOutside.putStream {c : Config} {state : Connection} {id : Nat}
    (valid : WindowOutside c state id) (row : Stream) :
    WindowOutside c (Http3Engine.putStream state id row) id := by
  intro other previous found different
  simp only [Http3Engine.putStream, different, ite_false] at found
  exact valid other previous found different

theorem ReceiveWindow.putPushOutside {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (push : Nat) (promise : Push) {previous : Push} (present : state.pushes push = some previous)
    {id : Nat} (linked : previous.stream = some id) :
    WindowOutside c (Http3Engine.putPush state push promise) id := by
  intro other row found different opened
  have facts := valid other row found opened
  refine ⟨facts.1, ?_⟩
  intro client number kind
  by_cases same : number = push
  · subst number
    exact False.elim (different (context.push_stream_unique client present linked found kind))
  · have old := facts.2 client number kind
    refine ⟨old.1, ?_⟩
    intro next retained
    simp only [Http3Engine.putPush, same, ite_false] at retained
    exact old.2 next retained

theorem ClosedPush.closeRow {c : Config} {state : Connection} (context : PushContext c state)
    (client : c.role = .client) {id push : Nat} {old : Stream}
    (found : state.streams id = some old) (kind : old.kind = .push push)
    (row : Stream) (closed : row.receivingOpen = false) :
    ClosedPush (Http3Engine.putStream state id row) push := by
  obtain ⟨promise, retained, linked, _⟩ := (context.row found).2.1 client push kind
  intro other previous present sameKind
  simp only [Http3Engine.putStream] at present
  split at present
  · cases present
    exact closed
  · rename_i different
    exact False.elim (different (context.push_stream_unique client retained linked present sameKind))

theorem ClosedPush.keep {state : Connection} {push : Nat} (valid : ClosedPush state push)
    {id : Nat} {old : Stream} (found : state.streams id = some old)
    (row : Stream) (kind : row.kind = old.kind)
    (closed : old.receivingOpen = false → row.receivingOpen = false) :
    ClosedPush (Http3Engine.putStream state id row) push := by
  intro other previous present sameKind
  simp only [Http3Engine.putStream] at present
  split at present
  · cases present
    exact closed (valid id old found (kind ▸ sameKind))
  · exact valid other previous present sameKind

theorem ClosedPush.abandon {state : Connection} {push : Nat} (valid : ClosedPush state push)
    (c : Config) (id : Nat) : ClosedPush (Http3Engine.abandon c state id) push := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · apply ClosedPush.keep valid found
      · rfl
      · exact fun closed => closed

theorem ReceiveWindow.abandon {c : Config} {state : Connection} (valid : ReceiveWindow c state)
    (id : Nat) : ReceiveWindow c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · apply ReceiveWindow.keep valid found
      · rfl
      · exact fun opened => opened

theorem WindowOutside.cancelStream {c : Config} {state : Connection} {id : Nat}
    (valid : WindowOutside c state id) (context : PushContext c state)
    (error : Error) (known : Bool := false) :
    ReceiveWindow c (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · rename_i absent
    intro other previous found
    apply valid other previous found
    intro same
    subst other
    simp [absent] at found
  · rename_i row found
    let updated : Stream := { row with
      receivingOpen := false
      sendingOpen := false
      pending := []
      cancellationNotified := true
      peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
        (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
         then Error.requestCancelled else error) == .requestRejected) }
    have changed : ReceiveWindow c (Http3Engine.abandon c (Http3Engine.putStream state id updated) id) :=
      (valid.putClosed updated rfl).abandon id
    dsimp only
    apply ReceiveWindow.emit
    cases kind : row.kind <;> dsimp only <;>
      try { simpa only [updated, kind] using changed }
    split
    · simpa only [updated, kind] using changed
    · apply ReceiveWindow.putPushClosed
      · simpa only [updated, kind] using changed
      · intro client
        have closed := (ClosedPush.closeRow context client found kind updated rfl).abandon c id
        simpa only [ClosedPush, updated, kind] using closed

theorem ReceiveWindow.cancelStream {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    ReceiveWindow c (Http3Engine.cancelStream c state id error known) :=
  (valid.outside id).cancelStream context error known

theorem ReceiveWindow.faultResult {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    ReceiveWindow c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream context id _

#print axioms ClosedPush.closeRow
#print axioms ReceiveWindow.abandon
#print axioms ReceiveWindow.cancelStream

end Http3Engine.Refinement
