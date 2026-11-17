import Http3EngineSpec.PushContextRun

namespace Http3Engine.Refinement

def BelowGoaway (goaway : Option Nat) (id : Nat) : Prop :=
  ∀ bound, goaway = some bound → id < bound

/-- An open receive half remains inside the endpoint's announced window.
Known client pushes also remain uncancelled until that half closes. -/
def WindowRow (c : Config) (pushes : Nat → Option Push) (goaway : Option Nat)
    (id : Nat) (row : Stream) : Prop :=
  row.receivingOpen = true →
    (c.role = .server → row.kind = .request → BelowGoaway goaway id) ∧
    (c.role = .client → ∀ push, row.kind = .push push →
      BelowGoaway goaway push ∧ ∀ promise, pushes push = some promise → promise.cancelled = false)

def ReceiveWindow (c : Config) (state : Connection) : Prop :=
  ∀ id row, state.streams id = some row → WindowRow c state.pushes state.sentGoaway id row

theorem initial_receive_window (c : Config) (negotiated : Negotiated) :
    ReceiveWindow c (initial c negotiated) := by
  simp [ReceiveWindow, initial]

theorem WindowRow.closed (c : Config) (pushes : Nat → Option Push) (goaway : Option Nat)
    (id : Nat) (row : Stream) (closed : row.receivingOpen = false) :
    WindowRow c pushes goaway id row := by
  intro opened
  simp [closed] at opened

theorem WindowRow.other (c : Config) (pushes : Nat → Option Push) (goaway : Option Nat)
    (id : Nat) (row : Stream) (request : row.kind ≠ .request)
    (push : ∀ push, row.kind ≠ .push push) : WindowRow c pushes goaway id row := by
  intro _
  constructor
  · intro _ kind; exact False.elim (request kind)
  · intro _ id kind; exact False.elim (push id kind)

theorem WindowRow.keep {c : Config} {pushes : Nat → Option Push} {goaway : Option Nat}
    {id : Nat} {old : Stream} (valid : WindowRow c pushes goaway id old)
    (row : Stream) (kind : row.kind = old.kind)
    (opened : row.receivingOpen = true → old.receivingOpen = true) :
    WindowRow c pushes goaway id row := by
  intro live
  simpa only [kind] using valid (opened live)

theorem ReceiveWindow.putStream {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (id : Nat) (row : Stream)
    (fresh : WindowRow c state.pushes state.sentGoaway id row) :
    ReceiveWindow c (Http3Engine.putStream state id row) := by
  intro other previous found
  simp only [Http3Engine.putStream] at found
  split at found
  · rename_i same
    cases found
    simpa only [Http3Engine.putStream, same] using fresh
  · exact valid other previous found

theorem ReceiveWindow.keep {c : Config} {state : Connection} (valid : ReceiveWindow c state)
    {id : Nat} {old : Stream} (found : state.streams id = some old)
    (row : Stream) (kind : row.kind = old.kind)
    (opened : row.receivingOpen = true → old.receivingOpen = true) :
    ReceiveWindow c (Http3Engine.putStream state id row) :=
  valid.putStream id row ((valid id old found).keep row kind opened)

theorem ReceiveWindow.emit {c : Config} {state : Connection} (valid : ReceiveWindow c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    ReceiveWindow c (Http3Engine.emit state lower upper) := valid

theorem ReceiveWindow.emitControl {c : Config} {state : Connection} (valid : ReceiveWindow c state)
    (frame : Frame) : ReceiveWindow c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem ReceiveWindow.putPushSame {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (push : Nat) (promise : Push)
    (kept : ∀ previous, state.pushes push = some previous →
      previous.cancelled = false → promise.cancelled = false) :
    ReceiveWindow c (Http3Engine.putPush state push promise) := by
  intro id row found opened
  have facts := valid id row found opened
  refine ⟨facts.1, ?_⟩
  intro client other kind
  have old := facts.2 client other kind
  refine ⟨old.1, ?_⟩
  intro previous present
  simp only [Http3Engine.putPush] at present
  split at present
  · rename_i equal
    subst other
    cases present
    obtain ⟨before, retained, _, _⟩ := (context.row found).2.1 client push kind
    exact kept before retained (old.2 before retained)
  · exact old.2 previous present

theorem ReceiveWindow.updatePush {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) {push : Nat} {previous : Push}
    (found : state.pushes push = some previous) (promise : Push)
    (kept : previous.cancelled = false → promise.cancelled = false) :
    ReceiveWindow c (Http3Engine.putPush state push promise) := by
  intro id row located opened
  have facts := valid id row located opened
  refine ⟨facts.1, ?_⟩
  intro client other kind
  have old := facts.2 client other kind
  refine ⟨old.1, ?_⟩
  intro next present
  simp only [Http3Engine.putPush] at present
  split at present
  · rename_i same
    subst other
    cases present
    exact kept (old.2 previous found)
  · exact old.2 next present

theorem ReceiveWindow.putPushClosed {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (push : Nat) (promise : Push)
    (closed : c.role = .client → ∀ id row, state.streams id = some row →
      row.kind = .push push → row.receivingOpen = false) :
    ReceiveWindow c (Http3Engine.putPush state push promise) := by
  intro id row found opened
  have facts := valid id row found opened
  refine ⟨facts.1, ?_⟩
  intro client other kind
  have old := facts.2 client other kind
  refine ⟨old.1, ?_⟩
  intro previous present
  simp only [Http3Engine.putPush] at present
  split at present
  · rename_i equal
    subst other
    have impossible := closed client id row found kind
    simp [opened] at impossible
  · exact old.2 previous present

theorem ReceiveWindow.putPushUnlinked {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state) (push : Nat) (promise : Push)
    (unlinked : ((state.pushes push).getD { firstSeen := state.now }).stream = none) :
    ReceiveWindow c (Http3Engine.putPush state push promise) := by
  apply valid.putPushClosed push promise
  intro client id row found kind
  obtain ⟨previous, retained, linked, _⟩ := (context.row found).2.1 client push kind
  simp [retained, linked] at unlinked

theorem PushContext.push_stream_unique {c : Config} {state : Connection}
    (context : PushContext c state) (client : c.role = .client)
    {push : Nat} {promise : Push} (present : state.pushes push = some promise)
    {id : Nat} (linked : promise.stream = some id) {other : Nat} {row : Stream}
    (found : state.streams other = some row) (kind : row.kind = .push push) : other = id := by
  obtain ⟨previous, retained, backlink, _⟩ := (context.row found).2.1 client push kind
  have same : previous = promise := Option.some.inj (retained.symm.trans present)
  subst previous
  exact Option.some.inj (backlink.symm.trans linked)

theorem ReceiveWindow.fold {c : Config} {state : Connection} (valid : ReceiveWindow c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, ReceiveWindow c next → ReceiveWindow c (step next id)) :
    ReceiveWindow c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id rest ih => exact ih (preserved state id valid)

#print axioms initial_receive_window
#print axioms ReceiveWindow.putPushSame
#print axioms ReceiveWindow.putPushClosed
#print axioms PushContext.push_stream_unique

end Http3Engine.Refinement
