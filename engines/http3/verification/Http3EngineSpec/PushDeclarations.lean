import Http3EngineSpec.PushContextRun

namespace Http3Engine.Refinement

/-- Retained declarations passed the receiver's actual preparation and
grammar check. A known but unusable declaration carries cancellation;
a usable declaration passed the configured owner's push policy. -/
def KnownPromise (c : Config) (promise : Push) : Prop :=
  promise.fields ≠ none →
    ReceivingRequestFields (preparedPromise promise) c.http.mandatoryAuthority ∧
    (promise.usable = false → promise.cancelled = true) ∧
    (promise.usable = true → PushRequest c (preparedPromise promise))

def PushDeclarations (c : Config) (state : Connection) : Prop :=
  c.role = .client → ∀ push promise, state.pushes push = some promise → KnownPromise c promise

theorem initial_push_declarations (c : Config) (negotiated : Negotiated) :
    PushDeclarations c (initial c negotiated) := by
  simp [PushDeclarations, initial]

theorem KnownPromise.empty (c : Config) (promise : Push) (absent : promise.fields = none) :
    KnownPromise c promise := by
  intro present
  exact False.elim (present absent)

theorem KnownPromise.keep {c : Config} {old : Push} (valid : KnownPromise c old)
    (next : Push) (fields : next.fields = old.fields) (repair : next.repaired = old.repaired)
    (usable : next.usable = old.usable)
    (cancelled : old.cancelled = true → next.cancelled = true) : KnownPromise c next := by
  intro present
  have facts := valid (fields ▸ present)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [preparedPromise, fields, repair] using facts.1
  · intro unusable
    exact cancelled (facts.2.1 (usable ▸ unusable))
  · intro enabled
    simpa only [preparedPromise, fields, repair] using facts.2.2 (usable ▸ enabled)

theorem PushDeclarations.default {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (push : Nat) (client : c.role = .client) :
    KnownPromise c ((state.pushes push).getD { firstSeen := state.now }) := by
  cases found : state.pushes push with
  | none => exact KnownPromise.empty c _ rfl
  | some promise => exact valid client push promise found

theorem PushDeclarations.putPush {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (push : Nat) (promise : Push)
    (facts : c.role = .client → KnownPromise c promise) :
    PushDeclarations c (Http3Engine.putPush state push promise) := by
  intro client other previous found
  simp only [Http3Engine.putPush] at found
  split at found
  · cases found
    exact facts client
  · exact valid client other previous found

theorem PushDeclarations.putPushSame {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (push : Nat) (promise : Push)
    (fields : promise.fields = ((state.pushes push).getD { firstSeen := state.now }).fields)
    (repair : promise.repaired = ((state.pushes push).getD { firstSeen := state.now }).repaired)
    (usable : promise.usable = ((state.pushes push).getD { firstSeen := state.now }).usable)
    (cancelled : ((state.pushes push).getD { firstSeen := state.now }).cancelled = true →
      promise.cancelled = true) : PushDeclarations c (Http3Engine.putPush state push promise) :=
  valid.putPush push promise fun client =>
    (valid.default push client).keep promise fields repair usable cancelled

theorem PushDeclarations.emit {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    PushDeclarations c (Http3Engine.emit state lower upper) := valid

theorem PushDeclarations.emitControl {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (frame : Frame) : PushDeclarations c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem PushDeclarations.abandon {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (id : Nat) : PushDeclarations c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals exact valid

theorem PushDeclarations.cancelStream {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (error : Error) (known : Bool := false) :
    PushDeclarations c (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row _
    dsimp only
    apply PushDeclarations.emit
    cases kind : row.kind <;> dsimp only <;>
      try { apply PushDeclarations.abandon; exact valid }
    split
    · apply PushDeclarations.abandon; exact valid
    · rename_i previous found
      apply PushDeclarations.putPushSame
      · apply PushDeclarations.abandon; exact valid
      all_goals simp [found]

theorem PushDeclarations.faultResult {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    PushDeclarations c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem PushDeclarations.fold {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, PushDeclarations c next → PushDeclarations c (step next id)) :
    PushDeclarations c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id rest ih => exact ih (preserved state id valid)

theorem PushDeclarations.rejectPush {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (push : Nat) : PushDeclarations c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i previous found
    split
    · exact valid
    · have updated := valid.putPushSame push { previous with cancelled := true }
        (by simp [found]) (by simp [found]) (by simp [found]) (by simp)
      have sent : PushDeclarations c (if c.role = .server ∨ previous.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { previous with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { previous with cancelled := true }) := by
        split
        · exact updated.emitControl _
        · exact updated
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled

#print axioms initial_push_declarations
#print axioms KnownPromise.keep
#print axioms PushDeclarations.cancelStream
#print axioms PushDeclarations.rejectPush

end Http3Engine.Refinement
