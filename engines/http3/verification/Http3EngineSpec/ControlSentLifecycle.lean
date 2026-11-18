import Http3EngineSpec.ControlSent

namespace Http3Engine.Refinement

/-- Control rows never retire (`Retirable`), so the local control row stays. -/
theorem ControlSent.retireStream {c : Config} {state : Connection} (valid : ControlSent c state)
    {id : Nat} (ready : Retirable c state id) : ControlSent c (Http3Engine.retireStream state id) := by
  obtain ⟨row, found, _, _, _, notControl, _⟩ := ready
  refine ⟨?_, ?_, valid.2.2⟩
  · intro other present located
    simp only [Http3Engine.retireStream] at located
    split at located
    · cases located
    · exact valid.row located
  · intro chosen opened
    obtain ⟨current, located, control, settings⟩ := valid.local opened
    by_cases same : chosen = id
    · subst chosen
      rw [found] at located
      cases located
      exact absurd control notControl
    · exact ⟨current, by simp [Http3Engine.retireStream, same, located], control, settings⟩

theorem ControlSent.afterSendSection (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (sec : Section) : ControlSent c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem ControlSent.receiveEncoder (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (instruction : EncoderInstr) :
    ControlSent c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem ControlSent.receiveDecoder {c : Config} {state : Connection} (valid : ControlSent c state)
    (id : Nat) (instruction : DecoderInstr) : ControlSent c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem ControlSent.flushFeedback {c : Config} {state : Connection} (valid : ControlSent c state) :
    ControlSent c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem ControlSent.feedbackOne {c : Config} {state next : Connection} (valid : ControlSent c state)
    (instruction : DecoderInstr) (accepted : Http3Engine.feedbackOne state instruction = some next) :
    ControlSent c next := by
  unfold Http3Engine.feedbackOne at accepted
  cases opened : state.localDecoder with
  | none => simp [opened] at accepted
  | some id =>
    simp only [opened, bind, Option.bind_some] at accepted
    cases instruction
    case insertCountIncrement amount =>
      simp only at accepted
      split at accepted
      · cases accepted
      · cases accepted; exact valid
    all_goals
      simp only [Option.bind] at accepted
      split at accepted
      · cases accepted
      · rename_i item found
        rcases item with ⟨owed, required⟩
        simp only at accepted
        split at accepted
        · cases accepted
        · cases accepted; exact valid

theorem ControlSent.requestCritical {c : Config} {state : Connection} (valid : ControlSent c state)
    (kind : Critical) : ControlSent c (Http3Engine.requestCritical state kind) := valid

theorem ControlSent.requestStartup {c : Config} {state : Connection} (valid : ControlSent c state) :
    ControlSent c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  split
  · exact valid
  · split <;> exact valid

/-- The control stream opens with SETTINGS queued as its first frame, and
its row records that. QPACK stream rows are fresh. -/
theorem ControlSent.startup (c : Config) {state : Connection} (valid : ControlSent c state)
    (kind : Critical) {id : Nat} (absent : state.streams id = none) :
    ControlSent c (Http3Engine.startup c state kind id) := by
  cases kind
  · unfold Http3Engine.startup
    refine ⟨?_, ?_, valid.2.2⟩
    · intro other present located
      simp only [Http3Engine.putStream] at located
      split at located
      · cases located
        simp [ControlRow]
      · exact valid.row located
    · intro chosen opened
      simp only [Http3Engine.putStream, Option.some.injEq] at opened
      subst chosen
      exact ⟨_, put_found _ _ _, rfl, rfl⟩
  · unfold Http3Engine.startup
    apply ControlSent.emit
    have opened : ControlSent c { state with opening := none, localEncoder := some id } := valid
    exact opened.fresh absent _ (by simp [ControlRow])
  · unfold Http3Engine.startup
    apply ControlSent.emit
    have opened : ControlSent c { state with opening := none, localDecoder := some id } := valid
    exact opened.fresh absent _ (by simp [ControlRow])

theorem ControlSent.startupFailed {c : Config} {state : Connection} (valid : ControlSent c state)
    (reason : Http3Stream.OpenFailure) : ControlSent c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem ControlSent.allocate {c : Config} {state : Connection} (valid : ControlSent c state)
    (direction : Http3Stream.Direction) : ControlSent c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem ControlSent.allocationComplete {c : Config} {state : Connection} (valid : ControlSent c state)
    (request : Http3Stream.OpenRequest) (id : Nat) :
    ControlSent c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem ControlSent.allocationFailed {c : Config} {state : Connection} (valid : ControlSent c state)
    (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    ControlSent c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem ControlSent.abandonAllocation {c : Config} {state : Connection} (valid : ControlSent c state)
    (direction : Http3Stream.Direction) (id : Nat) :
    ControlSent c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem ControlSent.earlyOutcome (c : Config) {state : Connection} (valid : ControlSent c state)
    (accepted : Bool) (client : c.role = .client) :
    ControlSent c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  split
  · refine ⟨valid.1, valid.2.1, fun server _ => ?_⟩
    rw [client] at server
    cases server
  · split <;> exact valid

theorem ControlSent.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    ControlSent c (Http3Engine.earlyRestarted c state epoch) :=
  ⟨by simp [Http3Engine.earlyRestarted, initial], by simp [Http3Engine.earlyRestarted, initial],
    fun _ accepted => by simp [Http3Engine.earlyRestarted, initial] at accepted⟩

theorem ControlSent.peerOpen (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) : ControlSent c (Http3Engine.peerOpen c state id) := by
  classical
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = initiator
  split
  · exact valid.connectionError _
  · rename_i fresh
    have absent : state.streams id = none := by
      by_contra present
      exact fresh (Or.inl present)
    split
    · exact valid.connectionError _
    · split
      · split
        · apply ControlSent.cancelStream
          exact valid.fresh absent _ (by simp [ControlRow])
        · exact valid.fresh absent _ (by simp [ControlRow])
      · exact valid.fresh absent _ (by simp [ControlRow])

theorem ControlSent.peerPrefix (c : Config) {state : Connection} (valid : ControlSent c state)
    (id kind : Nat) (stopUnknown : Bool) :
    ControlSent c (Http3Engine.peerPrefix c state id kind stopUnknown) := by
  classical
  unfold Http3Engine.peerPrefix
  split
  · exact valid.connectionError _
  · rename_i row found
    split
    · exact valid.connectionError _
    · rename_i typed
      have kindPrefix : row.kind = .prefix := Classical.not_not.mp typed
      have closed : row.sendingOpen = false := (valid.row found).2 kindPrefix
      have other : row.kind ≠ .control := by rw [kindPrefix]; decide
      split
      · split
        · exact valid.connectionError _
        · exact valid.replace found other _ (by simp [ControlRow, closed])
      · split
        · exact valid.connectionError _
        · exact valid.replace found other _ (by simp [ControlRow])
      · split
        · exact valid.connectionError _
        · exact valid.replace found other _ (by simp [ControlRow])
      · split
        · exact valid.connectionError _
        · exact valid.replace found other _ (by simp [ControlRow])
      · exact (valid.replace found other _ (by simp [ControlRow])).emit _ _

theorem ControlSent.peerPushId (c : Config) {state : Connection} (valid : ControlSent c state)
    (id push : Nat) : ControlSent c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid.connectionError _
  · rename_i row found
    split
    · exact valid.connectionError _
    · rename_i typed
      have kindPrefix : row.kind = .pushPrefix := by tauto
      have other : row.kind ≠ .control := by rw [kindPrefix]; decide
      split
      · exact valid.connectionError _
      · dsimp only
        split
        · exact valid.connectionError _
        · have pushed := valid.putPush push { (state.pushes push).getD { firstSeen := state.now } with stream := some id }
          split
          · apply ControlSent.cancelStream
            exact pushed.replace found other _ (by simp [ControlRow])
          · exact pushed.replace found other _ (by simp [ControlRow])

#print axioms ControlSent.startup
#print axioms ControlSent.peerPrefix
#print axioms ControlSent.peerPushId

end Http3Engine.Refinement
