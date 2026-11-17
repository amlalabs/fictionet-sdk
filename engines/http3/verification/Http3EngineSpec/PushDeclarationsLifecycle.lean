import Http3EngineSpec.PushDeclarationsFields

namespace Http3Engine.Refinement

theorem PushDeclarations.retirePush {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (push : Nat) :
    PushDeclarations c (Http3Engine.retirePush state push) := by
  intro client other previous found
  simp only [Http3Engine.retirePush] at found
  split at found
  · cases found
  · exact valid client other previous found

theorem PushDeclarations.afterSendSection {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (sec : Section) :
    PushDeclarations c (Http3Engine.afterSendSection c state id sec) := by
  unfold Http3Engine.afterSendSection
  split
  · exact valid
  · split <;> exact valid

theorem PushDeclarations.receiveEncoder {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (instruction : EncoderInstr) :
    PushDeclarations c (Http3Engine.receiveEncoder c state id instruction) := by
  unfold Http3Engine.receiveEncoder
  split
  · exact valid
  · split <;> exact valid

theorem PushDeclarations.receiveDecoder {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (instruction : DecoderInstr) :
    PushDeclarations c (Http3Engine.receiveDecoder state id instruction) := by
  unfold Http3Engine.receiveDecoder
  split
  · exact valid
  · split <;> exact valid

theorem PushDeclarations.flushFeedback {c : Config} {state : Connection} (valid : PushDeclarations c state) :
    PushDeclarations c (Http3Engine.flushFeedback state) := by
  unfold Http3Engine.flushFeedback
  split
  · exact valid
  · split
    · dsimp only
      split <;> exact valid
    · exact valid

theorem PushDeclarations.feedbackOne {c : Config} {state next : Connection}
    (valid : PushDeclarations c state) (instruction : DecoderInstr)
    (accepted : Http3Engine.feedbackOne state instruction = some next) : PushDeclarations c next := by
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

theorem PushDeclarations.requestStartup {c : Config} {state : Connection}
    (valid : PushDeclarations c state) : PushDeclarations c (Http3Engine.requestStartup state) := by
  unfold Http3Engine.requestStartup
  repeat' split
  all_goals exact valid

theorem PushDeclarations.startup {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (kind : Critical) (id : Nat) :
    PushDeclarations c (Http3Engine.startup c state kind id) := by
  cases kind <;> exact valid

theorem PushDeclarations.startupFailed {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (reason : Http3Stream.OpenFailure) :
    PushDeclarations c (Http3Engine.startupFailed state reason) := by
  cases reason <;> exact valid

theorem PushDeclarations.allocate {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (direction : Http3Stream.Direction) : PushDeclarations c (Http3Engine.allocate state direction) := by
  cases direction <;> exact valid

theorem PushDeclarations.allocationComplete {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (request : Http3Stream.OpenRequest) (id : Nat) :
    PushDeclarations c (Http3Engine.allocationComplete state request id) := by
  unfold Http3Engine.allocationComplete
  cases request.direction <;> exact valid

theorem PushDeclarations.allocationFailed {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (request : Http3Stream.OpenRequest) (reason : Http3Stream.OpenFailure) :
    PushDeclarations c (Http3Engine.allocationFailed state request reason) := by
  unfold Http3Engine.allocationFailed
  cases request.direction <;> exact valid

theorem PushDeclarations.abandonAllocation {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (direction : Http3Stream.Direction) (id : Nat) :
    PushDeclarations c (Http3Engine.abandonAllocation state direction id) := by
  cases direction <;> exact valid

theorem PushDeclarations.earlyOutcome {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (accepted : Bool) :
    PushDeclarations c (Http3Engine.earlyOutcome c state accepted) := by
  unfold Http3Engine.earlyOutcome
  repeat' split
  all_goals exact valid

theorem PushDeclarations.earlyRestarted (c : Config) (state : Connection) (epoch : Nat) :
    PushDeclarations c (Http3Engine.earlyRestarted c state epoch) := by
  simp [PushDeclarations, Http3Engine.earlyRestarted, initial]

theorem PushDeclarations.peerOpen {c : Config} {state : Connection} (valid : PushDeclarations c state)
    (id : Nat) : PushDeclarations c (Http3Engine.peerOpen c state id) := by
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = parity
  split
  · exact valid
  · split
    · exact valid
    · split
      · split
        · apply PushDeclarations.cancelStream; exact valid
        · exact valid
      · exact valid

theorem PushDeclarations.peerPrefix {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id kind : Nat) (stop : Bool) :
    PushDeclarations c (Http3Engine.peerPrefix c state id kind stop) := by
  unfold Http3Engine.peerPrefix
  repeat' split
  all_goals exact valid

theorem PushDeclarations.peerPushId {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id push : Nat) :
    PushDeclarations c (Http3Engine.peerPushId c state id push) := by
  classical
  unfold Http3Engine.peerPushId
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · split
      · exact valid
      · dsimp only
        generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
        split
        · exact valid
        · have updated := valid.putPushSame push { previous with stream := some id }
            (by simp [previousEq]) (by simp [previousEq]) (by simp [previousEq]) (by simp [previousEq])
          have counted : PushDeclarations c
              { Http3Engine.putStream (Http3Engine.putPush state push { previous with stream := some id }) id
                { row with kind := .push push, requestFields := if previous.repaired then repairFields (normalize ((previous.fields.getD []).map fun f => f)) else normalize ((previous.fields.getD []).map fun f => f) }
                with pushCount := state.pushCount + if previous.fields = none then 1 else 0 } := updated
          split
          · exact counted.cancelStream id .requestCancelled
          · exact counted

#print axioms PushDeclarations.feedbackOne
#print axioms PushDeclarations.earlyRestarted
#print axioms PushDeclarations.peerPushId

end Http3Engine.Refinement
