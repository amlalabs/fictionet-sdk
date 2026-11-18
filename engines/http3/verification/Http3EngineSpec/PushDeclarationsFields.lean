import Http3EngineSpec.PushDeclarations
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushDeclarations.oversizedHeaders {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (row : Stream) :
    PushDeclarations c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply PushDeclarations.emit
    apply PushDeclarations.abandon
    exact valid
  · exact valid.cancelStream id .message

theorem PushDeclarations.messageData {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (row : Stream) (bytes : Bytes) :
    PushDeclarations c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · exact valid

theorem PushDeclarations.messageHeaders {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (row : Stream)
    (fields : List FieldLine) (repair : Bool) :
    PushDeclarations c (Http3Engine.messageHeaders c state id row fields repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize fields) else normalize fields) = prepared
  split
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · split
      · split
        · split
          · exact valid.cancelStream id .message
          · split
            · exact valid.cancelStream id .message
            · split <;> exact valid
        · split
          · exact valid
          · exact valid.cancelStream id .message
      · split
        · exact valid
        · exact valid.cancelStream id .message
      · exact valid

theorem PushDeclarations.attachFields {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (promise : Push) (fields : List FieldLine) :
    PushDeclarations c (match promise.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  repeat' split
  all_goals exact valid

theorem PushDeclarations.promiseFields {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    PushDeclarations c (Http3Engine.promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize preparedEq : (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
  split
  · exact valid
  · split
    · exact valid
    · split
      · exact valid.cancelStream parent .message
      · split
        · exact valid.cancelStream parent .message
        · rename_i grammar
          have grammar : ReceivingRequestFields fields c.http.mandatoryAuthority := by tauto
          generalize usableEq : decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound) = usable
          let promise : Push := { previous with
            fields := some raw
            repaired := repair
            usable := usable
            cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush state push promise with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have declared : PushDeclarations c counted := by
            apply valid.putPush push promise
            intro _ _
            refine ⟨?_, ?_, ?_⟩
            · simpa only [promise, preparedPromise, Option.getD_some, preparedEq] using grammar
            · intro unusable
              simp only [promise] at unusable ⊢
              simp [unusable]
            · intro enabled
              have admitted : PushRequest c fields ∧
                  (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
                  ∀ bound, state.sentGoaway = some bound → push < bound :=
                of_decide_eq_true (usableEq.trans enabled)
              simpa only [promise, preparedPromise, Option.getD_some, preparedEq] using admitted.1
          have attached := declared.attachFields promise fields
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none =>
              simpa only [promise, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream sid .requestCancelled
              cases foundRow : state.streams sid <;>
                simpa only [promise, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

theorem PushDeclarations.decodeFrameSection {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (row : Stream) (frame : Frame)
    (sec : Section) (excess repair : Bool) :
    PushDeclarations c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · dsimp only
      split
      · apply PushDeclarations.messageHeaders
        split <;> exact valid
      · apply PushDeclarations.promiseFields
        split <;> exact valid
      · exact valid

theorem PushDeclarations.goawayStream {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (bound id : Nat) :
    PushDeclarations c (Http3Engine.goawayStream c state bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact valid
  · split
    · split
      · exact valid.cancelStream id .requestCancelled true
      · exact valid
    · split
      · exact valid.cancelStream id .requestCancelled
      · exact valid
    · exact valid

theorem PushDeclarations.controlFrame {c : Config} {state : Connection}
    (valid : PushDeclarations c state) (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool) :
    PushDeclarations c (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true, and_false, and_true, ite_false]
  case settings entries =>
    repeat' split
    all_goals exact valid
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show PushDeclarations c { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream bound sid)
        apply PushDeclarations.emit
        split
        · apply cancelled.fold
          intro next push good
          split
          · exact good.rejectPush push
          · exact good
        · exact cancelled
  case maxPushId push =>
    repeat' split
    all_goals exact valid
  case cancelPush push =>
    split
    · exact valid
    · generalize (if c.role = .server then state.peerMaximumPush else state.sentMaximumPush) = maximum
      split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · have updated := valid.putPushSame push
              { (state.pushes push).getD { firstSeen := state.now } with cancelled := true }
              rfl rfl rfl (by simp)
            split
            · exact updated
            · exact updated.cancelStream _ .requestCancelled
  case unknown kind bytes =>
    repeat' split
    all_goals first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
  case data | headers | pushPromise => split <;> exact valid

#print axioms PushDeclarations.promiseFields
#print axioms PushDeclarations.controlFrame

end Http3Engine.Refinement
