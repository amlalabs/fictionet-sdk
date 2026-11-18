import Http3EngineSpec.PushDirection
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem PushDirection.goawayStream {c : Config} {state : Connection} (valid : PushDirection c state)
    (bound id : Nat) : PushDirection c (Http3Engine.goawayStream c state bound id) := by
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

theorem PushDirection.rejectPush {c : Config} {state : Connection} (valid : PushDirection c state)
    (push : Nat) : PushDirection c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPush push { row with cancelled := true }
      have sent : PushDirection c (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled

theorem PushDirection.controlFrame {c : Config} {state : Connection} (valid : PushDirection c state)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool) (direction : ClientPushRow c row) :
    PushDirection c (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true,
    and_false, and_true, ite_false]
  case settings entries =>
    split
    · exact valid
    · split
      · exact valid
      · split
        · exact valid
        · split
          · exact valid
          · exact valid.putStream _ _ direction
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show PushDirection c { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream bound sid)
        apply PushDirection.emit
        split
        · apply cancelled.fold
          intro next push good
          split
          · exact good.rejectPush push
          · exact good
        · exact cancelled
  case maxPushId push =>
    split
    · exact valid
    · split
      · exact valid
      · split <;> exact valid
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
          · split
            · exact valid
            · exact (valid.putPush push _).cancelStream _ .requestCancelled
  case unknown kind bytes =>
    split
    · exact valid
    · split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
  case data | headers | pushPromise => split <;> exact valid

theorem PushDirection.attachPushFields {c : Config} {state : Connection} (valid : PushDirection c state)
    (push : Push) (fields : List FieldLine) :
    PushDirection c (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  split
  · exact valid
  · split
    · exact valid
    · rename_i row located
      exact valid.putStream _ _ (valid _ row located)

theorem PushDirection.promiseFields {c : Config} {state : Connection} (valid : PushDirection c state)
    (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    PushDirection c (Http3Engine.promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize (state.pushes push).getD { firstSeen := state.now } = previous
  split
  · exact valid
  · split
    · exact valid
    · split
      · exact valid.cancelStream parent .message
      · split
        · exact valid.cancelStream parent .message
        · generalize decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound) = usable
          let row : Push := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush state push row with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have numbered : PushDirection c counted := valid
          have attached := numbered.attachPushFields row fields
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none =>
              simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream sid .requestCancelled
              cases foundRow : state.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

#print axioms PushDirection.controlFrame
#print axioms PushDirection.promiseFields

end Http3Engine.Refinement
