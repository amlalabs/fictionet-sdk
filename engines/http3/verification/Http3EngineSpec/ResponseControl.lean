import Http3EngineSpec.ResponseInvariant
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem ResponseState.putPush {state : Connection} (valid : ResponseState state)
    (push : Nat) (row : Push) : ResponseState (Http3Engine.putPush state push row) := valid

theorem ResponseState.fold {state : Connection} (valid : ResponseState state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, ResponseState next → ResponseState (step next id)) :
    ResponseState (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

theorem ResponseState.goawayStream {state : Connection} (valid : ResponseState state)
    (c : Config) (bound id : Nat) : ResponseState (Http3Engine.goawayStream c state bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact valid
  · split
    · split
      · exact valid.cancelStream c id .requestCancelled true
      · exact valid
    · split
      · exact valid.cancelStream c id .requestCancelled
      · exact valid
    · exact valid

theorem ResponseState.rejectPush {state : Connection} (valid : ResponseState state)
    (c : Config) (push : Nat) : ResponseState (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPush push { row with cancelled := true }
      have sent : ResponseState (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream c _ .requestCancelled

theorem ResponseState.controlFrame {state : Connection} (valid : ResponseState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool)
    (declaration : CheckedReceiving row) :
    ResponseState (Http3Engine.controlFrame c state id row frame duplicates) := by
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
          · apply valid.putStream
            exact declaration
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show ResponseState { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream c bound sid)
        apply ResponseState.emit
        split
        · apply cancelled.fold
          intro next push good
          split
          · exact good.rejectPush c push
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
            · exact (valid.putPush push _).cancelStream c _ .requestCancelled
  case unknown kind bytes =>
    split
    · exact valid
    · split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
  case data | headers | pushPromise => split <;> exact valid

theorem ResponseState.attachPushFields {state : Connection} (valid : ResponseState state)
    (push : Push) (fields : List FieldLine)
    (methods : ∀ id row, push.stream = some id → state.streams id = some row →
      (values row.requestFields ":method").head? = none ∨
      (values row.requestFields ":method").head? = (values fields ":method").head?) :
    ResponseState (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  split
  · exact valid
  · rename_i id found
    split
    · exact valid
    · rename_i row located
      apply valid.putStream
      exact (valid id row located).reveal _ rfl rfl rfl rfl (methods id row found located)

theorem ResponseState.promiseFields {state : Connection} (valid : ResponseState state)
    (c : Config) (parent push : Nat) (raw : List FieldLine) (repair : Bool)
    (context : PushContext c state) (client : c.role = .client) :
    ResponseState (Http3Engine.promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize preparedEq : (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
  split
  · exact valid
  · split
    · exact valid
    · rename_i same
      split
      · exact valid.cancelStream c parent .message
      · split
        · exact valid.cancelStream c parent .message
        · generalize decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound) = usable
          let row : Push := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush state push row with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have numbered : ResponseState counted := valid
          have attached := numbered.attachPushFields row fields (by
            intro sid current linked located
            have originalLink : ((state.pushes push).getD { firstSeen := state.now }).stream = some sid := by
              simpa only [row, previousEq] using linked
            have originalFound : state.streams sid = some current := located
            have unchanged := context.linked_method_reveal client push sid current raw repair originalLink originalFound
              (by simpa only [previousEq] using same)
            simpa only [preparedEq] using unchanged)
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none =>
              simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream c sid .requestCancelled
              cases foundRow : state.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

#print axioms ResponseState.controlFrame
#print axioms ResponseState.promiseFields

end Http3Engine.Refinement
