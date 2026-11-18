import Http3EngineSpec.ReceivingInvariant
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem ReceivingState.putPush {state : Connection} (valid : ReceivingState state)
    (push : Nat) (row : Push) : ReceivingState (Http3Engine.putPush state push row) := valid

theorem ReceivingState.fold {state : Connection} (valid : ReceivingState state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, ReceivingState next → ReceivingState (step next id)) :
    ReceivingState (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

theorem ReceivingState.goawayStream {state : Connection} (valid : ReceivingState state)
    (c : Config) (bound id : Nat) : ReceivingState (Http3Engine.goawayStream c state bound id) := by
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

theorem ReceivingState.rejectPush {state : Connection} (valid : ReceivingState state)
    (c : Config) (push : Nat) : ReceivingState (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPush push { row with cancelled := true }
      have sent : ReceivingState (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream c _ .requestCancelled

theorem ReceivingState.controlFrame {state : Connection} (valid : ReceivingState state)
    (c : Config) (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool)
    (declaration : ReceivedDeclaration row) :
    ReceivingState (Http3Engine.controlFrame c state id row frame duplicates) := by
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
      · have cancelled := (show ReceivingState { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream c bound sid)
        apply ReceivingState.emit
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
    · split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid (valid.connectionError _)
  case data | headers | pushPromise => split <;> exact valid

theorem ReceivingState.attachPushFields {state : Connection} (valid : ReceivingState state)
    (push : Push) (fields : List FieldLine) :
    ReceivingState (match push.stream with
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
      exact valid id row located

theorem ReceivingState.promiseFields {state : Connection} (valid : ReceivingState state)
    (c : Config) (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    ReceivingState (Http3Engine.promiseFields c state parent push raw repair) := by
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
      · exact valid.cancelStream c parent .message
      · split
        · exact valid.cancelStream c parent .message
        · generalize decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound) = usable
          let row : Push := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush state push row with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have numbered : ReceivingState counted := valid
          have attached := numbered.attachPushFields row fields
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none =>
              simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream c sid .requestCancelled
              cases foundRow : state.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

#print axioms ReceivingState.controlFrame
#print axioms ReceivingState.promiseFields

end Http3Engine.Refinement
