import Http3EngineSpec.PushCompletion
import Http3EngineSpec.UnknownInput

namespace Http3Engine.Refinement

theorem DeliveredBy.attachPushFields {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (push : Push) (fields : List FieldLine) :
    DeliveredBy known (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  repeat' split
  all_goals exact valid

theorem DeliveredBy.promiseFields {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (parent push : Nat)
    (raw : List FieldLine) (repair : Bool) :
    DeliveredBy known (Http3Engine.promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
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
          let row : Push := { previous with
            fields := some raw
            repaired := repair
            usable := usable
            cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush state push row with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have numbered : DeliveredBy known counted := by
            apply valid.putDefault push row
            simp [row, ← previousEq]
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

theorem DeliveredBy.decodeFrameSection {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (id : Nat) (row : Stream)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    DeliveredBy known (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders c id row
  · split
    · exact valid
    · dsimp only
      split
      · apply DeliveredBy.messageHeaders
        split <;> exact valid
      · apply DeliveredBy.promiseFields
        split <;> exact valid
      · exact valid

theorem DeliveredBy.goawayStream {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (bound id : Nat) :
    DeliveredBy known (Http3Engine.goawayStream c state bound id) := by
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

theorem DeliveredBy.rejectPush {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config) (push : Nat) :
    DeliveredBy known (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putSame push row { row with cancelled := true } found rfl
      have sent : DeliveredBy known (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream c _ .requestCancelled

theorem DeliveredBy.controlFrame {known : Nat → Nat → Prop} {state : Connection}
    (valid : DeliveredBy known state) (c : Config)
    (id : Nat) (row : Stream) (frame : Frame) (duplicates : Bool) :
    DeliveredBy known (Http3Engine.controlFrame c state id row frame duplicates) := by
  classical
  cases frame <;> simp only [Http3Engine.controlFrame, Bool.false_eq_true,
    and_false, and_true, ite_false]
  case settings settings =>
    repeat' split
    all_goals exact valid
  case goaway bound =>
    split
    · exact valid
    · split
      · exact valid
      · have cancelled := (show DeliveredBy known { state with peerGoaway := some bound } from valid).fold
          (fun next sid => Http3Engine.goawayStream c next bound sid) state.streamIds
          (fun next sid good => good.goawayStream c bound sid)
        apply DeliveredBy.emit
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
          · have updated := valid.putDefault push
                { (state.pushes push).getD { firstSeen := state.now } with cancelled := true } rfl
            split
            · exact updated
            · exact updated.cancelStream c _ .requestCancelled
  case unknown kind bytes =>
    split
    · exact valid
    · split <;> first | exact valid | exact receiveUnknown_preserves _ _ _ valid valid
  case data | headers | pushPromise => split <;> exact valid

#print axioms DeliveredBy.promiseFields
#print axioms DeliveredBy.decodeFrameSection
#print axioms DeliveredBy.controlFrame

end Http3Engine.Refinement
