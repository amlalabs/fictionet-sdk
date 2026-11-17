import Http3EngineSpec.CompletedClosed

namespace Http3Engine.Refinement

theorem CompletedClosed.oversizedHeaders {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (id : Nat) (row : Stream) : CompletedClosed c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · exact (valid.putStreamClosed id _ rfl).abandon id
  · exact valid.cancelStream id .message

theorem CompletedClosed.messageData {c : Config} {state : Connection} (valid : CompletedClosed c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (bytes : Bytes) :
    CompletedClosed c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.messageHeaders {c : Config} {state : Connection} (valid : CompletedClosed c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (raw : List FieldLine) (repair : Bool) : CompletedClosed c (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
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
            · split
              · exact valid
              · exact valid.keep found _ (fun opened => opened)
        · split
          · exact valid.keep found _ (fun opened => opened)
          · exact valid.cancelStream id .message
      · split
        · exact valid.keep found _ (fun opened => opened)
        · exact valid.cancelStream id .message
      · exact valid

theorem CompletedClosed.attachPushFields {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (push : Push) (fields : List FieldLine) :
    CompletedClosed c (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  split
  · exact valid
  · split
    · exact valid
    · rename_i row found
      exact valid.keep found _ (fun opened => opened)

theorem CompletedClosed.promiseFields {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    CompletedClosed c (Http3Engine.promiseFields c state parent push raw repair) := by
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
      · exact valid.cancelStream parent .message
      · split
        · exact valid.cancelStream parent .message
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
          have numbered : CompletedClosed c counted :=
            valid.putDefault push row (by simp [row, ← previousEq]) (by simp [row, ← previousEq])
          have attached := numbered.attachPushFields row fields
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none => simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream sid .requestCancelled
              cases foundRow : state.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

theorem CompletedClosed.decodeFrameSection {c : Config} {state : Connection} (valid : CompletedClosed c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    CompletedClosed c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · dsimp only
      split
      · apply CompletedClosed.messageHeaders
        · split <;> exact valid
        · split <;> exact found
      · apply CompletedClosed.promiseFields
        split <;> exact valid
      · exact valid

theorem CompletedClosed.processFinish {c : Config} {state : Connection} (valid : CompletedClosed c state)
    (context : PushContext c state) {id : Nat} {row : Stream} (found : state.streams id = some row) :
    CompletedClosed c (Http3Engine.processFinish c state id row) := by
  classical
  unfold Http3Engine.processFinish
  cases kind : row.kind
  case control | encoder | decoder => exact valid
  case «prefix» | pushPrefix | ignored => exact valid.putStreamClosed id _ rfl
  case request =>
    dsimp only
    split
    · exact valid
    · split
      · exact (valid.putStreamClosed id _ rfl).cancelStream id _
      · split
        · exact (valid.putStreamClosed id _ rfl).cancelStream id _
        · exact valid.putStreamClosed id _ rfl
  case push push =>
    dsimp only
    split
    · exact valid
    · split
      · exact (valid.putStreamClosed id _ rfl).cancelStream id _
      · split
        · exact (valid.putStreamClosed id _ rfl).cancelStream id _
        · apply CompletedClosed.emit
          split
          · exact valid.putStreamClosed id _ rfl
          · rename_i previous present
            apply (valid.putStreamClosed id _ rfl).putPush
            intro client _
            obtain ⟨original, originalFound, linked, _⟩ := (context.row found).2.1 client push kind
            change state.pushes push = some previous at present
            rw [originalFound] at present
            cases present
            refine ⟨id, linked, ?_⟩
            intro other located
            simp [Http3Engine.putStream] at located
            subst other
            rfl

#print axioms CompletedClosed.messageHeaders
#print axioms CompletedClosed.promiseFields
#print axioms CompletedClosed.processFinish

end Http3Engine.Refinement
