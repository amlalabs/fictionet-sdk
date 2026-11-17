import Http3EngineSpec.PushContextUpdates

namespace Http3Engine.Refinement

theorem PushContext.oversizedHeaders {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) :
    PushContext c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply PushContext.emit
    apply PushContext.abandon
    apply PushContext.keep valid found
    · rfl
    · rfl
    · simp
  · exact valid.cancelStream id .message

theorem PushContext.messageData {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (bytes : Bytes) :
    PushContext c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · apply PushContext.emit
        apply PushContext.keep valid found
        · rfl
        · rfl
        · exact fun open_ => open_

theorem PushContext.messageHeaders {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (raw : List FieldLine) (repair : Bool) :
    PushContext c (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders found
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
              · apply PushContext.emit
                apply PushContext.keep valid found
                · rfl
                · rfl
                · exact fun open_ => open_
        · rename_i phase response
          split
          · apply PushContext.emit
            refine PushContext.putOther valid id _ ?_ ?_ ?_ ?_
            · intro push kind
              exact response (Or.inr ⟨push, kind⟩)
            · intro client
              exact False.elim (response (Or.inl client))
            · intro client
              exact False.elim (response (Or.inl client))
            · exact (valid.row found).2.2.2
          · exact valid.cancelStream id .message
      · split
        · apply PushContext.emit
          apply PushContext.keep valid found
          · rfl
          · rfl
          · exact fun open_ => open_
        · exact valid.cancelStream id .message
      · exact valid

theorem PushContext.promiseFields {c : Config} {state : Connection} (valid : PushContext c state)
    (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    PushContext c (Http3Engine.promiseFields c state parent push raw repair) := by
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
          have attached : PushContext c (match row.stream with
              | none => counted
              | some sid => match counted.streams sid with
                | none => counted
                | some current => Http3Engine.putStream counted sid { current with requestFields := fields }) := by
            have prepared : preparedPromise row = fields := by
              simpa only [preparedPromise, row, Option.getD_some] using preparedEq
            have replaced := valid.attachDeclaration push row (by simp [row, ← previousEq])
            rw [prepared] at replaced
            cases linked : row.stream with
            | none => simpa only [PushContext, counted, linked] using replaced
            | some sid =>
              cases located : state.streams sid <;>
                simpa only [PushContext, counted, Http3Engine.putPush, Http3Engine.putStream,
                  linked, located] using replaced
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none =>
              simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream sid .requestCancelled
              cases foundRow : state.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

theorem PushContext.decodeFrameSection {c : Config} {state : Connection} (valid : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (frame : Frame) (sec : Section) (excess repair : Bool) :
    PushContext c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders found
  · split
    · exact valid
    · dsimp only
      split
      · apply PushContext.messageHeaders
        · split <;> exact valid
        · split <;> exact found
      · apply PushContext.promiseFields
        split <;> exact valid
      · exact valid

#print axioms PushContext.messageHeaders
#print axioms PushContext.promiseFields
#print axioms PushContext.decodeFrameSection

end Http3Engine.Refinement
