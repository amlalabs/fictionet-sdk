import Http3EngineSpec.ReceiveWindowUpdates

namespace Http3Engine.Refinement

theorem ReceiveWindow.oversizedHeaders {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) :
    ReceiveWindow c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply ReceiveWindow.emit
    apply ReceiveWindow.abandon
    apply ReceiveWindow.keep valid found
    · rfl
    · simp
  · exact valid.cancelStream context id .message

theorem ReceiveWindow.messageData {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (bytes : Bytes) :
    ReceiveWindow c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream context id .message
      · apply ReceiveWindow.emit
        apply ReceiveWindow.keep valid found
        · rfl
        · exact fun opened => opened

theorem ReceiveWindow.messageHeaders {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (context : PushContext c state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (fields : List FieldLine) (repair : Bool) :
    ReceiveWindow c (Http3Engine.messageHeaders c state id row fields repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize fields) else normalize fields) = prepared
  split
  · exact valid.oversizedHeaders context found
  · split
    · exact valid
    · split
      · split
        · split
          · exact valid.cancelStream context id .message
          · split
            · exact valid.cancelStream context id .message
            · split
              · exact valid
              · apply ReceiveWindow.emit
                apply ReceiveWindow.keep valid found
                · rfl
                · exact fun opened => opened
        · split
          · apply ReceiveWindow.emit
            apply ReceiveWindow.keep valid found
            · rfl
            · exact fun opened => opened
          · exact valid.cancelStream context id .message
      · split
        · apply ReceiveWindow.emit
          apply ReceiveWindow.keep valid found
          · rfl
          · exact fun opened => opened
        · exact valid.cancelStream context id .message
      · exact valid

theorem ReceiveWindow.attachFields {c : Config} {state : Connection}
    (valid : ReceiveWindow c state) (promise : Push) (fields : List FieldLine) :
    ReceiveWindow c (match promise.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  split
  · exact valid
  · split
    · exact valid
    · rename_i row found
      exact valid.keep found _ rfl (fun opened => opened)

theorem WindowOutside.attachFields {c : Config} {state : Connection} {id : Nat}
    (valid : WindowOutside c state id) (fields : List FieldLine) :
    WindowOutside c (match state.streams id with
      | none => state
      | some row => Http3Engine.putStream state id { row with requestFields := fields }) id := by
  split
  · exact valid
  · exact valid.putStream _

#print axioms ReceiveWindow.messageHeaders
#print axioms ReceiveWindow.attachFields

end Http3Engine.Refinement
