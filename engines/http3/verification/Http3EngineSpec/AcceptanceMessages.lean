import Http3EngineSpec.AcceptanceLifecycle

namespace Http3Engine.Refinement

theorem AcceptanceState.faultResult {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) (fault : Fault) (escalate : Bool) :
    AcceptanceState floor (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid.connectionError _
  · exact valid.cancelStream c id _

theorem AcceptanceState.oversizedHeaders {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) (row : Stream) :
    AcceptanceState floor (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · exact ((valid.putStream _ _).abandon c id).emit _ _
  · exact valid.cancelStream c id .message

theorem AcceptanceState.messageData {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) (row : Stream) (bytes : Bytes) :
    AcceptanceState floor (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid.emit _ _
  · split
    · exact valid.connectionError .frameUnexpected
    · dsimp only
      split
      · exact valid.cancelStream c id .message
      · exact (valid.putStream _ _).emit _ _

theorem AcceptanceState.messageHeaders {floor : Nat} {state : Connection}
    (valid : AcceptanceState floor state) (c : Config) (id : Nat) (row : Stream)
    (raw : List FieldLine) (repair : Bool) :
    AcceptanceState floor (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders c id row
  · split
    · exact valid.connectionError .frameUnexpected
    · split
      · split
        · split
          · exact valid.cancelStream c id .message
          · split
            · exact valid.cancelStream c id .message
            · split
              · exact valid.emit _ _
              · exact (valid.putStream _ _).emit _ _
        · split
          · exact (valid.putStream _ _).emit _ _
          · exact valid.cancelStream c id .message
      · split
        · exact (valid.putStream _ _).emit _ _
        · exact valid.cancelStream c id .message
      · exact valid.connectionError .frameUnexpected

#print axioms AcceptanceState.messageData
#print axioms AcceptanceState.messageHeaders

end Http3Engine.Refinement
