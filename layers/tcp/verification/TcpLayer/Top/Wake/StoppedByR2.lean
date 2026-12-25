import RfcFormTcpReading

/-! # R2 has stopped the segment that waits for the retransmission timer -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

namespace TcpTop

/-- At `now` the segment at `y` is outstanding, R2 is reached for it, and no answer came to a window probe (RFC 9293
3.8.3 (c)): the connection closes when the timer next expires. It is not the first SYN,ACK after a SYN that crossed ours,
and no expiry at R2 is left without its close. -/
def StoppedByR2 {Message : Type} (a : Agreed) (log : List (Entry Message)) (y : UInt32) (now : Nat) : Prop :=
  outstanding (sndState a (proj log)) y = true ∧ probesAnswered a (proj log) = false ∧
    ¬ (phase a (proj log) = .synReceived ∧ (sndState a (proj log)).iss = some y ∧
      (ourSyns (proj log)).any (·.isSynAck) = false) ∧
    (∃ r2, (thresholds tcpEndpointConfig a log y).2 = some r2 ∧ reached a log y now r2 = true) ∧
    NoPendingR2Timeout tcpEndpointConfig a log

end TcpTop
