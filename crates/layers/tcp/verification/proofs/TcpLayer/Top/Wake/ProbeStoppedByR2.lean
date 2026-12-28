import RfcFormTcpReading
import TcpLayer.Top.Wake.WholeRto

/-! # R2 has stopped the probes of the closed window -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerRtoWhole

namespace TcpTop

/-- At `now` the probes of the closed window have reached R2 and none was answered (RFC 9293 3.8.3 (c)), and the timeout
after an expiry that did not reach it is not over. The connection closes when that timeout ends. -/
def ProbeStoppedByR2 {Message : Type} (a : Agreed) (log : List (Entry Message)) (now : Nat) : Prop :=
  windowProbesAnswered a log = false ∧
    (∃ r2, (windowThresholds tcpEndpointConfig log).2 = some r2 ∧ windowProbesReached a log now r2 = true) ∧
    ∃ i t : Nat, (log[i]? = some (.probeExpired t) ∨
        log[i]? = some (.timerExpired t) ∧ probePutOff a (log.take i) = true) ∧
      (∀ r2, (windowThresholds tcpEndpointConfig (log.take i)).2 = some r2 →
        windowProbesReached a (log.take (i + 1)) t r2 = false) ∧
      (now : Rat) < t + wholeRto tcpEndpointConfig.rto a (log.take (reactionEnd log i))

end TcpTop
