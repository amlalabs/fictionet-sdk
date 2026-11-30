import TcpLayerTopDataProcBurstObsLastCall
import TcpLayerTopDataProcBurstObsCwndReduced
import TcpLayerTopDataProcBurstObsNonWire
import TcpLayerTopDataProcBurstObsLoss
import TcpLayerTopDataProcBurstObsRto

/-! # Pure `TcpProtoSpec` observer snoc lemmas for reaction, loss, and ECN burst entries (`TcpLayerTopDataProcBurstObs`)

Pure `TcpProtoSpec` / `HostForm` observer update lemmas for appending:
* `.wire (.cwndReduced t)` (protocol + endpoint observers, `cwrPending = true`, `reducedThisWindow = true`)
* `IsNonWireReactEntry e` (`.rtt`, `.congestion`, `.report`)
* `.lossDetected t y`
* `rtoAfter`, `ackAllowance`, `keepAlivesUnanswered`, `lastKeepAliveTime` across
  `.received`, `.rtt`, `.timerExpired`, `.negativeAdvice`, `.wire (.cwndReduced)`, `.congestion`, `.report`, `.lossDetected`.

100% independent of Aeneas layer structs and `RowMatchesInc`.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataProcBurstObsLastCall`: lastCall after a snoc of an entry that is not a call
- `TcpLayerTopDataProcBurstObsCwndReduced`: protocol and endpoint observers for .cwndReduced
- `TcpLayerTopDataProcBurstObsNonWire`: observers for the non-wire reaction entries (.rtt, .congestion, .report)
- `TcpLayerTopDataProcBurstObsLoss`: observers for .lossDetected
- `TcpLayerTopDataProcBurstObsRto`: rtoAfter, ackAllowance and keepAlives snoc lemmas on established rows
-/
