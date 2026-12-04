import RttSpec
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core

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

/-! # TcpLayerTopDataProcBurstObs: lastCall after a snoc of an entry that is not a call -/

open TcpProtoSpec TcpProtoSpec.HostForm




set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs

variable {Message : Type}

theorem lastCall_snoc_of_none {α : Type} (tr : List (Entry Message)) (e : Entry Message)
    (f : UserCall → Option α)
    (h : match e with | .user _ c => f c = none | _ => True) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append]
  cases e with
  | user t c => simp at h; simp [h]
  | _ => simp

end TcpLayerTopDataProcBurstObs
