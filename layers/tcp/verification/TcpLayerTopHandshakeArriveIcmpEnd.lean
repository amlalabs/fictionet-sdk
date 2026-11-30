import TcpLayerTopHandshakeArriveIcmpEndShapes
import TcpLayerTopHandshakeArriveIcmpEndLists
import TcpLayerTopHandshakeArriveIcmpEndOpening
import TcpLayerTopHandshakeArriveIcmpEndHardReads
import TcpLayerTopHandshakeArriveIcmpEndActiveSlot
import TcpLayerTopHandshakeArriveIcmpEndClosed
import TcpLayerTopHandshakeArriveIcmpEndAbortSynSent
import TcpLayerTopHandshakeArriveIcmpEndReport
import TcpLayerTopHandshakeArriveIcmpEndPathEffect
import TcpLayerTopHandshakeArriveIcmpEndPathCong
import TcpLayerTopHandshakeArriveIcmpEndPathEcn
import TcpLayerTopHandshakeArriveIcmpEndPathChecks
import TcpLayerTopHandshakeArriveIcmpEndPathRecords
import TcpLayerTopHandshakeArriveIcmpEndTooBig
import TcpLayerTopHandshakeArriveIcmpEndRecords

/-! # Phase 1 (`Handshake`): ICMP `SynSent` Hard-Abort (`arrive_icmp_abort_syn_sent`) & Top `arrive_icmp_plus`

Completes the ICMP error arrival obligation (`ArriveObl` for `.Upward (.Error p e)`):
* `arrive_icmp_abort_syn_sent`: Case 5 (hard ICMP in `SynSent`, in-flight → `user.Conn.abort`,
  appending `[.host (.conn nm .icmp), .host (.conn nm (.wire (.closed t .abort)))]`).
* `arrive_icmp_records`: the arrival obligation at a named witness (`ArriveOblRecords`)
  dispatching every path of `Tcp.report` and `icmp.Conn.icmp_error`, each reached state
  a records step from the witness; `arrive_icmp_plus` is it over `TcpTopInvPlus`.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeArriveIcmpEndShapes`: the shape of a hard ICMP close on a passive or active opening and its binding conflicts
- `TcpLayerTopHandshakeArriveIcmpEndLists`: withPrefix after a snoc and IncReopens after appended quiet entries
- `TcpLayerTopHandshakeArriveIcmpEndOpening`: the trace, batch entries and IncReopens of a hard ICMP error on an opening row
- `TcpLayerTopHandshakeArriveIcmpEndHardReads`: the host reads, call frame, closed record, pending reports and kept slots after the error, and the passive opening's settled and listen slots
- `TcpLayerTopHandshakeArriveIcmpEndActiveSlot`: the active opening: the closed slot and the native step
- `TcpLayerTopHandshakeArriveIcmpEndClosed`: the cold mask and the SYN observers after a closed entry
- `TcpLayerTopHandshakeArriveIcmpEndAbortSynSent`: case 5: a hard ICMP error in SYN-SENT in flight (user.Conn.abort)
- `TcpLayerTopHandshakeArriveIcmpEndReport`: the clocked ICMP report and the quoted Path MTU header
- `TcpLayerTopHandshakeArriveIcmpEndPathEffect`: the native effect of a selected TooBig and the congestion record after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathCong`: loss episode, congestion history and counters, cong_sync and CUBIC bounds after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathEcn`: the ECN observers, window, ecn_sync and karn_sync after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathChecks`: OnTime, kept, frame, lifecycle, queue and the due, row and not-before checks after the path reduction
- `TcpLayerTopHandshakeArriveIcmpEndPathRecords`: the row records of the path cut and the branch without a reduction
- `TcpLayerTopHandshakeArriveIcmpEndTooBig`: arrive_icmp_too_big_records
- `TcpLayerTopHandshakeArriveIcmpEndRecords`: arrive_icmp_records and arrive_icmp_plus
-/
