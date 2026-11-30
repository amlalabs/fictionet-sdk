import TcpLayerTopRecoverableEntry
import TcpLayerTopRecoverableHostLists
import TcpLayerTopRecoverableConnLogs
import TcpLayerTopRecoverableStep
import TcpLayerTopRecoverableExtend
import TcpLayerTopRecoverablePorts
import TcpLayerTopRecoverableAbortSeg
import TcpLayerTopRecoverableEndpointFinish
import TcpLayerTopRecoverableTags
import TcpLayerTopRecoverableHostReadsFinish
import TcpLayerTopRecoverableFinishOne
import TcpLayerTopRecoverableRecoverable
import TcpLayerTopRecoverableOnTime

/-! # Recoverability of a TCP host log: the delete step through `HostReads`

The shared recoverability lemma (board 18:06, owned by the `tcp-p4-timers`
unit) finishes a host log by draining the owed resets and reports and then
deleting every live connection (`rfc/tcp` `Progress.never_stuck`). This
module proves the host half of one deletion: appending the deletion entry
`.wire (.closed t cause)` to the last connection log of a record keeps the
host reading (`HostReads`), given what the connection's own rules say of the
extended log (`Inc.Ok`, `IncReopens`), which the endpoint half supplies.

* `hostReads_close`: one record's live connection log, extended by its
  deletion at a time `t` no earlier than any event of the log, is read by
  the same `cs` with that log extended.
-/

/-! The parts, each its own module:

- `TcpLayerTopRecoverableEntry`: the deletion entry: closeEv, extendLast and total
- `TcpLayerTopRecoverableHostLists`: lists of host events: names, subLog and the close origin
- `TcpLayerTopRecoverableConnLogs`: connection logs: entries, incAt, the current key, and EvOk reading cs only through the records held
- `TcpLayerTopRecoverableStep`: the delete step through HostReads
- `TcpLayerTopRecoverableExtend`: IncReopens, ports and the local address for extending the last incarnation
- `TcpLayerTopRecoverablePorts`: HostReads of entries, ports and local address
- `TcpLayerTopRecoverableAbortSeg`: the synchronized-state abort RST: construction and the observers it keeps
- `TcpLayerTopRecoverableEndpointFinish`: endpoint finishing: EndpointTraceUntimed and no pending obligations after a normal close, a report or an abort RST (one module: they share private helpers)
- `TcpLayerTopRecoverableTags`: the reclaim, report and sent tags and entry times from HostReads
- `TcpLayerTopRecoverableHostReadsFinish`: HostReads after a reclaimed, abort RST or closed-normally report entry
- `TcpLayerTopRecoverableFinishOne`: finishing one live record
- `TcpLayerTopRecoverableRecoverable`: the master Recoverable theorem from the relation
- `TcpLayerTopRecoverableOnTime`: OnTime and Recoverable step lemmas for phases 1 to 4
-/
