import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core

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

/-! # TcpLayerTopRecoverable: the deletion entry: closeEv, extendLast and total -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {Message : Type}

/-! ## The deletion entry -/

/-- The deletion of a connection at `t` with `cause`, as a connection event. -/
def closeEv (t : Nat) (cause : CloseCause) : Ev Message := .entry (.wire (.closed t cause))

/-- The deletion as a record's event: it names no pair and opens nothing. -/
def closeTag (t : Nat) (cause : CloseCause) : Tagged Message :=
  { pair := none, opens := none, ev := closeEv t cause }

/-- A connection log with one more event of its own. -/
def extendLast (c : Inc Message) (e : Ev Message) : Inc Message :=
  { c with own := c.own ++ [e] }

/-- How many of the record's own events the logs `cs` hold. -/
def total (cs : List (Inc Message)) : Nat := ((cs.map fun c => c.own).flatten).length

theorem total_nil : total ([] : List (Inc Message)) = 0 := rfl

theorem total_cons (a : Inc Message) (cs : List (Inc Message)) :
    total (a :: cs) = a.own.length + total cs := by
  simp [total]

theorem total_append (xs ys : List (Inc Message)) : total (xs ++ ys) = total xs + total ys := by
  simp [total]

end TcpLayerTopRecoverable
