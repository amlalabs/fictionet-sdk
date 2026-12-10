import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc

/-!
# The opened record's pending obligations, as the row invariant reads them

`RowMatchesInc.no_pending_obl` reads `NoPendingEndpointObligations` of a
record's log. For a record opened from a SYN cookie the acknowledged rebuilt
<SYN,ACK> owes no RTT sample only at the record's cookie flag
(`PendingRttSamplesOkWith`; RFC 6298 §3, rfc/tcp/DEVIATIONS.md entry 5). The
history lane restates that clause, and the clauses that read the same
obligations, at the record's flag (RULINGS_HISTORY_PART2 item 2).

`SeatNoPending inc` is that clause's statement for a log `inc`, stated once
here so the seated step takes it as one named hypothesis and the restatement
changes it in this one place. It reads the record's cookie flag, as the clause now does (PL_HISTORY_NOPENDING).
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerCookieShape

/-- The pending-obligation clause of `RowMatchesInc` for the record log `inc`. -/
def SeatNoPending (inc : Inc TcpLayerTopInv.Msg) : Prop :=
  NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log)
    inc.start.isReopened (inc.own.any Ev.isRebuilt)

end TcpLayerCookieShape
