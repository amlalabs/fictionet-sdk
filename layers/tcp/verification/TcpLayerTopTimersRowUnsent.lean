import TcpLayerTopTimersRowUnsentIfs
import TcpLayerTopTimersRowUnsentLinkMtuZero
import TcpLayerTopTimersRowUnsentPrepareOrigin
import TcpLayerTopTimersRowUnsentWriteTotal
import TcpLayerTopTimersRowUnsentSent
import TcpLayerTopTimersRowUnsentTextBound
import TcpLayerTopTimersRowUnsentPlanSource
import TcpLayerTopTimersRowUnsentSynNoSynAck
import TcpLayerTopTimersRowUnsentRowWritten
import TcpLayerTopTimersRowUnsentSentStatic
import TcpLayerTopTimersRowUnsentUnsentRel
import TcpLayerTopTimersRowUnsentTimerRowUnsent

/-! # Phase 4: `Layer.unsent` on `Prepared.Row` (`timerRowUnsent`)

Proves `HostLinkMtuZero` base/step preservation (`Tcp.new` and layer/host
transitions), `refused_chosen_row_eq_unsent_chosen` (`HostLinkMtuZero` makes
`icmp.Conn.path_mtu(..., 0, 0, 0)` a no-op so `Layer.unsent` on `Prepared.Row`
always enters `unsent_chosen`), `prepare_row_origin`, `write_total_of_built`,
and `sent_total_of_built` / `unsent_row_step`.
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersRowUnsentIfs`: if-then-else on a proved condition
- `TcpLayerTopTimersRowUnsentLinkMtuZero`: HostLinkMtuZero kept by every step of the timer pass
- `TcpLayerTopTimersRowUnsentPrepareOrigin`: the cold IP fields and the origin of prepare_row
- `TcpLayerTopTimersRowUnsentWriteTotal`: write total from a built segment
- `TcpLayerTopTimersRowUnsentSent`: output.Conn.sent total from a built segment: resend_waits, resent, the tail, the rearm and every step (one module: the steps restate each other's matches)
- `TcpLayerTopTimersRowUnsentTextBound`: the planned text fits the unsent bytes
- `TcpLayerTopTimersRowUnsentPlanSource`: the plan source through the offer and the choose loops, and prepare_row_buf_bound
- `TcpLayerTopTimersRowUnsentSynNoSynAck`: a planned SYN row carries no SYN,ACK
- `TcpLayerTopTimersRowUnsentRowWritten`: the unsent row is written
- `TcpLayerTopTimersRowUnsentSentStatic`: what sent keeps of the static send state
- `TcpLayerTopTimersRowUnsentUnsentRel`: UnsentSentCond and TcpTopRel kept by an unsent row (one module: they share the net notation's match)
- `TcpLayerTopTimersRowUnsentTimerRowUnsent`: timerRowUnsent_of_cond
-/
