import TcpLayerTopTimersTickDeferredReceiptFacts
import TcpLayerTopTimersTickDeferredReceiptStall
import TcpLayerTopTimersTickDeferredReceiptR2
import TcpLayerTopTimersTickDeferredReceiptBackoffRfc
import TcpLayerTopTimersTickDeferredReceiptShape
import TcpLayerTopTimersTickDeferredReceiptKeep
import TcpLayerTopTimersTickDeferredReceiptR2Abort
import TcpLayerTopTimersTickDeferredReceiptReturnListen
import TcpLayerTopTimersTickDeferredReceiptReturnTw
import TcpLayerTopTimersTickDeferredReceiptWaiting
import TcpLayerTopTimersTickDeferredReceiptBackoffRmi
import TcpLayerTopTimersTickDeferredReceiptBackoffRecords
import TcpLayerTopTimersTickDeferredReceiptBackoff
import TcpLayerTopTimersTickDeferredReceiptReceipts

/-! # Phase 4 (`TcpLayerTopTimersTickDeferredReceipt`): waiting deferred first-send tick receipts

Closes the `unheld` (`TickDeferredDue`) and `heldExpiry` (`TickHeldDeferred ∧ DeferredDeadlineDue`)
branches of `TcpLayerTopTimersTickRtoOk.TickDeferredReceipt` for every waiting deferred
first-segment case:
* deferred open-window data/FIN (`una = max > iss`, `window ≠ 0`) — backoff and R2 abort close;
* deferred SYN / SYN-ACK (`una = max = iss`) — backoff, R2 abort close, passive `SYN-RECEIVED`
  return to `LISTEN` (kept and conflict-closed), and reopened `SYN-RECEIVED` return to `TIME-WAIT`
  (kept and immediate 2 MSL close);
* deferred zero-window probe (`una = max > iss`, `window = 0`, whether `probe_since` is finite or
  `FAR` and whether `probe_answered` is `Yes` or `No`) — backoff and R2 abort close.

Both `unheld` and `heldExpiry` share the unified post-ECN-release `retransmit_timeout` core.
Every live `RowMatchesInc` update uses `TcpLayerTopFrame.rowMatchesInc_step` /
`rowMatchesInc_row_step`.

The theorems are cleanly parameterized on `TcpLayerTopRowRecovery.RowRecovery` together with the
three missing deferred-origin invariants (`DeferredOriginFacts`: unheld armed retransmit timer
implies `first_handoff = .Deferred`, deferred origin `syn`/`probe`/finiteness sync, and prefix
SYN-origin sync), leaving `heldFuture` explicitly parameterized pending the `ecn_sync` /
`EceTimerOk` vs `.timerExpired` pacing-release design ruling.
-/

/-! The parts, each its own module:

- `TcpLayerTopTimersTickDeferredReceiptFacts`: DeferredOriginFacts and DeferredHostInputs
- `TcpLayerTopTimersTickDeferredReceiptStall`: probes, RTO stall and count for a waiting deferred handoff
- `TcpLayerTopTimersTickDeferredReceiptR2`: the R2 conditions, the close and the return to LISTEN of a deferred handoff
- `TcpLayerTopTimersTickDeferredReceiptBackoffRfc`: the backoff entries and rto_sync of a deferred handoff
- `TcpLayerTopTimersTickDeferredReceiptShape`: the unified native tick shape for unheld and heldExpiry
- `TcpLayerTopTimersTickDeferredReceiptKeep`: the records each retransmit_timeout branch keeps
- `TcpLayerTopTimersTickDeferredReceiptR2Abort`: the R2 abort branch
- `TcpLayerTopTimersTickDeferredReceiptReturnListen`: the return-to-LISTEN branch
- `TcpLayerTopTimersTickDeferredReceiptReturnTw`: the return-to-TIME-WAIT branch
- `TcpLayerTopTimersTickDeferredReceiptWaiting`: the waiting row fields and the backoff log they keep
- `TcpLayerTopTimersTickDeferredReceiptBackoffRmi`: RowMatchesInc after a deferred backoff
- `TcpLayerTopTimersTickDeferredReceiptBackoffRecords`: RowRecords after a deferred backoff
- `TcpLayerTopTimersTickDeferredReceiptBackoff`: the backoff branch
- `TcpLayerTopTimersTickDeferredReceiptReceipts`: the ready receipt and the exported unheld, heldExpiry and TickDeferredReceipt constructors
-/
