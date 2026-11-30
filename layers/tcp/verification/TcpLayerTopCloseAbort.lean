import TcpLayerTopCloseAbortHelpers
import TcpLayerTopCloseAbortTwExpired
import TcpLayerTopCloseAbortNoSends
import TcpLayerTopCloseAbortRecords

/-! # Phase 3 (close): full `call_abort` (`HostQ.Abort` in all states)

Combines `TcpLayerTopCloseStale.call_abort_stale` (stale name or `Closed` row)
with live-row `ABORT` (RFC 9293 §3.10.5):
* `¬ AbortSends` (`Listen`, `SynSent`, `Closing`, `LastAck`, `TimeWait`):
  logs `.user t .abort` + `.wire (.closed t .abort)` with no wire `<RST>`.
* `AbortSends` (`SynReceived`, `Established`, `FinWait1`, `FinWait2`,
  `CloseWait`): logs `CallsEv.abortOwe t nm inc.pair tx more` with
  `<SEQ=SND.NXT><CTL=RST>` (including `seq = 0` when `send.max = send.iss`
  via `RowMatchesInc.unsent_syn_no_syns` and `ECN`-cleared TOS matching
  `diffservNow`), preserving `HostQueueInv.owed_match` (`OwedItemMatches` +
  `Nodup` via `RowsInv.live_no_reset`).

Works for ALL valid configs, arenas, memory, and keys; `closed_inc_ended` and
`OnTime` are discharged directly via `RfcFormTcpUniq` and
`TcpLayerTopRecoverable`.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseAbortHelpers`: peer SYNs, listening, the timer wake, the abort's sends and the prefix facts
- `TcpLayerTopCloseAbortTwExpired`: call_abort on a TIME-WAIT row whose timer expired
- `TcpLayerTopCloseAbortNoSends`: call_abort when the abort sends nothing
- `TcpLayerTopCloseAbortRecords`: call_abort with the records, in every state
-/
