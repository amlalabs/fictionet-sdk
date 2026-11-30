import TcpLayerTopHandshakeSynRecvDuePlusObservers
import TcpLayerTopHandshakeSynRecvDuePlusCalmTick
import TcpLayerTopHandshakeSynRecvDuePlusRtoBackoff
import TcpLayerTopHandshakeSynRecvDuePlusSavedTw
import TcpLayerTopHandshakeSynRecvDuePlusEcnRelease
import TcpLayerTopHandshakeSynRecvDuePlusSentDue
import TcpLayerTopHandshakeSynRecvDuePlusUnsentSteps
import TcpLayerTopHandshakeSynRecvDuePlusUnsentDue
import TcpLayerTopHandshakeSynRecvDuePlusArmTaken
import TcpLayerTopHandshakeSynRecvDuePlusOutcomeTaken
import TcpLayerTopHandshakeSynRecvDuePlusInputs
import TcpLayerTopHandshakeSynRecvDuePlusSelected
import TcpLayerTopHandshakeSynRecvDuePlusUnsentQuiet
import TcpLayerTopHandshakeSynRecvDuePlusUnsentArrive
import TcpLayerTopHandshakeSynRecvDuePlusConnected

/-! # `SYN-RECEIVED` due-tick arrival over the carried relation (`TcpLayerTopHandshakeSynRecvDuePlus`)

Carries `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`: `RowRecovery`,
`RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`) across a due
`SYN-RECEIVED` timer tick (`Tcp.tick_row_for_take` during `arrive`) and wires
the resulting post-tick `TcpTopInvPlus` state directly into the `SYN-RECEIVED`
and restored-`TIME-WAIT` continuations:

1. **`tcpTopInvPlus_of_rowsEquiv` & `SYN-RECEIVED` observer discharges**:
   transfers `TcpTopInvPlus` across `TcpRowsEquiv` and discharges `CrossingOffers`,
   `hnc` (`RowReads.crossing_taken`), RFC 5961 `challengeCountSince`
   (`RowReads.challenge_sync`), `unsent_route`'s `hfresh` (`RowReads.unsent_wnd`
   + `RowReads.unsent_crossing`), and `twStay` (`TwStayOpen` from `RecordsInv`)
   directly from `RowsInvPlus` / `TcpTopInvPlus`.
2. **`rowRecords_synRecv_calm_tick` & `lastRecords_synRecv_calm_tick`**:
   carries `RowRecords` and `LastRecords` (`SavedEst`) across the calm-tick
   branch of `Conn::tick` on any `SYN-RECEIVED` row unconditionally.
3. **`rowRecords_synRecv_rto_backoff`**:
   carries `RowRecovery` (`RowRecovery.backoff`), `RowReads` (including
   `CrossingTaken`, `CrossingAwaited`, `AwaitedSyns`, `ReopenedSettled`,
   `FinAckOwed`, `AwaitedFresh`, and `SynRecvMaxLe` across `cwOpt`),
   `RowPathCong`, `RowSackCong`, and `ReopenKept` across an RTO backoff on a due
   sent `SYN-RECEIVED` row with zero `recovery ≠ .Fast` guard.
4. **`SavedTwRecords`, `savedTwRecords_of_reopen`, `rowRecords_restore_time_wait`,
   and `rowRecords_synRecv_ecn_release`**:
   carries `RowRecords` across an R2 return from a reopened `SYN-RECEIVED` row
   to its saved `TIME-WAIT` incarnation (`resumedNext prev inc`, using `SavedEst`
   for `RtoEst` and `SavedTw` for `SND.UNA = SND.MAX` and inactive Karn state),
   and across an unsent `SYN-RECEIVED` ECN timer-hold release (`TickEcnRelease`
   with `first_handoff = .None`).
5. **`synRecv_due_tick_plus` & `synRecv_unsent_due_tick_plus`**:
   upgrades `synRecv_arrival_due_tick` to preserve `RowsInvPlus` and
   `TcpTopInvPlus` across all six reachable branches of `Tcp.tick_row_for_take`
   on a due sent `SYN-RECEIVED` row (idle close, R2 return to `TIME-WAIT`,
   R2 passive return to `LISTEN`, R2 active abort, RTO backoff, and calm tick,
   discharging `SynRetryMatches` unconditionally from `RowsInvPlus`), and
   provides the companion carried tick dispatcher on due unsent `SYN-RECEIVED`
   rows (`send.max = send.iss`).
6. `TickRecordInputs` on sent `SYN-RECEIVED` rows come from `RowsInvPlus` alone
   (`tickRecordInputsCs_of_rowsInvPlus`).
7. **`SynRecvProcArmTakenPlus`, `SynRecvDuePlusInputs`,
   `arrive_synRecv_due_sent_plus`, `synRecv_due_arrive_plus`,
   `synRecv_unsent_route_plus`, and `connected_synRecv_plus`**:
   eliminates `twStay`, `hco`, `hnc`, `hchallenge`, `synRecvUnsentFresh`, and
   the global `RowReads` assumption via carried `TcpTopInvPlus`, while handing
   `TcpTopInvPlus` directly to the post-tick continuations.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeSynRecvDuePlusObservers`: TcpRowsEquiv transfer and the RowsInvPlus observer discharges in SYN-RECEIVED
- `TcpLayerTopHandshakeSynRecvDuePlusCalmTick`: RowRecords and LastRecords across a SYN-RECEIVED calm tick
- `TcpLayerTopHandshakeSynRecvDuePlusRtoBackoff`: RowRecords across a SYN-RECEIVED RTO backoff
- `TcpLayerTopHandshakeSynRecvDuePlusSavedTw`: SavedTwRecords: the R2 return to TIME-WAIT
- `TcpLayerTopHandshakeSynRecvDuePlusEcnRelease`: RowRecords across an unsent TickEcnRelease
- `TcpLayerTopHandshakeSynRecvDuePlusSentDue`: the six-branch sent SYN-RECEIVED due-tick dispatcher
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentSteps`: the unsent SYN-RECEIVED native ticks: quiet, ECN release, deferred retry
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentDue`: the unsent SYN-RECEIVED due-tick dispatcher
- `TcpLayerTopHandshakeSynRecvDuePlusArmTaken`: SynRecvProcArmTakenPlus and its discharge from the go step
- `TcpLayerTopHandshakeSynRecvDuePlusOutcomeTaken`: SYN-RECEIVED from a taken outcome
- `TcpLayerTopHandshakeSynRecvDuePlusInputs`: SynRecvDuePlusInputs and the selected due tick
- `TcpLayerTopHandshakeSynRecvDuePlusSelected`: arrive_synRecv_due_sent_plus and the due arrival
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentQuiet`: the unsent quiet route and calm arrival
- `TcpLayerTopHandshakeSynRecvDuePlusUnsentArrive`: the unsent arrivals: deferred waiting, deferred R2, held future, paced, calm owed
- `TcpLayerTopHandshakeSynRecvDuePlusConnected`: connected_synRecv_plus
-/
