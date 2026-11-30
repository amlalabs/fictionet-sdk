import TcpLayerTopCloseArriveTwRfcSentAcks
import TcpLayerTopCloseArriveTwRfcState
import TcpLayerTopCloseArriveTwRfcValidTrace
import TcpLayerTopCloseArriveTwRfcEndpointCore
import TcpLayerTopCloseArriveTwRfcEndpointStay
import TcpLayerTopCloseArriveTwRfcEndpointReset
import TcpLayerTopCloseArriveTwRfcHostReads
import TcpLayerTopCloseArriveTwRfcAckFin

/-! # Pure `TcpProtoSpec` & `HostForm` RFC lemmas for non-reopen `TIME-WAIT` arrivals

Zero Aeneas/Rust dependence. Provides:
* `SentAcksBounded` + `inWindowOk_of_sentAcksBounded`, `effectiveRcvWnd_eq_of_sentAcksBounded`,
  `sentAcksBounded_snoc_received_stay`, `sentAcksBounded_snoc_received_advance` (reusable across
  all synchronized arrival paths: `TimeWait`, `Closing`, `LastAck`, `OpenFin`).
* Pure protocol state preservation across non-reopen `TIME-WAIT` arrivals (`p' = p ++ [.received x]`),
  including `receiveState`, `needsAck = false`, `rcvdData`, `recvOctets`/`peerOctets`/`acceptedBytes`,
  `sndState`, `dupAcks`/`inRecovery`/`lossEpisode`/`congestionNow`, `ourSyns`/`peerSyn`/`peerSyns`/`crossingSyns`,
  `eceOn`/`cwrPending`/`ectEver`/`ecnMayMark`/`reducedThisWindow`, `owedReplies`, `ended`, `timeWait`/`closing`/`lastAck`/`ourFinAcked`.
* `validTraceUntimed_snoc_tw`, `endpoint_snoc_tw_stay`, and `endpoint_snoc_tw_reset` (2-event
  `[.received x m, .report x.t .aborted]` burst for exact-seq `<RST>`).
* `hostReads_snoc_conn_received` (single `.received x m` event) and `ack_and_fin_snoc_tw_stay` /
  `ack_and_fin_snoc_tw_reset`.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveTwRfcSentAcks`: SentAcksBounded: InWindowOk, effectiveRcvWnd and its preservation
- `TcpLayerTopCloseArriveTwRfcState`: the protocol state a non-reopen TIME-WAIT arrival keeps
- `TcpLayerTopCloseArriveTwRfcValidTrace`: ValidTraceUntimed and agreedOk after a TIME-WAIT arrival
- `TcpLayerTopCloseArriveTwRfcEndpointCore`: the shared helpers and the core of EndpointTraceUntimed on tr ++ [.received x m]
- `TcpLayerTopCloseArriveTwRfcEndpointStay`: EndpointTraceUntimed when the row stays in TIME-WAIT
- `TcpLayerTopCloseArriveTwRfcEndpointReset`: EndpointTraceUntimed when the arrival resets the row
- `TcpLayerTopCloseArriveTwRfcHostReads`: HostReads after a received entry on a connection
- `TcpLayerTopCloseArriveTwRfcAckFin`: AckDeadlinesOkCalls and the FIN after a TIME-WAIT stay or reset
-/
