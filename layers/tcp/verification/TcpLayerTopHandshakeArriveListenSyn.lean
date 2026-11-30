import TcpLayerTopHandshakeArriveListenSynHelpers
import TcpLayerTopHandshakeArriveListenSynStep
import TcpLayerTopHandshakeArriveListenSynRowWf
import TcpLayerTopHandshakeArriveListenSynRowMatch
import TcpLayerTopHandshakeArriveListenSynHost
import TcpLayerTopHandshakeArriveListenSynAccept
import TcpLayerTopHandshakeArriveListenSynZeroMss
import TcpLayerTopHandshakeArriveListenSynTimestamps
import TcpLayerTopHandshakeArriveListenSynDecoded

/-! # Phase 1 (`Handshake`): `Listen + SYN → SynReceived` arrival proof components

Complete 2H proof for `arrive_transport_listen_syn`:
* `arrive_listen_syn_step`: unpacks `(tcpTakes mem).arrive` → `Tcp.take` / `take_with_ce` →
  `take_general` → `tick_row_for_take` → `arrive_row_with` → `listen` (`ts_offset` + `accept_syn`).
* `accept_syn_row_wf`: proves all `RowsInv.slot_wf`, `ColdMaskSound`, `NotBeforeInv`, and
  `DueInv` obligations for the post-`accept_syn` `.SynReceived` row `row'`.
* `accept_syn_rowMatchesInc_core`: proves full `RowMatchesInc` for `row'` and `inc'`.
* `arrive_listen_syn_host_and_ontime`: proves `Kept`, `ClockInv`, `HostQueueInv`, `HostReads`,
  `At`, and `OnTime` (via `TcpLayerTopRecoverable.recoverable_of_rel_at`).
* `arrive_transport_listen_syn`: complete `ArriveObl` for `Listen + SYN → SynReceived`.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeArriveListenSynHelpers`: local flag, settings, stream and RTO helpers for an accepted SYN
- `TcpLayerTopHandshakeArriveListenSynStep`: stepping Tcp.arrive for LISTEN + SYN to SYN-RECEIVED
- `TcpLayerTopHandshakeArriveListenSynRowWf`: the new row's well-formedness and NotBeforeInv
- `TcpLayerTopHandshakeArriveListenSynRowMatch`: RowMatchesInc for LISTEN + SYN to SYN-RECEIVED
- `TcpLayerTopHandshakeArriveListenSynHost`: Kept, ClockInv, HostQueueInv, HostReads, At and OnTime
- `TcpLayerTopHandshakeArriveListenSynAccept`: the complete ArriveObl for LISTEN + SYN to SYN-RECEIVED
- `TcpLayerTopHandshakeArriveListenSynZeroMss`: a listener's reply to a SYN with a zero MSS, and the listener kept
- `TcpLayerTopHandshakeArriveListenSynTimestamps`: the listener's Timestamps settings across a passive open
- `TcpLayerTopHandshakeArriveListenSynDecoded`: the decoded LISTEN + SYN arrival with the records
-/
