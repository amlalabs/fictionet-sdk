import TcpLayerTopCloseArriveAckSyncSpecFrames
import TcpLayerTopCloseArriveAckSyncSpecStages
import TcpLayerTopCloseArriveAckSyncSpecCore
import TcpLayerTopCloseArriveAckSyncSpecSync
import TcpLayerTopCloseArriveAckSyncSpecDeadlines
import TcpLayerTopCloseArriveAckSyncSpecRetransmit
import TcpLayerTopCloseArriveAckSyncSpecStageDetail
import TcpLayerTopCloseArriveAckSyncSpecFar
import TcpLayerTopCloseArriveAckSyncSpecHoldSack
import TcpLayerTopCloseArriveAckSyncSpecObservation

/-! # Phase 3 (close): total 2H Aeneas `*_spec` for `arrive.Conn.arrive_ack_with` on non-`TimeWait` synchronized states

Covers `Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`
in a single unified total theorem `arrive_ack_with_sync_total_spec`.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveAckSyncSpecFrames`: cold-mask, retransmit, RTT and sender frame facts after the ACK check
- `TcpLayerTopCloseArriveAckSyncSpecStages`: the ACK stages (duplicate, SACK, advancing, Karn, timers, probe answer, stall) and their specs
- `TcpLayerTopCloseArriveAckSyncSpecCore`: accept_ack_stage_core: the ACK stage of accept_ack on a synchronized row
- `TcpLayerTopCloseArriveAckSyncSpecSync`: accept_ack_sync_detail_spec and the take and total specs of arrive_ack_with on it (one module: the total specs restate its match)
- `TcpLayerTopCloseArriveAckSyncSpecDeadlines`: held and ECE deadlines, advancing timers and Karn kept through arrive_ack_with
- `TcpLayerTopCloseArriveAckSyncSpecRetransmit`: retransmit, persist and hold-source specs of the synchronized ACK
- `TcpLayerTopCloseArriveAckSyncSpecStageDetail`: stage detail, non-advancing Karn and SACK stage specs of arrive_ack_with
- `TcpLayerTopCloseArriveAckSyncSpecFar`: the retransmit deadline at FAR
- `TcpLayerTopCloseArriveAckSyncSpecHoldSack`: the SACK hold through the ACK stage
- `TcpLayerTopCloseArriveAckSyncSpecObservation`: SYN observation and advancing Karn specs
-/
