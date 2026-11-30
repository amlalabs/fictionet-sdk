import TcpLayerTopCloseArriveUnaSpecTotals
import TcpLayerTopCloseArriveUnaSpecRing
import TcpLayerTopCloseArriveUnaSpecScoreboard
import TcpLayerTopCloseArriveUnaSpecRecovery
import TcpLayerTopCloseArriveUnaSpecCold
import TcpLayerTopCloseArriveUnaSpecColdMask
import TcpLayerTopCloseArriveUnaSpecInner
import TcpLayerTopCloseArriveUnaSpecDupCaps
import TcpLayerTopCloseArriveUnaSpecDuplicate

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `advance_una_inner`, `duplicate`, and `arrive_ack_with`

Total, named-projection Aeneas `*_spec` lemmas for the synchronized non-`TimeWait`
ACK-processing pipeline:
1. `ring_consume_spec` (totality, `RingWf`, and `ringByteAt` shift)
2. `runs_prune_below_total`, `runs_lost_edge_total`, `runs_pipe_total`, `runs_first_hole_total`
3. `sack_recovery_total_spec`, `recovery_acked_total_spec`, `recovery_ack_total_spec`
4. `advance_una_cubic_total_spec`, `advance_una_cold_total_spec`, `advance_una_inner_total_spec`
5. `duplicate_total_spec`
6. `arrive_ack_with_sync_total_spec` (full `arrive.Conn.arrive_ack_with` on
   `Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`)
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveUnaSpecTotals`: machine-integer, slice and set_retransmit totality helpers
- `TcpLayerTopCloseArriveUnaSpecRing`: ring.Ring.consume totality, RingWf and the ringByteAt shift
- `TcpLayerTopCloseArriveUnaSpecScoreboard`: SACK scoreboard total specs (prune_below, lost_edge, pipe, first_hole, begin_data)
- `TcpLayerTopCloseArriveUnaSpecRecovery`: SACK recovery, recovery_acked and recovery_ack total specs
- `TcpLayerTopCloseArriveUnaSpecCold`: advance_una_cubic, advance_una_cold and the Karn sample
- `TcpLayerTopCloseArriveUnaSpecColdMask`: ColdMaskSound and coldRx from the row fields
- `TcpLayerTopCloseArriveUnaSpecInner`: advance_una_inner: total spec with timers and its timer, Karn and SYN corollaries
- `TcpLayerTopCloseArriveUnaSpecDupCaps`: duplicate's parts: successive-loss cap, entering SACK recovery, limited transmit
- `TcpLayerTopCloseArriveUnaSpecDuplicate`: duplicate_total_spec
-/
