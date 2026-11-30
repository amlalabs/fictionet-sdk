import TcpLayerTopDataGeneralGoSameAckFieldsTail
import TcpLayerTopDataGeneralGoSameAckFieldsWalk
import TcpLayerTopDataGeneralGoSameAckFieldsCut
import TcpLayerTopDataGeneralGoSameAckFieldsRow
import TcpLayerTopDataGeneralGoSameAckFieldsObservers
import TcpLayerTopDataGeneralGoSameAckFieldsSpec
import TcpLayerTopDataGeneralGoSameAckFieldsSlice
import TcpLayerTopDataGeneralGoSameAckFieldsOwed
import TcpLayerTopDataGeneralGoSameAckFieldsHost

/-! # The ECN field of the processed row on the same-ACK slice (`TcpLayerTopDataGeneralGoSameAckFields`)

`TcpLayerTopDataGeneralGoSameAckReact.take_general_go_same_ack_quiet` and
`take_general_go_same_ack_third` named the processed row's
`RowMatchesInc.ecn_sync` as the premise `hecn`. This module reads the run's
ECN state and proves that field.

* `go_slice_ecn_tail`: the receive tail after the ACK check keeps the
  agreement and the ECN state, except that `<CWR>` clears `ece_owed` and an
  honored CE mark sets it (`tailEcnCe`).
* `same_ack_ecn_walk`: the ACK check on a same-ACK segment, split at
  `handle_ece` and `duplicate`, for the ECN state and the retransmission
  timer.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoSameAckFieldsTail`: the receive tail's ECN state
- `TcpLayerTopDataGeneralGoSameAckFieldsWalk`: the ACK check's ECN state and retransmission timer (EcnKeep through the same-ACK walk)
- `TcpLayerTopDataGeneralGoSameAckFieldsCut`: the handle_ece block, guard and cut, and SameAckFirst
- `TcpLayerTopDataGeneralGoSameAckFieldsRow`: the processed row's ECN state on the same-ACK slice
- `TcpLayerTopDataGeneralGoSameAckFieldsObservers`: reduction-offset, SYN and quiet-reaction observers over a same-ACK receive
- `TcpLayerTopDataGeneralGoSameAckFieldsSpec`: ecn_sync over a same-ACK receive and its quiet reaction
- `TcpLayerTopDataGeneralGoSameAckFieldsSlice`: ecn_sync on the same-ACK slice (slice, quiet and loss)
- `TcpLayerTopDataGeneralGoSameAckFieldsOwed`: owed_sync on the same-ACK slice
- `TcpLayerTopDataGeneralGoSameAckFieldsHost`: the same-ACK host step with the reaction the run records
-/
