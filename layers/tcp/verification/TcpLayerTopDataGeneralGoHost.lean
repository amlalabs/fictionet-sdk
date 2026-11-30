import TcpLayerTopDataGeneralGoHostTake
import TcpLayerTopDataGeneralGoHostAckView
import TcpLayerTopDataGeneralGoHostKeptJoin
import TcpLayerTopDataGeneralGoHostPersist
import TcpLayerTopDataGeneralGoHostAckRead
import TcpLayerTopDataGeneralGoHostRtt
import TcpLayerTopDataGeneralGoHostRto
import TcpLayerTopDataGeneralGoHostColdMask
import TcpLayerTopDataGeneralGoHostSlot
import TcpLayerTopDataGeneralGoHostSameAckFields
import TcpLayerTopDataGeneralGoHostMatch
import TcpLayerTopDataGeneralGoHostUrgent
import TcpLayerTopDataGeneralGoHostSilentDrop

/-! # The same-ACK slice from the host's take call (`TcpLayerTopDataGeneralGoHost`)

`take_general_go_row`: `Tcp.take_general` on octets that decode
(`decode_received`, `seg_of`), are not an ignored SYN, and select the
ESTABLISHED row `c` in slot `at_` (`find_for`), where the row is at the call's
clock and no timer of it is due, and where `arrive_open_with` reaches
`arrive_open_general_with` with some SACK blocks and CE mark: the host steps the clock, `tick_row_for_take` leaves the row as it is,
`arrive_row_with` hands it to `arrive_open_with`, which runs
`arrive_open_general_with`; its row `c'` is
written back to slot `at_` and the host owes reports when `c'` does.

`arrive_open_same_ack_pure`, `route_general`, `route_same_ack_pure`: the two
branches of `arrive_open_with` that reach `arrive_open_general_with` on the
slice: SACK blocks or CE (with them), and, without either, a same-ACK
segment without text, which the header-predicted pure ACK (SND.UNA <
SEG.ACK) does not take (with none).

`go_slice_match_fields`: the fields of the processed row's match on that
slice that follow from the run and the old row; the host step itself, with
the reaction the run records, is in `TcpLayerTopDataGeneralGoSameAckReact`
and `TcpLayerTopDataGeneralGoSameAckFields`.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoHostTake`: the host's take call: the tick, the write of the open row, the go row and the route
- `TcpLayerTopDataGeneralGoHostAckView`: ackView, the slice's ACK view with the retransmission state, and AckIdleFrame
- `TcpLayerTopDataGeneralGoHostKeptJoin`: the send state and congestion after joining kept text
- `TcpLayerTopDataGeneralGoHostPersist`: the persist wake, the retransmission deadline armed and the hold source on the slice
- `TcpLayerTopDataGeneralGoHostAckRead`: the send state and history an advancing ACK leaves, and its Karn and Timestamps samples
- `TcpLayerTopDataGeneralGoHostRtt`: the Timestamps clock, the RTT measurement and the RTT observation on the slice
- `TcpLayerTopDataGeneralGoHostRto`: the RTO range and floor, rto_sync, Karn, the unacked RTO and the send fields of an advancing ACK
- `TcpLayerTopDataGeneralGoHostColdMask`: ColdMaskSound on the slice
- `TcpLayerTopDataGeneralGoHostSlot`: the slot's sequence bounds, owed replies and slot_wf on the slice
- `TcpLayerTopDataGeneralGoHostSameAckFields`: the send, agreed and RTO fields and the last send on a same-ACK slice
- `TcpLayerTopDataGeneralGoHostMatch`: the RowMatchesInc fields of the slice
- `TcpLayerTopDataGeneralGoHostUrgent`: take_general on the slice with urgent data
- `TcpLayerTopDataGeneralGoHostSilentDrop`: the silent drop of a RST segment: the row and the step
-/
