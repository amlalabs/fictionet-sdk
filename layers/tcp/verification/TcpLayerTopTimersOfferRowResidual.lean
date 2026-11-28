import TcpLayerTopInv

/-! # The open offer-row field

`OfferRowGap` is what the offer of a row still reads that no invariant gives:
the flight-timer bound on a four-tuple row that owes a segment
(`rto_gap`). With `row.owes = false` the bound comes from
`DueInv.unacked_rto_armed` (`TcpLayerTopTimersOfferRowInputs.offerRow_rto_of_not_owes`).
The <SYN,ACK> owed on the retransmission-denied branch is read from
`TcpLayerTopRowReads.RowReads.synack_ack`, and the ECN reduction and the
first-segment handoff seating the ISS reads from
`TcpLayerTopRowReads.RowReads.seat_reads`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRowResidual

/-- The flight-timer bound on a four-tuple row that owes a segment. -/
structure OfferRowGap {Bf Rn : Type} (row : conn.Conn Bf Rn) (clk : U64) : Prop where
  rto_gap : HasFourTuple row.state → row.owes = true →
    row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
    row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val

end TcpLayerTopTimersOfferRowResidual
