import TcpLayerTopDataGeneralGoReactCongNoPending
import TcpLayerTopDataGeneralGoReactCongDupQuiet
import TcpLayerTopDataGeneralGoReactCongFrames
import TcpLayerTopDataGeneralGoReactCongDupWindow
import TcpLayerTopDataGeneralGoReactCongSackEntry
import TcpLayerTopDataGeneralGoReactCongAckCong
import TcpLayerTopDataGeneralGoReactCongSameAckCongestion
import TcpLayerTopDataGeneralGoReactCongSameAckStep
import TcpLayerTopDataGeneralGoReactCongRecordBounds
import TcpLayerTopDataGeneralGoReactCongDupIff
import TcpLayerTopDataGeneralGoReactCongSackEntryStep

/-! # A congestion record after the same-ACK receive (`TcpLayerTopDataGeneralGoReactCong`)

`TcpLayerTopDataGeneralGoReact.goStep_slice_react` takes the reaction after
the receive as a `ReactionStep`: from the endpoint rules and no pending
obligations of the log ending in the receive (and any urgent report), the
same for the log with the reaction appended. This module gives that step for
a reaction of one `.congestion` record and an optional `cwndReduced`, from
the record's own justification against the log it follows.

* `noPending_snoc_reaction`, `noPending_append_reactions`: reaction entries
  open no endpoint obligation and close none, so a log without pending
  obligations keeps none.
* `tail_obligations_of_noPending`: the tail premises of
  `endpointTraceUntimed_snoc_nonWireReact` and `_snoc_cwndReduced` on a log
  without pending obligations whose last entry is not a CLOSE by the user
  timeout.
* `congestion_reaction_step`: the `ReactionStep` for
  `[.congestion t c] ++ optCwnd reduced t`.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataGeneralGoReactCongNoPending`: no pending endpoint obligations after reactions, and the congestion burst
- `TcpLayerTopDataGeneralGoReactCongDupQuiet`: a duplicate ACK that starts no fast retransmit, from the code
- `TcpLayerTopDataGeneralGoReactCongFrames`: RowFrame, RoundKeep, SackRoundRead, RoundRepair and ColdFrame
- `TcpLayerTopDataGeneralGoReactCongDupWindow`: the duplicate ACK's frame with the window changed or the same, and the fast round
- `TcpLayerTopDataGeneralGoReactCongSackEntry`: the SACK entry into fast recovery (RFC 6675 section 5)
- `TcpLayerTopDataGeneralGoReactCongAckCong`: the congestion state through the steps of the ACK check
- `TcpLayerTopDataGeneralGoReactCongSameAckCongestion`: same_ack_congestion: the congestion state after the ACK check on the same-ACK slice
- `TcpLayerTopDataGeneralGoReactCongSameAckStep`: the congestion record after the same-ACK receive against the RFC rule
- `TcpLayerTopDataGeneralGoReactCongRecordBounds`: the record's bounds from the actual ACK check
- `TcpLayerTopDataGeneralGoReactCongDupIff`: the duplicate ACK test against the log
- `TcpLayerTopDataGeneralGoReactCongSackEntryStep`: the SACK entry step on the same-ACK slice
-/
