import TcpLayerTopDataArriveRfcCoreLists
import TcpLayerTopDataArriveRfcCoreNonProcess
import TcpLayerTopDataArriveRfcCoreEndpoint
import TcpLayerTopDataArriveRfcCoreTraces
import TcpLayerTopDataArriveRfcCoreRowMatch
import TcpLayerTopDataArriveRfcCoreStep

/-! # Phase 2 arrival RFC-to-row core (`TcpLayerTopDataArriveRfcCore`)

Provides the invariant-preserving RFC bridge for synchronized non-FIN arrivals:
* `ack_mitigation_ext`, `ack_acceptable_ext`, `ackAction_sync_ext`: extends
  `TcpLayerArrive.ackAction_sync` from `N ≤ U + 2^30` to `N ≤ U + 2^30 + 2`
  (matching `RowsInv.slot_wf`).
* Pure `TcpProtoSpec` state-invariance lemmas for non-`.process` arrivals
  (`IsNonProcessReply`: `.replyAck` or `.dropSilent`), including
  `receiveState_fin_contained`, `recvOctets_held_subset_queued`,
  `agreedOk_snoc_nonProcess`, `noPendingEndpointObligations_snoc_nonProcessReply`,
  and `validTraceUntimed_snoc_nonProcess_open`.
* `rowMatchesInc_snoc_nonProcess_open`: preserves all 28 fields of
  `RowMatchesInc` for any non-`.process` arrival on an open data row
  (PAWS/out-of-window, out-of-order RST challenge, SYN challenge, non-ACK drop,
  bad-ACK reply).
* `arrive_nonProcess_step_rel`: full `TcpTopRel` + `At` + `OnTime` step for all
  non-`.process` open-row arrivals.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataArriveRfcCoreLists`: list and serial helpers, the extended ACK check, receiveState and recvOctets invariants
- `TcpLayerTopDataArriveRfcCoreNonProcess`: observers unchanged by a non-process arrival (IsNonProcessReply)
- `TcpLayerTopDataArriveRfcCoreEndpoint`: endpoint-level observers of Entry.received and pending endpoint obligations
- `TcpLayerTopDataArriveRfcCoreTraces`: ValidTraceUntimed and EndpointTraceUntimed for a non-process open arrival
- `TcpLayerTopDataArriveRfcCoreRowMatch`: RowMatchesInc kept by a non-process open-row arrival
- `TcpLayerTopDataArriveRfcCoreStep`: the TcpTopRel, At and OnTime step for a non-process open-row arrival
-/
