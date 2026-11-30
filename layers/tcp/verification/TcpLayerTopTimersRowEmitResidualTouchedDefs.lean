import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopDataGeneralGoReadsReopens
import TcpLayerTopDataSend
import TcpLayerTopHandshakeHostReadsSwap
import TcpLayerTopTimersEmitRow
import TcpLayerTopHandshakeConnSpecs
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeSynRecvRstObs
import TcpLayerTopHandshakeSynRecvCrossingAgreed
import TcpLayerTopHandshakeSynRecvRstObsEnd
import TcpLayerTopHandshakeSynRecvRstTrace
import TcpLayerTopHandshakeSynSentDropRow
import TcpLayerTopTimersTickShared
import TcpLayerTopTimersRowEmitActive
import TcpLayerTopRowPeerFinSynAcked
import TcpProtoSpec.Progress

/-! # TcpLayerTopTimersRowEmitResidual: EmitTouchedResidual: the touched fields the emit leaves to its caller -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit prepare_row_origin_spec
  emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual rowEmitInputs_of_residual
  timer_row_emit_of_residual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section TouchedFields

/-- Irreducible residual `RowMatchesInc` fields for a single `Layer.emit` step (every other
field of the 62-field `RowMatchesInc` structure is discharged unconditionally inside
`rowMatchesInc_after_emit_of_minimal` via `TcpLayerTopFrame.rowMatchesInc_frame`). -/
structure EmitTouchedResidual {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l' : List (CallsEv Msg)) (nm : Nat) (row' : conn.Conn Bf Rn) (inc2 : Inc Msg) : Prop where
  our_syns_ws : Fld.holds lwB lwE l' nm row' inc2 .our_syns_ws
  cong_sync : Fld.holds lwB lwE l' nm row' inc2 .cong_sync
  ts_sync : Fld.holds lwB lwE l' nm row' inc2 .ts_sync
  alive_sync : Fld.holds lwB lwE l' nm row' inc2 .alive_sync
  retrans_sync : Fld.holds lwB lwE l' nm row' inc2 .retrans_sync
  retrans_timer_ge_lastSend : Fld.holds lwB lwE l' nm row' inc2 .retrans_timer_ge_lastSend
  karn_sync : Fld.holds lwB lwE l' nm row' inc2 .karn_sync

end TouchedFields

end TcpLayerTopTimersRowEmitResidual
