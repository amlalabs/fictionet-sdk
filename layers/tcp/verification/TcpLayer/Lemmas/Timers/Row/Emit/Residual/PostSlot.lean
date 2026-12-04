import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Data.General.Go.Reads.Reopens
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Handshake.Conn.Specs
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Timers.Row.Emit.Active
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.Rows
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.NotBefore
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Changed.Due
/-! # TcpLayerTopTimersRowEmitResidual: the unconditional post_slot discharge -/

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

section PostSlot

/-- Combined `post_slot` discharge (`ChangedRows ∧ ChangedNotBefore ∧ ChangedDue`) across `Layer.emit`. -/
theorem post_slot_after_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hclk : s''.clock = s'.clock)
    (holdClock : EcnHoldClock row s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hno_rst : tx.seg.header.flags.rst = false)
    (hack_bit : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 → tx.seg.header.flags.ack = true)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hmax_bound : row.send.max.val < end1.val →
      end1.val < seq.LIMIT.val ∧ end1.val - row.send.una.val + finRoom row'.send.fin ≤ 1073741826)
    (h_closing_no_queued : row.state = .Closing → row.send.una = row.send.iss →
      row.send.fin ≠ conn.Fin.Queued)
    (h_unacked_rx_le :
      (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      ∀ idx rx q, idx < inc.proto.length →
        inc.proto[idx]? = some (.received rx) →
        TcpProtoSpec.needsAck inc.agreed (inc.proto.take idx) rx = true →
        TcpProtoSpec.receiveArrival inc.agreed (inc.proto.take idx)
          (TcpProtoSpec.receiveState inc.agreed (inc.proto.take idx)) rx = some q →
        (∀ k t, idx < k → k < inc.proto.length → inc.proto[k]? = some (.sent t) →
          TcpProtoSpec.acksRx inc.agreed (inc.proto.take idx) rx t = false) →
        le32 q.next (UInt32.ofNat row.incarnation.recv.next.val) = true) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedRows mem laws config key s'' cs' (l ++ evs) at_ row' inc2 ∧
    ChangedNotBefore mem laws s'' cs' (l ++ evs) at_ row' inc2 ∧
    ChangedDue mem laws s'' cs' (l ++ evs) at_ row' inc2 :=
  ⟨changedRows_after_emit hRows hslot hslot'' ready hfinOk hspan hnow hsent hcore hcur hpost hff
      hcs_nm hrm0 hrm' hmax_bound h_closing_no_queued,
   changedNotBefore_after_emit hRows hNB hslot hclk ready hnow hsent hcore hcur hpost hcs_nm hrm0 hrm',
   changedDue_after_emit hRows hDue hslot hclk holdClock ready hsent hcore hcur hpost hcs_nm hrm0 hrm'
      hno_rst hack_bit hack_val h_unacked_rx_le⟩

end PostSlot

#print axioms post_slot_after_emit

end TcpLayerTopTimersRowEmitResidual
