import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.RecvOkCrossing
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Kept
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SndSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.WrittenEqAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Wrap
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.ObsKept
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RcvSync
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RtoFields
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.EmitTouchedStateSync
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.EmitTouchedStream
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss
import TcpLayer.Lemmas.Frame.V6Device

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
open TcpLayerTopRowsInvPlus (RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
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
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw rowPathCong_after_emit
  rowSackCong_after_emit recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section TouchedFields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}


theorem rowMatchesInc_after_emit_part2
   {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (_hnow : row.now = s'.clock)
    (_hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (_hack_iff : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (_hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (_hwin_le : tx.seg.header.flags.ack = true →
      (if tx.seg.isSyn then tx.seg.header.window.toNat
       else tx.seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
        row'.incarnation.recv.edge.val - row.incarnation.recv.next.val)
    (_hseq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
      s'.built.plan.seq.val + 1 = row.incarnation.send.una.val)
    (_hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hsr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
      s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize)
    (hfin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val)
    (hearly_fin : row.recv.fin = false →
      row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
    (ht_le : ∀ y ∈ entries inc.log, y.time ≤ tx.t)
    (hvu' : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hobl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more (handedOff || inc.start.isReopened))
    (hsyn_ack_ts : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true)
    (_hwire_ts : tx.seg.isSynAck = true →
      (!tx.seg.tsValues.isEmpty) = (match row.incarnation.agreed.stamps with
        | .On => true | .Off => false))
    (_hecn : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync)
    (_hsyn_sack : tx.seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      tx.seg.hasSackPermitted = true)
    (_hsyn_ws : tx.seg.isSynAck = true →
      (tx.seg.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off))
    (_hsss : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_sent_syns)
    (_hstk : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_ack_ts_stamps)
    (_hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (_htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (_hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val))
    (_hfw2 : row.state = .FinWait2 → ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val)
    (_hrfs : TcpLayerTopRowReads.RecvFinState row)
    (_hheld : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan)
    (_hstamps_ss : row.state = .SynSent → row.agreed.stamps = .Off)
    (_hka_urg : s'.built.plan.flags = arrive.ACK →
      s'.built.plan.seq.val < row.incarnation.send.una.val → tx.seg.header.flags.urg = false)
    (_hiss_guard : TcpLayerTopRowReads.IssGuard row)
    (_hfin_past : TcpLayerTopRowReads.FinPastIss row)
    (_hgateRow : TcpLayerTopRowRecovery.FastGate row inc)
    (_harm : row.send.una.val < row.send.max.val →
      row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s'.clock ∨ row.state = .Listen)
    (_hretrans : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .retrans_sync)
    (_hkarn : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .karn_sync)
    (_hidle_owed : row.keep_alive_owed = conn.KeepAlive.Owed → row.idle = conn.Idle.On)
    -- the owed SYN,ACK precedes our FIN and, before any SYN,ACK has gone, heads the queue
    -- (`RowReads.synack_head`)
    (_hhead : row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto)
    -- with SND.NXT at ISS a segment without SYN is the acknowledgment sent alone while the
    -- SYN,ACK's retransmission is held: it leaves the cursor at ISS (`plan_row`, `Conn::sent`)
    (_hkeep_cursor : row.send.next = row.send.iss → tx.seg.header.flags.syn = false →
      row'.send.next = row'.send.iss) :
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .agreed_sync ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .send_buf_bytes ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .fin_sent_iff ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .ka_owed_rxs_due ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .unsent_syn_no_syns ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_unacked_no_text ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .early_fin_below_edge ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_unacked_fin_sent ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_ack_peer_sync ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .fin_called_iff ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .fin_in_closing ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .orphan_release ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_recv_listen_carried ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .recv_buf_bytes ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .rx_urgent_sync ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .rx_urgent_floor ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .tw_una_max := by
  let nm := slotRecordId at_ row
  let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
  let sfx : List (Ev Msg) := [.entry (.sent tx more)]
  let inc2 := Inc.appendOwn inc sfx
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have ⟨hnc', hnl'⟩ := hcore.ne_closed_listen hft
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hentries' : entries inc2.log = entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hlog' : inc2.log = inc.log ++ [.entry (.sent tx more)] := appendOwn_log inc sfx
  have hobs := emit_obs_kept_all (mem := mem) (laws := laws) (config := config.places (slotRecordId at_ row)) (key := key)
    (l := l) (at_ := at_) (row := row) (inc := inc) (planSeq := s'.built.plan.seq) (tx := tx) (more := more)
    hft hrm0 hloc hno_rst htr0 ht_le hvu' hobl hsyn_ack_ts opened
  have hobs' : ∀ o ∈ emitAllKeptObs, o.Kept deviceMtu nm l inc (l ++ evs) sfx := by
    intro o ho; simpa only [evs, hxt] using hobs o ho
  have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
  have f_iss_una := hwf0.iss_le_una
  have f_una_nxt := hwf0.una_le_next
  have f_nxt_max := hwf0.next_le_max
  have f_max_span := hwf0.send_room
  have f_ed_lim := hwf0.edge_lt_limit
  dsimp only [conn.Conn.send, conn.Conn.recv] at f_iss_una f_una_nxt f_nxt_max f_max_span f_ed_lim
  have hedge_le : row.incarnation.recv.edge.val ≤ row'.incarnation.recv.edge.val := by
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]
  have hedge_lt' : row'.incarnation.recv.edge.val < seq.LIMIT.val - 1 := by
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · exact (hpost.ack_set ha).2.2.2.2.2.2.2.2.1
    · rw [(hpost.ack_clear (Classical.not_not.mp ha)).2.2.2.2]; exact f_ed_lim
  have hkf : keptPeerFin row' = keptPeerFin row := by
    unfold keptPeerFin
    dsimp only [conn.Conn.recv, conn.Conn.recv_cold] at hearly_fin ⊢
    simp only [hcore.recv_fin_eq, hcore.recv_next_eq, hcore.recv_cold_eq]
    by_cases hrf : row.incarnation.recv.fin = false
    swap
    · simp [hrf]
    rcases hearly_fin hrf with hfar | hlt
    · have hlim_lt : seq.LIMIT.val - 1 < seq.FAR.val := by
        rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
      have h1 : ¬ row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by
        rw [hfar]; omega
      have h2 : ¬ row.incarnation.recv_cold.early_fin.val < row.incarnation.recv.edge.val := by
        rw [hfar]; omega
      simp [h1, h2]
    · have hlt' : row.incarnation.recv_cold.early_fin.val < row'.incarnation.recv.edge.val := by omega
      simp [hlt, hlt']
  have hss_iff : row'.state = .SynSent ↔ row.state = .SynSent := by
    rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only [conn.Conn.state]; rw [e]
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
  have htw_iff : row'.state = .TimeWait ↔ row.state = .TimeWait := by
    rcases hcore.state_step with e | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · dsimp only [conn.Conn.state]; rw [e]
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
    · constructor <;> intro h <;> [change row'.incarnation.state = _ at h; change row.incarnation.state = _ at h] <;>
        [rw [e2] at h; rw [e1] at h] <;> cases h
  have hsr_imp : row'.state = .SynReceived → row.state = .SynReceived ∧ row'.reopen = row.reopen := by
    intro hsr'
    have hre := hpost.reopen_eq
    have hst := hpost.state_eq
    change row'.incarnation.state = .SynReceived at hsr'
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb, hsr'] at hst; simp only [↓reduceIte] at hst
      cases h0 : row.incarnation.state <;> simp [h0] at hst
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0] at hst hre; simp only [Bool.false_eq_true, ↓reduceIte] at hst hre
      exact ⟨hst.symm.trans hsr', hre⟩
  have hbit0_iff : s'.built.plan.flags.val.testBit 0 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) := by
    cases hb : s'.built.plan.flags.val.testBit 0
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_fin_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hf0 := (syn_fin_fin_eq _).mp h0
      have hv := congrArg UScalar.val hf0; rw [UScalar.val_and] at hv
      have : arrive.FIN.val = 2 ^ 0 := arrive.FIN_val
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  have hbit1_iff : s'.built.plan.flags.val.testBit 1 =
      (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) := by
    cases hb : s'.built.plan.flags.val.testBit 1
    · symm; apply Bool.eq_false_iff.mpr; intro hne
      apply bne_iff_ne.mp hne; apply (syn_fin_syn_eq _).mpr
      apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      have : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
      rw [this, Nat.and_two_pow, hb]; rfl
    · symm; apply bne_iff_ne.mpr; intro h0
      have hs0 := (syn_fin_syn_eq _).mp h0
      have hv := congrArg UScalar.val hs0; rw [UScalar.val_and] at hv
      have : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
      rw [this, Nat.and_two_pow, hb] at hv; simp at hv
  -- A SYN,ACK that repeats one already sent goes while our SYN is unacknowledged, so the
  -- log is not established and reads no congestion state yet.
  have hnest_of_repeat : RepeatsSynAck row s'.built.plan →
      established inc.agreed inc.proto = false := by
    intro repeated
    have bit1 : s'.built.plan.flags.val.testBit 1 = true :=
      hbit1_iff.trans (bne_iff_ne.mpr repeated.2.1)
    obtain ⟨seqIss, _, _⟩ := hff.syn_at_iss bit1
    have nextIss : row.incarnation.send.next = row.incarnation.send.iss := by
      rcases hff.syn_only_at_unacked bit1 with synSent | atIss
      · exfalso
        have flags := hff.syn_flags bit1
        simp only [synSent] at flags
        apply repeated.1
        rw [flags]
        rewrite [arrive.SYN_eq, arrive.ACK_eq]
        decide
      · exact atIss
    have lower : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := f_iss_una
    have middle : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := f_una_nxt
    have nextVal := congrArg UScalar.val nextIss
    have hui : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.una.val = row.incarnation.send.iss.val
      omega
    have hiss_max : row.send.iss.val < row.send.max.val := by
      have below : s'.built.plan.seq.val < row.incarnation.send.max.val := repeated.2.2.1
      have seqVal := congrArg UScalar.val seqIss
      change row.incarnation.send.iss.val < row.incarnation.send.max.val
      omega
    have hss0 := hrm0.snd_sync hft hiss_max
    unfold established
    rw [hss0.2.2.2.1, hui]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro _ hnss'
    have hnss : row.state ≠ .SynSent := fun h => hnss' (hss_iff.mpr h)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm0.agreed_sync hft hnss
    dsimp only [conn.Conn.agreed, conn.Conn.ends, TcpLayerTopFrame.appendOwn_agreed]
    rw [hcore.agreed_eq, hcore.ends_eq, hproto', TcpLayerTopTimersSendRfc.established_snoc_sent]
    refine ⟨a1, a2, a3, a4, a5, fun hest hcross' => ?_⟩
    have hsyn_f : tx.seg.isSyn = false := by
      unfold Segment.isSyn
      rw [hsyn_bit]
      by_contra h1
      have hb1 : s'.built.plan.flags.val.testBit 1 = true := by
        cases h : s'.built.plan.flags.val.testBit 1 with
        | true => rfl
        | false => exact absurd h h1
      rcases hff.syn_only_at_unacked hb1 with hss | hni
      · exact hnss hss
      · have hiss_lt_una : row.incarnation.send.iss.val < row.incarnation.send.una.val := by
          unfold established at hest
          simp only [Bool.and_eq_true] at hest
          have hlt_max : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
            by_contra hge
            have heq : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
            have hnil := (hrm0.unsent_syn_no_syns hft heq).1
            have hsf0 := (sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil).2
            rw [hsf0] at hest; cases hest.2
          have hsa := (hrm0.snd_sync hft hlt_max).2.2.2.1
          rw [hest.2] at hsa
          exact of_decide_eq_true hsa.symm
        have : row.incarnation.send.next.val = row.incarnation.send.iss.val := congrArg UScalar.val hni
        omega
    have hos_eq : ourSyns (inc.proto ++ [.sent tx]) = ourSyns inc.proto := by
      rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn_f]; simp
    have hcr_eq : crossingSyns (inc.proto ++ [.sent tx]) = crossingSyns inc.proto := by
      unfold crossingSyns; rw [hos_eq, TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    have hcs_eq : crossingOptionsSettled (inc.proto ++ [.sent tx]) = crossingOptionsSettled inc.proto := by
      unfold crossingOptionsSettled
      have hcas : crossingAckSeen (inc.proto ++ [.sent tx]) = crossingAckSeen inc.proto := by
        have hnis : tx.seg.isInitialSyn = false := by
          unfold Segment.isInitialSyn; unfold Segment.isSyn at hsyn_f; simp [hsyn_f]
        exact TcpProtoSpec.Progress.crossingAckSeen_snoc_sent _ tx hnis
      rw [hcas, hos_eq, TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
    rw [hcr_eq] at hcross'; rw [hcs_eq]; exact a6 hest hcross'
  ·
    intro _
    have hss_eq : sendStream (entries inc2.log) = sendStream (entries inc.log) := by
      rw [hentries']; unfold sendStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    have hts_eq : textStart row' = textStart row := by
      unfold textStart; dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcore.send_iss_eq]
    have hfa_eq : (match row'.send.fin with | .Sent at' => if at'.val < row'.send.una.val then 1 else 0 | _ => 0) =
        (match row.send.fin with | .Sent at' => if at'.val < row.send.una.val then 1 else 0 | _ => 0) := by
      dsimp only [conn.Conn.send]
      rw [hcore.send_una_eq, hpost.fin_eq]
      by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
      · rw [hfb]; simp only [↓reduceIte]
        have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
        have ⟨_, _, huna_le, _, _⟩ := hfinOk hbit0
        have hat_val : (UScalar.mk (ty := .U64) (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))).val =
            s'.built.plan.seq.val + s'.built.plan.text.val := by
          change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
          rw [BitVec.toNat_ofNat]
          have hlt : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
            have h64 : end1.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using end1.hBounds
            have hev := hcur.end_val
            omega
          exact Nat.mod_eq_of_lt hlt
        rw [hat_val]
        have hnot_lt : ¬ (s'.built.plan.seq.val + s'.built.plan.text.val < row.incarnation.send.una.val) := by omega
        simp only [hnot_lt, ↓reduceIte]
        cases hf0 : row.incarnation.send.fin with
        | None | Queued => rfl
        | Sent at0 =>
          have hge := hff.fin_sent_at_ge hbit0 at0 hf0
          have hnot_lt0 : ¬ (at0.val < row.incarnation.send.una.val) := by omega
          simp [hnot_lt0]
      · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hfb
        rw [hff0]; rfl
    have h0 := hrm0.send_buf_bytes hft
    dsimp only [Fld.holds, conn.Conn.send] at h0 ⊢
    rw [hss_eq, hts_eq, hcore.send_buffer_eq, hcore.send_iss_eq, hcore.send_una_eq]
    have hfa_eq' : (match row'.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) =
        (match row.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) := by
      dsimp only [conn.Conn.send] at hfa_eq; rw [hcore.send_una_eq] at hfa_eq; exact hfa_eq
    rcases h0 with ⟨h0a, h0b⟩
    have hfin_eq : (match row'.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) =
        (match row.incarnation.send.fin with | .Sent at' => if at'.val < row.incarnation.send.una.val then 1 else 0 | _ => 0) := hfa_eq'
    cases hf' : row'.incarnation.send.fin <;> cases hf : row.incarnation.send.fin <;>
      simp only [hf', hf] at hfin_eq h0a h0b ⊢
    all_goals
      try rw [hfin_eq]
      exact ⟨h0a, h0b⟩
  ·
    intro _
    dsimp only [conn.Conn.send]
    rw [hproto', TcpLayerTopTimersSendRfc.ourFinSeq_snoc_sent, hpost.fin_eq, hfin_bit, hno_rst, hbit0_iff]
    simp only [Bool.not_false, Bool.and_true]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]
      have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
      have ⟨howed, hbit1, huna_le, _, _⟩ := hfinOk hbit0
      have hfinseq : finSeqOf tx.seg = UInt32.ofNat (s'.built.plan.seq.val + s'.built.plan.text.val) := by
        unfold finSeqOf Segment.segLen
        rw [hdlen, hsyn_bit, hbit1, hfin_bit, hbit0, hseq]
        simp [UInt32.ofNat_add]
      have hat_val : (UScalar.mk (ty := .U64) (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val))).val =
          s'.built.plan.seq.val + s'.built.plan.text.val := by
        change (BitVec.ofNat 64 (s'.built.plan.seq.val + s'.built.plan.text.val)).toNat = _
        rw [BitVec.toNat_ofNat]
        have hlt : s'.built.plan.seq.val + s'.built.plan.text.val < 2 ^ 64 := by
          have h64 : end1.val < 2 ^ 64 := by simpa [UScalarTy.numBits] using end1.hBounds
          have hev := hcur.end_val
          omega
        exact Nat.mod_eq_of_lt hlt
      refine ⟨fun at' h => ?_, fun h => by rcases h with h | h <;> cases h⟩
      obtain rfl := conn.Fin.Sent.inj h
      rw [hat_val, hfinseq]
      cases hf0 : row.incarnation.send.fin with
      | None => exact absurd hf0 howed
      | Queued =>
        rw [(hrm0.fin_sent_iff hft).2 (Or.inr hf0)]; rfl
      | Sent at0 =>
        rw [(hrm0.fin_sent_iff hft).1 at0 hf0]
        simp only [Option.some_or, Option.some.injEq]
        rw [hfin_resent_at at0 hf0 hbit0]
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte, Option.or_none]
      exact hrm0.fin_sent_iff hft
  ·
    intro _ ho hmu hpu r hr
    obtain ⟨hcO, hnka⟩ := TcpLayerTopTimersBurstSent.sent_keep_alive_owed _ _ _ _ s'.clock row row'
      s'.built _hsent ho
    have hpu_eq : row'.incarnation.probes_unanswered = row.incarnation.probes_unanswered := by
      rw [hpost.probes_unanswered_eq]
      cases hi : row.incarnation.idle with
      | Off => rfl
      | On =>
        dsimp only
        rw [ite_eq_right (fun h => hnka ⟨hi, h⟩)]
    have hmax : row.send.max = row.send.una := by
      have h1 := hcur.max_val
      have h2 := hcur.una
      have h3 := ready.una_max
      have hm' : row'.incarnation.send.max.val = row'.incarnation.send.una.val := by
        change row'.send.max = row'.send.una at hmu
        rw [hmu]
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.max.val = row.incarnation.send.una.val
      rw [h2] at hm'
      change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at h3
      omega
    have hrx_eq : rxs inc2.proto = rxs inc.proto := by
      rw [hproto', TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    rw [hrx_eq] at hr
    have hms : row'.keep_alive_ms = row.keep_alive_ms := by
      change row'.settings.keep_alive_ms = row.settings.keep_alive_ms
      rw [hcore.settings_eq]
    rw [hms, hcore.now_eq]
    exact hrm0.ka_owed_rxs_due hft hcO hmax
      (by change 0 < row'.incarnation.probes_unanswered.val at hpu; rw [hpu_eq] at hpu; exact hpu)
      r hr
  ·
    intro _ hmeq
    dsimp only [conn.Conn.send] at hmeq
    rw [hcur.max_val, hcore.send_iss_eq] at hmeq
    have hmeq0 : row.incarnation.send.max.val = row.incarnation.send.iss.val := by omega
    have hsyn_f : tx.seg.isSyn = false := by
      unfold Segment.isSyn
      rw [hsyn_bit]
      by_contra ht
      have hb1 : s'.built.plan.flags.val.testBit 1 = true := Bool.eq_true_of_not_eq_false ht
      obtain ⟨hseq_iss, _, _⟩ := hff.syn_at_iss hb1
      have hs_b : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true := by
        rw [← hbit1_iff]; exact hb1
      have hev := hcur.end_val
      rw [hseq_iss, hs_b] at hev; simp only [↓reduceIte] at hev
      omega
    rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn_f,
      TcpLayerTopInv.peerSyn_snoc_nonRx_keep _ _ (fun _ h => by cases h)]
    obtain ⟨hns0, hmw0, hwu0⟩ := hrm0.unsent_syn_no_syns hft hmeq0
    refine ⟨by simpa using hns0, ?_, ?_⟩
    · show row'.incarnation.send.max_window.val = _
      rw [hcore.send_max_window_eq]; exact hmw0
    · show WndUnsetSync row'.incarnation.send.wl1 row'.incarnation.recv.irs
        row'.incarnation.send.wl2 row'.incarnation.send.iss _ none
      rw [hcore.send_wl1_eq, hcore.recv_irs_eq, hcore.send_wl2_eq, hcore.send_iss_eq]
      exact hwu0
  ·
    intro _ hui' hfw1'
    dsimp only [conn.Conn.send] at hui'
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hcore.send_buffer_eq]
    rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, e2⟩
    · exact hrm0.syn_unacked_no_text hft hui' (e.symm.trans hfw1')
    · -- `row.state = .SynReceived → row'.state = .FinWait1` (only when FIN bit is set!)
      have hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true := by
        by_contra hnf
        have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hnf
        have hs := hpost.state_eq; rw [hff0] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        change row'.incarnation.state = .FinWait1 at hfw1'
        rw [hfw1', e1] at hs; cases hs
      exact hsr_fin_buf e1 hui' (by rw [hbit0_iff]; exact hfb)
    · -- `row.state = .Established` contradicts `hui' : una = iss` via `syn_una_iss_sync`!
      exfalso
      rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hui' with h | h | h | h <;>
        (change row.incarnation.state = _ at h; rw [e1] at h; cases h)
    · change row'.incarnation.state = .FinWait1 at hfw1'; rw [e2] at hfw1'; cases hfw1'
  ·
    intro _ hrf'
    have hrf0 : row.recv.fin = false := by
      dsimp only [conn.Conn.recv] at hrf' ⊢
      rw [hcore.recv_fin_eq] at hrf'
      exact hrf'
    rcases hrm0.early_fin_below_edge hft hrf0 with h | ⟨hns, h⟩
    · left
      dsimp only [conn.Conn.recv_cold] at h ⊢
      rw [hcore.recv_cold_eq]
      exact h
    · right
      refine ⟨fun hs => hns (hss_iff.mp hs), ?_⟩
      dsimp only [conn.Conn.recv_cold, conn.Conn.recv] at h ⊢
      rw [hcore.recv_cold_eq]
      omega
  ·
    intro _ hui' hst'
    dsimp only [conn.Conn.send] at hui' ⊢
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hpost.fin_eq]
    split
    · intro h; cases h
    · rename_i hnf
      have hs := hpost.state_eq
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hs
      have hst : row.state = .FinWait1 ∨ row.state = .Closing := by
        change row.incarnation.state = _ ∨ row.incarnation.state = _
        rw [← hs]; exact hst'
      exact hrm0.syn_unacked_fin_sent hft hui' hst
  ·
    intro _ hst' hui'
    dsimp only [conn.Conn.send, conn.Conn.recv] at hui' ⊢
    rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
    rw [hproto', TcpLayerTopTimersSendRfc.peerSyn_snoc_sent, hcore.recv_next_eq]
    have hst : row.state = .SynReceived := by
      rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩
      · exact e.symm.trans hst'
      · exact e1
      · exfalso
        rcases (hRows.syn_una_iss_sync at_ row hslot hft).2 hui' with h | h | h | h <;>
          (change row.incarnation.state = _ at h; rw [e1] at h; cases h)
      · change row'.incarnation.state = _ at hst'; rw [e2] at hst'; cases hst'
    exact hrm0.syn_ack_peer_sync hft hst hui'
  ·
    intro _
    have hcl := (hobs' .calls (by decide)).2.2.1
    dsimp only [conn.Conn.send]
    rw [hcl, hpost.fin_eq]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]
      have hbit0 : s'.built.plan.flags.val.testBit 0 = true := by rw [hbit0_iff]; exact hfb
      have howed : row.incarnation.send.fin ≠ conn.Fin.None := (hfinOk hbit0).1
      exact ⟨fun _ => (hrm0.fin_called_iff hft).mp howed, fun _ h => by cases h⟩
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hrm0.fin_called_iff hft
  ·
    intro hcl'
    dsimp only [conn.Conn.send]
    rw [hpost.fin_eq]
    by_cases hfb : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true
    · rw [hfb]; simp only [↓reduceIte]; intro h; cases h
    · have hff0 : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false :=
        Bool.eq_false_iff.mpr hfb
      have hst_eq : row'.state = row.state := by
        change row'.incarnation.state = row.incarnation.state
        rw [hpost.state_eq, hff0]; rfl
      rw [hff0]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hst_eq] at hcl'
      exact hrm0.fin_in_closing hcl'
  ·
    intro _ hasFin released
    have hadFin : row.send.fin ≠ .None := by
      intro noFin
      have noNew : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = false := by
        cases present : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8)
        · rfl
        · exact ((hfinOk (by rw [hbit0_iff]; exact present)).1 noFin).elim
      apply hasFin
      change row'.incarnation.send.fin = .None
      rw [hpost.fin_eq, noNew]
      exact noFin
    rw [hentries']
    exact (hrm0.orphan_release hft hadFin
      (hcore.orphaned_eq ▸ released)).append (congrArg (·.fin_timeout_ms) hcore.settings_eq)
  ·
    intro hsr' hop'
    obtain ⟨hsr, _⟩ := hsr_imp hsr'
    dsimp only [conn.Conn.opened] at hop'
    rw [hcore.opened_eq] at hop'
    have hns : phase inc.agreed inc.proto ≠ .start := by
      have hp := hrm0.phase_eq
      rw [hp]; unfold rowPhase; rw [hsr]; intro h; cases h
    have hlc_eq : listenCarried inc2.agreed inc2.log = listenCarried inc.agreed inc.log := by
      dsimp only [inc2, TcpLayerTopFrame.appendOwn_agreed]
      rw [hlog']
      apply listenCarried_snoc_sent_ne_start inc.agreed inc.log tx more
      rw [TcpLayerTopHandshakeSynRecvRstObsEnd.entries_snoc_sent,
        TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
      exact phase_ne_start_snoc_sent inc.agreed inc.proto tx hns
    have hawaits := hobs' .awaits (by decide)
    simp only [Obs.Kept, TcpLayerTopFrame.keptOf] at hawaits
    dsimp only [Fld.holds, conn.Conn.ends, TcpLayerTopFrame.appendOwn_start]
    rw [hlc_eq, hawaits, hcore.bound_eq, hcore.ends_eq]
    exact hrm0.syn_recv_listen_carried hsr hop'
  ·
    intro _ hnss'
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    have hrcvd : rcvdData inc.agreed (inc.proto ++ [.sent tx]) = rcvdData inc.agreed inc.proto := by
      unfold rcvdData; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]; simp
    have hacc : acceptedBytes inc.agreed (inc.proto ++ [.sent tx]) = acceptedBytes inc.agreed inc.proto := by
      unfold acceptedBytes; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpo : peerOctets inc.agreed (inc.proto ++ [.sent tx]) = peerOctets inc.agreed inc.proto :=
      congrArg RecvOctets.stream (recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx
        (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc))
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold]
    rw [hproto', hrs_eq, hrcvd, hacc, hpo, hcore.recv_buffer_eq, hcore.recv_next_eq, hcore.recv_fin_eq, hcore.recv_irs_eq,
      hcore.recv_cold_eq]
    obtain ⟨count, next, consumed, octets⟩ := hrm0.recv_buf_bytes hft (fun h => hnss' (hss_iff.mpr h))
    refine ⟨count, next, consumed, fun held => octets fun ⟨gone, waits⟩ => held ⟨hcore.orphaned_eq.trans gone, ?_⟩⟩
    rcases hcore.state_step with same | ⟨was, -⟩ | ⟨was, -⟩ | ⟨was, -⟩
    · exact waits.imp same.trans same.trans
    all_goals exact absurd ⟨gone, waits⟩ (LetGo.not_of_state was)
  ·
    intro _ hnss' hrf'
    have hrc : rcvUpOffset inc.agreed (inc.proto ++ [.sent tx]) = rcvUpOffset inc.agreed inc.proto := by
      unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold] at hrf' ⊢
    rw [hcore.recv_fin_eq] at hrf'
    rw [hproto', hrc, hrs_eq, hcore.recv_cold_eq, hcore.recv_urgent_eq, hcore.recv_irs_eq]
    exact hrm0.rx_urgent_sync hft (fun h => hnss' (hss_iff.mpr h)) hrf'
  ·
    intro _ hnss' hrf'
    have hrc : rcvUpOffset inc.agreed (inc.proto ++ [.sent tx]) = rcvUpOffset inc.agreed inc.proto := by
      unfold rcvUpOffset
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrs_eq : receivedStream (entries inc2.log) = receivedStream (entries inc.log) := by
      rw [hentries']; unfold receivedStream; congr 1; rw [List.filterMap_append]; exact List.append_nil _
    dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv, conn.Conn.recv_cold] at hrf' ⊢
    rw [hcore.recv_fin_eq] at hrf'
    rw [hproto', hrc, hrs_eq, hcore.recv_cold_eq, hcore.recv_urgent_eq, hcore.recv_irs_eq]
    exact hrm0.rx_urgent_floor hft (fun h => hnss' (hss_iff.mpr h)) hrf'
  ·
    intro htw'
    have htw : row.state = .TimeWait := htw_iff.mp htw'
    have hum0 := hrm0.tw_una_max htw
    obtain ⟨htxt0, hsf0⟩ := hff.tw_ack_only htw
    have heq_end : end1.val = s'.built.plan.seq.val := by
      rw [hcur.end_val, htxt0, hsf0]; simp
    have hsq : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
    refine ⟨UScalar.eq_of_val_eq (by
      dsimp only [conn.Conn.send]; rw [hcore.send_una_eq, hcur.max_val]
      have h1 : row.incarnation.send.una.val = row.incarnation.send.max.val := congrArg UScalar.val hum0
      omega), ?_⟩
    dsimp only [conn.Conn.keep_alive_owed]
    exact hpost.keep_alive_owed_no (hrm0.tw_probe_clear htw)

end TouchedFields

end TcpLayerTopTimersRowEmitResidual
