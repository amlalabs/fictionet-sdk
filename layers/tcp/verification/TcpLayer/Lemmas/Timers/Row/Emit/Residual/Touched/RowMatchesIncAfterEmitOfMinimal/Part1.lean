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
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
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


theorem rowMatchesInc_after_emit_part1
   {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (_hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hnow : row.now = s'.clock)
    (_hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hff : PlanFlagFacts row s'.built.plan)
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (_hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (_hwin_le : tx.seg.header.flags.ack = true →
      (if tx.seg.isSyn then tx.seg.header.window.toNat
       else tx.seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
        row'.incarnation.recv.edge.val - row.incarnation.recv.next.val)
    (hseq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
      s'.built.plan.seq.val + 1 = row.incarnation.send.una.val)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (_hsr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
      s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize)
    (_hfin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val)
    (hearly_fin : row.recv.fin = false →
      row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
    (_ht_le : ∀ y ∈ entries inc.log, y.time ≤ tx.t)
    (_hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]))
    (_hobl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more (handedOff || inc.start.isReopened))
    (_hsyn_ack_ts : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty))
    (_opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true)
    (hwire_ts : tx.seg.isSynAck = true →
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
    (htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val))
    (_hfw2 : row.state = .FinWait2 → ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val)
    (_hrfs : TcpLayerTopRowReads.RecvFinState row)
    (hheld : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan)
    (_hstamps_ss : row.state = .SynSent → row.agreed.stamps = .Off)
    (hka_urg : s'.built.plan.flags = arrive.ACK →
      s'.built.plan.seq.val < row.incarnation.send.una.val → tx.seg.header.flags.urg = false)
    (hiss_guard : TcpLayerTopRowReads.IssGuard row)
    (hfin_past : TcpLayerTopRowReads.FinPastIss row)
    (_hgateRow : TcpLayerTopRowRecovery.FastGate row inc)
    (harm : row.send.una.val < row.send.max.val →
      row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s'.clock ∨ row.state = .Listen)
    (_hretrans : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .retrans_sync)
    (_hkarn : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .karn_sync)
    (hidle_owed : row.keep_alive_owed = conn.KeepAlive.Owed → row.idle = conn.Idle.On)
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
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .alive_sync ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .retrans_timer_ge_lastSend ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_recv_crossing_offer ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .phase_eq ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .snd_sync ∧
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .unacked_rx_le := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have hnow' : row.now = s'.clock := hnow
    have a_iss : row.send.iss.val = row.incarnation.send.iss.val := rfl
    have a_una : row.send.una.val = row.incarnation.send.una.val := rfl
    have a_nxt : row.send.next.val = row.incarnation.send.next.val := rfl
    have a_max : row.send.max.val = row.incarnation.send.max.val := rfl
    have hwfA := hRows.slot_wf at_ row hslot
    have hkaf : row.incarnation.keep_alive_from.val ≤ row.now.val := by
      have h := (hwfA.connected hft).keep_alive_from
      exact h
    have hlen : row.sacked.len.val ≤ ((runsLaw laws).view row.sacked.rows).length :=
      hwfA.sack_board.len_le
    have hc3 := hheld.2.2.1 (runsLaw laws) f_iss_una f_una_nxt f_nxt_max
    have hc6 := hheld.2.2.2.2.1
    have hsle : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
    -- The native keep-alive test of `idle_sent` (alive.rs).
    have hshape : s'.built.plan.seq.val < row.incarnation.send.una.val ∧ s'.built.plan.text = 0#u64 ∧
        (s'.built.plan.flags &&& arrive.FIN) = 0#u8 →
        s'.built.plan.seq.val + 1 = row.incarnation.send.next.val ∧
        row.incarnation.send.max = row.incarnation.send.una ∧
        s'.built.plan.text.val = 0 ∧ s'.built.plan.flags = arrive.ACK := by
      rintro ⟨hlt, _, _⟩
      exact hc3.resolve_left fun above => absurd hlt (Nat.not_lt.mpr above.1)
    have hshape_iss : s'.built.plan.seq.val + 1 = row.incarnation.send.next.val →
        row.incarnation.send.max = row.incarnation.send.una →
        s'.built.plan.flags = arrive.ACK →
        row.incarnation.send.iss.val < row.incarnation.send.una.val := by
      intro h1 h2 h4
      have h2v := congrArg UScalar.val h2
      by_contra hle
      have hni : row.incarnation.send.next = row.incarnation.send.iss :=
        UScalar.eq_of_val_eq (by omega)
      rcases hc6 hni with hb | hb
      · rw [h4, ack_bit1_false] at hb; cases hb
      · have := congrArg UScalar.val hb
        have := TcpEffect.una_le_emptySeqOf (f_una_nxt.trans f_nxt_max)
        omega
    have hiff : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true ↔
        (s'.built.plan.seq.val < row.incarnation.send.una.val ∧ s'.built.plan.text = 0#u64 ∧
          (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := by
      constructor
      · intro hkf
        obtain ⟨hsa, hun, hsq⟩ := keepAliveForm_facts hkf
        by_cases hm : row.send.iss.val < row.send.max.val
        · obtain ⟨_, hsu, hsn, _⟩ := hrm0.snd_sync hft hm
          rcases hc3 with ⟨hge, _⟩ | ⟨h1, h2, h3, h4⟩
          · exfalso
            rw [hsu, hsn] at hun
            have hu := congrArg UInt32.toNat hun
            rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at hu
            have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val := by
              clear * - hu f_una_nxt f_nxt_max f_max_span
              change row.incarnation.send.una.val % 4294967296 = row.incarnation.send.max.val % 4294967296 at hu
              omega
            rw [hseq, hsn] at hsq
            have hq := congrArg UInt32.toNat hsq
            rw [TcpLayerArrive.ofNat32, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at hq
            have h1v : (1 : UInt32).toNat = 1 := rfl
            rw [h1v] at hq
            omega
          · refine ⟨by have := congrArg UScalar.val h2; omega, UScalar.eq_of_val_eq (by rw [h3]; rfl), ?_⟩
            rw [h4]
            apply UScalar.eq_of_val_eq
            rw [UScalar.val_and]
            simp [arrive.ACK_eq, arrive.FIN_eq]
        · exfalso
          have hmi : row.send.max.val = row.send.iss.val := by
            have : row.send.iss.val ≤ row.send.max.val := by
              change row.incarnation.send.iss.val ≤ row.incarnation.send.max.val; omega
            omega
          have hnil := (hrm0.unsent_syn_no_syns hft hmi).1
          rw [TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _ hnil] at hsa
          cases hsa
      · intro hn
        obtain ⟨h1, h2, h3, h4⟩ := hshape hn
        have hiu := hshape_iss h1 h2 h4
        have h2v := congrArg UScalar.val h2
        have hm : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        obtain ⟨_, hsu, hsn, hsa, _⟩ := hrm0.snd_sync hft hm
        have hack_t : tx.seg.header.flags.ack = true :=
          hack_iff.mpr (by rw [h4]; exact and_ack_ne_zero_of_bit4 ack_bit4_true)
        have hsyn_f : tx.seg.header.flags.syn = false := by rw [hsyn_bit, h4]; exact ack_bit1_false
        have hfin_f : tx.seg.header.flags.fin = false := by rw [hfin_bit, h4]; exact ack_bit0_false
        have hurg_f : tx.seg.header.flags.urg = false := hka_urg h4 (by omega)
        have hlen0 : tx.seg.data.length = 0 := by rw [hdlen]; exact h3
        have hnx : UInt32.ofNat row.send.max.val - 1 = UInt32.ofNat s'.built.plan.seq.val := by
          rw [show row.send.max.val = s'.built.plan.seq.val + 1 by
            change row.incarnation.send.max.val = _; omega, ← TcpLayerSegmentFin.ofNat32_add]
          simp
        have hmu' : UInt32.ofNat row.send.una.val = UInt32.ofNat row.send.max.val := by
          rw [show row.send.una.val = row.send.max.val by
            change row.incarnation.send.una.val = row.incarnation.send.max.val; omega]
        have hiu' : row.send.iss.val < row.send.una.val := hiu
        unfold keepAliveForm
        rw [hsa, hsu, hsn, hack_t, hsyn_f, hfin_f, hno_rst, hurg_f, hseq, hlen0, hnx, hmu']
        simp [hiu']
    have starts : row.idle = .On →
        (keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true →
          row'.keep_alive_from = row.now) ∧
        (keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false →
          row'.keep_alive_from = row.keep_alive_from) := by
      intro hon
      have hon' : row.incarnation.idle = .On := hon
      refine ⟨fun hkf => ?_, fun hkf => ?_⟩
      · show row'.incarnation.keep_alive_from = row.now
        rw [hpost.keep_alive_from_eq, hon']
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hkf)), hnow]
      · show row'.incarnation.keep_alive_from = row.incarnation.keep_alive_from
        rw [hpost.keep_alive_from_eq, hon']
        dsimp only
        rw [ite_eq_right_of_eq_false _ _
          (eq_false fun shape => by rw [hiff.mpr shape] at hkf; cases hkf)]
    refine TcpLayerTopTimersRowEmitActive.alive_sync_after_emit hft hrm0 hcore
      (by rw [hxt, hnow']) ⟨fun hkf => ?_, fun hkf => ?_⟩ hcore.last_heard_eq ?_
      (TcpLayerTopTimersRowEmitActive.adoptedZero_snoc_sent _ _ _) ?_ ⟨fun hkf => ?_, fun hkf => ?_⟩
      starts ready.una_max (by
        show row.incarnation.send.max.val ≤ row'.incarnation.send.max.val
        rw [hcur.max_val]; exact Nat.le_max_right _ _)
    · have hn := hiff.mp hkf
      refine ⟨?_, fun hon => ?_⟩
      · show row'.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val + 1
        rw [hpost.probes_unanswered_eq]
        split
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
          rw [core.num.U8.saturating_add_val_eq]
          have hm : UScalar.max .U8 = 255 := by
            simp [UScalar.max, U8.max, U8.numBits, UScalarTy.numBits]
          rw [hm]
          have h1 : (1#u8 : U8).val = 1 := rfl
          omega
        · omega
      · have hon' : row.incarnation.idle = .On := hon
        show row.now.val ≤ row'.incarnation.keep_alive_from.val
        rw [hpost.keep_alive_from_eq, hon']
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hn), ← hnow']
    · have hn : ¬ (s'.built.plan.seq.val < row.incarnation.send.una.val ∧ s'.built.plan.text = 0#u64 ∧
          (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := fun h => by
        rw [hiff.mpr h] at hkf; cases hkf
      show row'.incarnation.probes_unanswered = row.incarnation.probes_unanswered
      rw [hpost.probes_unanswered_eq]
      split
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
      · rfl
    · intro hon
      have hon' : row.incarnation.idle = .On := hon
      show row.incarnation.keep_alive_from.val ≤ row'.incarnation.keep_alive_from.val
      rw [hpost.keep_alive_from_eq, hon']
      dsimp only
      split
      · rw [← hnow']; exact hkaf
      · exact Nat.le_refl _
    · intro hntw
      have hps := hpost.probe_sent
      by_cases hc : row.incarnation.send.window = 0#u64 ∧ (s'.built.plan.flags &&& arrive.SYN) = 0#u8 ∧
          TcpEffect.ProbeText row.incarnation.send s'.built.plan
      · obtain ⟨hw, hs, probe⟩ := hc
        obtain ⟨one, hsq⟩ := probe
        have ht1 : s'.built.plan.text.val = 1 := by rw [one]; rfl
        have ht : 0 < s'.built.plan.text.val := by omega
        have hb1 : s'.built.plan.flags.val.testBit 1 = false := by
          cases hb : s'.built.plan.flags.val.testBit 1 with
          | false => rfl
          | true =>
            exfalso
            have := (hff.syn_at_iss hb).2.1
            rw [this] at ht; exact absurd ht (by decide)
        have hst_ok : (match row.incarnation.state with
            | .Closed | .Listen | .SynSent => false | _ => true) = true := by
          have hnss : row.incarnation.state ≠ .SynSent := fun hss => by
            rw [(hff.synSent_only hss).2.2] at hb1; cases hb1
          have hft0 : HasFourTuple row.incarnation.state := hft
          cases hst : row.incarnation.state <;> first
            | rfl
            | (rw [hst] at hft0; exact hft0.elim)
            | exact absurd hst hnss
        have hNo := hps.2 hw hst_ok hs ⟨one, hsq⟩
        refine ⟨fun _ => hNo, fun hne => ?_⟩
        exfalso
        -- the segment is the zero-window probe of `isEffProbe`
        have hwv : row.incarnation.send.window.val = 0 := by rw [hw]; rfl
        have hiu := htext_acked ht
        have hm : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        have hss := hrm0.snd_sync hft hm
        obtain ⟨_, hsu, _, hsa, _, hwnd, _⟩ := hss
        have hsa_t : (sndState inc.agreed inc.proto).synAcked = true := by
          rw [hsa]; exact decide_eq_true hiu
        have hwnd_some := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hsa_t
        obtain ⟨w, hw_eq⟩ := Option.isSome_iff_exists.mp hwnd_some
        obtain ⟨_, _, heff⟩ := hwnd hntw w.1 w.2.1 w.2.2 hw_eq
        have hseq' : tx.seg.header.seq = UInt32.ofNat row.send.una.val := by rw [hseq, hsq]
        have hwv' : row.send.window.val = 0 := hwv
        have hT : isEffProbe inc.agreed inc.proto tx.seg = true := by
          unfold isEffProbe adoptedZero effectiveWindow Segment.firstDataSeq
          dsimp only
          rw [hw_eq, hdlen, hsyn_bit, hb1, hseq', hsu, ht1, heff, hwv']
          simp
        rw [hT] at hne; cases hne
      · have hkeep := hps.1 hc
        refine ⟨fun hep => absurd ?_ hc, fun _ => hkeep⟩
        unfold isEffProbe at hep
        simp only [Bool.and_eq_true, beq_iff_eq] at hep
        obtain ⟨⟨hl1, first⟩, hadz⟩ := hep
        have ht : 0 < s'.built.plan.text.val := by rw [← hdlen, hl1]; decide
        have hiu := htext_acked ht
        have hm : row.send.iss.val < row.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
        obtain ⟨_, hsu, _, _, _, hwnd, _⟩ := hrm0.snd_sync hft hm
        unfold adoptedZero effectiveWindow at hadz
        dsimp only at hadz
        cases hw_eq : (sndState inc.agreed inc.proto).wnd with
        | none => rw [hw_eq] at hadz; simp at hadz
        | some w =>
          rw [hw_eq] at hadz
          simp only [Option.map_some, Option.any_some, beq_iff_eq] at hadz
          obtain ⟨_, _, heff⟩ := hwnd hntw w.1 w.2.1 w.2.2 hw_eq
          have hb1 : s'.built.plan.flags.val.testBit 1 = false := by
            cases hb : s'.built.plan.flags.val.testBit 1 with
            | false => rfl
            | true =>
              exfalso
              have := (hff.syn_at_iss hb).2.1
              rw [this] at ht; exact absurd ht (by decide)
          have one : s'.built.plan.text.val = 1 := by rw [← hdlen, hl1]
          have atUna : s'.built.plan.seq.val = row.incarnation.send.una.val := by
            unfold Segment.firstDataSeq at first
            rw [hsyn_bit, hb1, hseq, hsu] at first
            have same := congrArg UInt32.toNat first
            simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_ofNat'] at same
            have low := hheld.2.1 (runsLaw laws) f_iss_una f_una_nxt f_nxt_max (Or.inl ht)
            change _ = row.incarnation.send.una.val % 4294967296 at same
            omega
          refine ⟨UScalar.eq_of_val_eq (by show row.send.window.val = 0; rw [← heff]; exact hadz), ?_,
            UScalar.eq_of_val_eq one, UScalar.eq_of_val_eq atUna⟩
          apply UScalar.eq_of_val_eq
          rw [UScalar.val_and]
          have hs2 : arrive.SYN.val = 2 := arrive.SYN_val
          rw [hs2]
          have : s'.built.plan.flags.val &&& 2 = 0 := by
            rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.and_two_pow, hb1]; rfl
          rw [this]; rfl
    · -- `idle_sent` writes `last_keep_alive` for the keep-alive alone (`sent_last_keep_alive`).
      have hn := hiff.mp hkf
      have hown := (ready.plan_facts.ka_exact (hn.1.trans_le f_una_nxt) hn.1 hn.2.1 hn.2.2).1
      have hon : row.incarnation.idle = .On := hidle_owed hown
      show row'.incarnation.last_keep_alive.val = tx.t
      rw [TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ s'.clock row row' s'.built _hsent
        ready.rto_ge, ite_eq_left ⟨hon, hn⟩, hxt]
    · have hn : ¬ (s'.built.plan.seq.val < row.incarnation.send.una.val ∧ s'.built.plan.text = 0#u64 ∧
          (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := fun h => by
        rw [hiff.mpr h] at hkf; cases hkf
      show row'.incarnation.last_keep_alive = row.incarnation.last_keep_alive
      rw [TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ s'.clock row row' s'.built _hsent
        ready.rto_ge, ite_eq_right (fun h => hn h.2)]
  ·
    obtain ⟨eS, curS, tA, _, tC, tN1, tN2⟩ :=
      sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built ready.rto_ge _hsent
    have farV : seq.FAR.val = 2 ^ 64 - 1 := seq.FAR_val
    have umax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, UScalar.max, U64.numBits]
    have hb' := u64_le row'.incarnation.timers.retransmit
    have hclkB := u64_le s'.clock
    have hrto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
    have hrto_r : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
        (row.incarnation.rtt.rto.val : Rat) := (hrm0.rto_sync hft).1
    have huna_max0 : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
    have eS_eq : eS.val = end1.val := by rw [curS.end_val, hcur.end_val]
    have seglen := segLen_eq_end curS hdlen hsyn_bit hfin_bit
    have seq_le_end : s'.built.plan.seq.val ≤ eS.val := by rw [curS.end_val]; omega
    have hsync := hRows.syn_una_iss_sync at_ row hslot hft
    have issFree : row.incarnation.send.una = row.incarnation.send.iss →
        row.incarnation.ecn.timer_hold = false := fun e => (hiss_guard (hsync.2 e) e).1
    have finLt : ∀ at0 : U64, row.incarnation.send.fin = conn.Fin.Sent at0 →
        at0.val < row.incarnation.send.max.val := fun at0 h => (hfin_past hft at0 h).2
    have hlost := hlost_of_rowsInv hRows hslot
    have occLe : (0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
        row.incarnation.send.una.val ≤ s'.built.plan.seq.val := fun occ =>
      hheld.2.1 (runsLaw laws) f_iss_una f_una_nxt f_nxt_max occ
    have nonFar : ∀ x : U64, x ≠ seq.FAR → x.val < 2 ^ 64 - 1 := fun x hx => by
      have hb := u64_le x
      have : x.val ≠ seq.FAR.val := fun e => hx (UScalar.eq_of_val_eq e)
      omega
    refine TcpLayerTopTimersRowEmitActive.retrans_timer_ge_lastSend_after_emit hft hrm0 hcore
      (by rw [hxt, hnow]) ?_ ?_ ?_ huna_max0
    · intro _ hocc hne
      change occupies tx.seg (UInt32.ofNat row.incarnation.send.una.val) = true at hocc
      have hpos0 : 0 < tx.seg.segLen := by
        unfold occupies at hocc
        rw [TcpLayerAcceptable.inRange32_eq] at hocc
        have := of_decide_eq_true hocc
        omega
      have ne : eS ≠ s'.built.plan.seq := fun e => by rw [e] at seglen; omega
      have occ := curS.end_ne.mp ne
      have hle := occLe occ
      obtain ⟨seqU, _⟩ := occupies_start hocc hseq hle (by rw [seglen]; omega)
      have seqU' : s'.built.plan.seq = row.incarnation.send.una := UScalar.eq_of_val_eq seqU
      have guard : row.ecn.timer_hold = true → row.retrans.first_handoff = .Deferred →
          s'.built.plan.seq.val < row.incarnation.send.max.val := fun hold _ =>
        hheld.1 hold (ready.cold_tx_sound (by simp [coldTx, hold])) issFree hsync.1 finLt
          f_iss_una f_una_nxt hlost occ
      have hmin := tN2 ne seqU' huna_max0 guard hne
      have hlt : row'.incarnation.timers.retransmit.val < 2 ^ 64 - 1 := nonFar _ hne
      have key : s'.clock.val + row.incarnation.rtt.rto.val ≤ row'.incarnation.timers.retransmit.val := by
        rw [umax, farV] at hmin
        omega
      rw [hnow]
      have key' : ((s'.clock.val + row.incarnation.rtt.rto.val : Nat) : Rat) ≤
          (row'.incarnation.timers.retransmit.val : Rat) := by exact_mod_cast key
      push_cast at key'
      have goal : (s'.clock.val : Rat) + (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto ≤
          (row'.incarnation.timers.retransmit.val : Rat) := by linarith
      exact goal
    · intro _ hlt hne
      by_cases hT : row.incarnation.timers.retransmit = seq.FAR
      · exfalso
        have hlt' : row'.incarnation.timers.retransmit.val < 2 ^ 64 - 1 := nonFar _ hne
        rcases harm hlt with h | h | h
        · exact h hT
        · rcases h with sat | ⟨hold, _⟩
          · rcases tA with e | e
            · exact hne (e.trans hT)
            · have sat' : seq.FAR.val ≤ s'.clock.val + max 1000 row.incarnation.rtt.rto.val := sat
              have : max 1000 row.incarnation.rtt.rto.val = row.incarnation.rtt.rto.val := by omega
              rw [this, farV] at sat'
              rw [umax, farV] at e
              omega
          · have hC : row.incarnation.timers.retransmit.val ≤ row'.incarnation.timers.retransmit.val := tC hold
            rw [hT, farV] at hC
            omega
        · rw [h] at hft; exact hft
      · exact ⟨hT, tN1 hT⟩
    · intro heq hlt'
      have hmax' : row'.incarnation.send.max.val = max eS.val row.incarnation.send.max.val := curS.max_val
      have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
      have eSgt : row.incarnation.send.max.val < eS.val := by
        change row.incarnation.send.una.val = row.incarnation.send.max.val at heq
        change row.incarnation.send.una.val < row'.incarnation.send.max.val at hlt'
        omega
      have ne : eS ≠ s'.built.plan.seq := fun e => by rw [e] at eSgt; omega
      have occ := curS.end_ne.mp ne
      have hle := occLe occ
      change row.incarnation.send.una.val = row.incarnation.send.max.val at heq
      have seqU : s'.built.plan.seq.val = row.incarnation.send.una.val := by omega
      have hpos : 0 < tx.seg.segLen := by rw [seglen]; omega
      have hown : occupies tx.seg (UInt32.ofNat s'.built.plan.seq.val) = true := occupies_own_start hseq hpos
      rw [seqU] at hown
      refine ⟨?_, hown⟩
      unfold streamSend
      rw [hno_rst]
      have kaf : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false := by
        unfold keepAliveForm
        cases hs : tx.seg.header.flags.syn
        · cases hf : tx.seg.header.flags.fin
          · have tpos : 0 < s'.built.plan.text.val := by
              unfold Segment.segLen at hpos; rw [hs, hf, hdlen] at hpos; simpa using hpos
            have issLt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
              have := htext_acked tpos; omega
            obtain ⟨_, _, hnxt0, _⟩ := hrm0.snd_sync hft issLt
            have hq : (tx.seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1) = false := by
              rw [hnxt0, hseq, seqU, heq]; exact ofNat_ne_sub_one _
            simp [hq]
          · simp
        · simp
      rw [kaf]; rfl
  ·
    change row'.state = .SynReceived → row'.send_cold.crossing ≠ .Settled →
      (ourSyns inc2.proto).any (·.isInitialSyn) = true →
      (ourSyns inc2.proto).any (fun s => !s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row'
    intro hsr' hcr' initial'
    have hsr := (hsr_imp hsr').1
    have hcr : row.send_cold.crossing ≠ .Settled := fun h =>
      hcr' (hcore.send_cold_crossing_eq.trans h)
    have hoff : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row := by
      unfold TcpLayerUser.connSynTimestampOffer
      simp only [conn.Conn.send_cold, conn.Conn.offer_timestamps, hcore.send_cold_active_ts_offer_eq,
        hcore.settings_eq]
    rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
    cases hsyn : tx.seg.isSyn with
    | false =>
      have initial : (ourSyns inc.proto).any (·.isInitialSyn) = true := by
        simpa [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn] using initial'
      simpa [hsyn, hoff] using hrm0.syn_recv_crossing_offer hsr hcr initial
    | true =>
      have hbit : s'.built.plan.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn
      have hack : tx.seg.header.flags.ack = true :=
        hack_iff.mpr (hff.syn_recv_syn_has_ack hsr hbit)
      have hflag : tx.seg.header.flags.syn = true := hsyn
      have hsa : tx.seg.isSynAck = true := by simp [Segment.isSynAck, hflag, hack]
      have hni : tx.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hack]
      have initial : (ourSyns inc.proto).any (·.isInitialSyn) = true := by
        simpa [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn, hni] using initial'
      have hold := hrm0.syn_recv_crossing_offer hsr hcr initial
      have hwire : (!tx.seg.tsValues.isEmpty) = false ∨ TcpLayerUser.connSynTimestampOffer row = true := by
        cases hpin : TcpLayerUser.connSynTimestampOffer row
        · left
          have holdF := hold.trans hpin
          have hphase : phase inc.agreed inc.proto = .synReceived := by
            simpa [rowPhase, hsr] using hrm0.phase_eq
          have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hphase
          have hne : ourSyns inc.proto ≠ [] := by
            intro hn
            simp [hn] at initial
          have hseen : handshakeSeen inc.proto = true := by
            simp [handshakeSeen, hpeer, hne]
          have hlog_ne : inc.proto ≠ [] := by
            intro hn
            exact hne (by simp [hn, ourSyns, txs])
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hevent⟩ := htr0.2.2.2.2.1
          have hag := TcpLayerTopHandshakeSynRecvCrossingAgreed.agreedOk_of_prefixes hlog_ne
            (fun pe hpe => (hevent pe hpe).1)
          have hst : row.agreed.stamps = .Off := by
            cases hst : row.agreed.stamps
            · rfl
            · exfalso
              have hnss : row.state ≠ .SynSent := by rw [hsr]; intro h; cases h
              have hts : inc.agreed.tsOk = true := (hrm0.agreed_sync hft hnss).2.2.2.1.trans
                (by simp only [conn.Conn.agreed, hst])
              have hagTs := (hag.2 hseen).2
              have hcross : crossingSyns inc.proto = true := by
                cases heq : crossingSyns inc.proto
                · simp [heq, holdF, hts] at hagTs
                · rfl
              have hpending : crossingOptionsSettled inc.proto = false := by
                cases heq : crossingOptionsSettled inc.proto
                · rfl
                · simp [hcross, heq, holdF, hts] at hagTs
              have hest : established inc.agreed inc.proto = false := by
                have hnoAck := (TcpLayerTopHandshakeSynRecvCrossingAgreed.synReceived_facts hphase).2
                simp [established, ← ourSynAcked_eq, hnoAck]
              have hon := (hrm0.crossing_offers hft hest hcross hpending).2 hst |>.2
              rw [holdF] at hon
              cases hon
          simpa only [conn.Conn.agreed, hst] using hwire_ts hsa
        · exact Or.inr rfl
      rcases hwire with hno | hy
      · simp [hsyn, hno, hold, hoff]
      · simp [hsyn, hold, hy, hoff]
  ·
    dsimp only [Fld.holds]
    refine TcpLayerTopTimersRowEmitActive.phase_eq_after_emit hft hrm0 hno_rst ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hpost.state_eq, hfin_bit, hbit0_iff]
      first
        | done
        | (cases row.incarnation.state <;> rfl)
    · intro hfin hss
      rw [hfin_bit, (hff.synSent_only hss).2.1] at hfin
      cases hfin
    · have h1 := ready.iss_una
      have h2 := ready.una_max
      omega
    · intro hss _
      show tx.seg.header.flags.syn = true
      rw [hsyn_bit]
      exact (hff.synSent_only hss).2.2
    · intro hss
      have hb1 := (hff.synSent_only hss).2.2
      have hseq0 := (hff.syn_at_iss hb1).1
      have hsynterm : (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) =
          true := by
        rw [← hbit1_iff]; exact hb1
      have hend : s'.built.plan.seq.val + 1 ≤ end1.val := by
        have hone : (if true = true then (1 : Nat) else 0) = 1 := rfl
        rw [hcur.end_val, hsynterm, hone]
        split <;> omega
      rw [hseq0] at hend
      have hmax' := hcur.max_val
      have hle := le_max_left end1.val row.incarnation.send.max.val
      show row'.incarnation.send.iss.val < row'.incarnation.send.max.val
      rw [hcore.send_iss_eq, hmax']
      omega
    · intro hss hlt
      have hph := hrm0.phase_eq
      have hrp : rowPhase row = .synSent := by
        simp [rowPhase, hss, hlt]
      rw [hrp] at hph
      cases he : (ourSyns inc.proto).isEmpty
      · rfl
      · exfalso
        unfold phase at hph
        split_ifs at hph
  ·
    -- At SND.MAX = ISS the step's segment is our first SYN (text needs ISS < SND.UNA; a FIN
    -- needs SND.UNA past ISS or text after ISS; an empty bare segment ends at or before
    -- SND.MAX), and the log has no SYN of ours: the spec's send variables are `init`.
    have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
      ready.plan_facts.seq_le_max
    have hfirst : row.incarnation.send.max.val = row.incarnation.send.iss.val →
        row.incarnation.send.iss.val < row'.incarnation.send.max.val →
        tx.seg.isSyn = true ∧ s'.built.plan.seq = row.incarnation.send.iss ∧
        row.incarnation.send.max_window.val =
          (peerSyn inc.proto).elim 0 (fun r => peerWindow r.seg 0) ∧
        (sndState inc.agreed inc.proto).maxWnd = 0 ∧ (sndState inc.agreed inc.proto).wnd = none ∧
        WndUnsetSync row.send.wl1 row.recv.irs row.send.wl2 row.send.iss
          (peerSyn inc.proto) (sndState inc.agreed inc.proto).wnd := by
      intro hmi hlt'
      obtain ⟨hno, hmw, h3⟩ := hrm0.unsent_syn_no_syns hft hmi
      have hinit := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto hno
      have hbit1 : s'.built.plan.flags.val.testBit 1 = true := by
        cases hb : s'.built.plan.flags.val.testBit 1 with
        | true => rfl
        | false =>
          exfalso
          have htext0 : s'.built.plan.text.val = 0 := by
            rcases Nat.eq_zero_or_pos s'.built.plan.text.val with h0 | hpos
            · exact h0
            · have := htext_acked hpos; omega
          have hfin0 : s'.built.plan.flags.val.testBit 0 = false := by
            cases hf : s'.built.plan.flags.val.testBit 0 with
            | false => rfl
            | true =>
              have hf' : tx.seg.header.flags.fin = true := by rw [hfin_bit, hf]
              rcases hfin_cur2 hf' with h | ⟨_, _, hts, hsm⟩
              · omega
              · have hts' : row.incarnation.send.iss.val + 1 ≤ s'.built.plan.seq.val :=
                  le_trans (le_max_right _ _) hts
                omega
          have hend := hcur.end_val
          rw [hbit1_iff] at hb
          rw [hbit0_iff] at hfin0
          simp only [hb, hfin0, htext0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hend
          have hmax' := hcur.max_val
          have hiss' := congrArg UScalar.val hcore.send_iss_eq
          omega
      refine ⟨?_, (hff.syn_at_iss hbit1).1, hmw, by rw [hinit]; rfl, by rw [hinit]; rfl, ?_⟩
      · simp [Segment.isSyn, hsyn_bit, hbit1]
      · rw [hinit]; exact h3
    exact TcpLayerTopTimersRowEmitActive.snd_sync_after_emit (more := more) hft hrm0 hcore hcur
      hno_rst hseq hdlen hsyn_bit hfin_bit f_iss_una f_una_nxt (by omega) (span_of_room f_max_span) hseq_ge
      hseq_le (fun _ => hend_span) hfirst
  ·
    dsimp only [Fld.holds]
    have hag2 : inc2.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed inc sfx
    rw [hproto', hag2]
    by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
    · -- an ACK goes out: every arrival waiting for one is acknowledged by it
      intro hft'
      obtain ⟨hS, hU⟩ := hrm0.unacked_rx_le hft
      refine ⟨fun hss' rx hr => ?_, fun idx rx q hlt hidx hn hra hno => ?_⟩
      · rcases List.mem_append.mp hr with hr | hr
        · exact hS (hss_iff.mp hss') rx hr
        · simp at hr
      · exfalso
        have hlen : (inc.proto ++ [Event.sent tx]).length = inc.proto.length + 1 := by simp
        have hi : idx < inc.proto.length := by
          rw [hlen] at hlt
          by_contra hge
          have heq : idx = inc.proto.length := by omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hidx
          simp at hidx
        rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hn hra hno
        rw [List.getElem?_append_left hi] at hidx
        obtain ⟨n, h1, h2, h3⟩ := hU idx rx q hi hidx hn hra
          (fun k t hik hk hkt => hno k t hik (by rw [hlen]; omega)
            (by rw [List.getElem?_append_left hk]; exact hkt))
        have hk := hno inc.proto.length tx hi (by rw [hlen]; omega)
          (by rw [List.getElem?_append_right (Nat.le_refl _)]; simp)
        have recvLe := ((hRows.slot_wf at_ row hslot).connected hft).next_le_edge
        have h2' : n ≤ row.incarnation.recv.next.val := h2
        have h3' : row.incarnation.recv.edge.val < n + 2 ^ 31 := h3
        have hle : row.incarnation.recv.next.val ≤ row.incarnation.recv.edge.val := recvLe
        have hle32 : le32 (UInt32.ofNat n) (UInt32.ofNat row.incarnation.recv.next.val) = true :=
          TcpLayerTopDataProcPos.le32_ofNat_true h2' (by omega)
        have hack_t := hack_iff.mpr ha
        unfold acksRx at hk
        rw [hack_t, hno_rst, hra, hack_val hack_t] at hk
        simp [h1, hle32] at hk
    · -- no ACK: RCV.NXT and the right edge stay
      have ha0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := Classical.not_not.mp ha
      have hedge : row'.incarnation.recv.edge = row.incarnation.recv.edge :=
        (hpost.ack_clear ha0).2.2.2.2
      exact unackedRxLe_quiet hrm0.unacked_rx_le (fun _ => hft) hss_iff.mp
        (fun _ => ⟨rfl, Nat.le_of_eq (congrArg (fun r => r.val) hcore.recv_next_eq.symm),
          Nat.le_of_eq (congrArg (fun r => r.val) hedge)⟩) [.sent tx] rfl (fun r hr => by simp at hr)

end TouchedFields

end TcpLayerTopTimersRowEmitResidual
