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

/-- **Full `RowMatchesInc` frame producer across `Layer.emit`** via
`TcpLayerTopFrame.rowMatchesInc_frame` (ZERO 61-field constructors): discharges 45 of the 62
fields unconditionally (including `rcv_sync`, `rto_sync`, `last_send_rto`, `agreed_sync`,
`fin_called_iff`, `fin_in_closing`, `fin_sent_iff`, `send_buf_bytes`, `syn_unacked_no_text`,
`syn_ack_peer_sync`, `ecn_setup_syn_ack`, `urgent_sync`, `rx_*`, `recv_*`, `kept_fin_backed`,
`ack_timer_unacked`, `syn_probe_unanswered`, `tw_una_max`, `tw_retransmit_clear`,
`unsent_syn_no_syns`, `sent_le_now`, `no_owed_rst`, `syn_recv_*`, `live_sync`, `settings_*`,
`path_room`, `in_names`, `not_ended`, `not_awaiting_rst`, `not_pending_abort`,
`no_abort_call`, `no_pending_obl`). -/
theorem rowMatchesInc_after_emit_of_minimal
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
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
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
    (hloc : tx.loc = emitSendLocal inc.agreed inc.proto row s'.built.plan.seq tx.seg)
    (hxt : tx.t = s'.clock.val)
    (hno_rst : tx.seg.header.flags.rst = false)
    (hseq : tx.seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hdlen : tx.seg.data.length = s'.built.plan.text.val)
    (hsyn_bit : tx.seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin_bit : tx.seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hack_iff : tx.seg.header.flags.ack = true ↔ (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hack_val : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hwin_le : tx.seg.header.flags.ack = true →
      (if tx.seg.isSyn then tx.seg.header.window.toNat
       else tx.seg.header.window.toNat * 2 ^ rcvShiftNow inc.agreed inc.proto) ≤
        row'.incarnation.recv.edge.val - row.incarnation.recv.next.val)
    (hseq_ge : row.incarnation.send.una.val ≤ s'.built.plan.seq.val ∨
      s'.built.plan.seq.val + 1 = row.incarnation.send.una.val)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hsr_fin_buf : row.state = .SynReceived → row.send.una = row.send.iss →
      s'.built.plan.flags.val.testBit 0 = true → row.send_buffer.len = 0#usize)
    (hfin_resent_at : ∀ at0, row.incarnation.send.fin = conn.Fin.Sent at0 →
      s'.built.plan.flags.val.testBit 0 = true →
      s'.built.plan.seq.val + s'.built.plan.text.val = at0.val)
    (hearly_fin : row.recv.fin = false →
      row.recv_cold.early_fin = seq.FAR ∨ row.recv_cold.early_fin.val < row.recv.edge.val)
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key
      (rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
      staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
    (ht_le : ∀ y ∈ entries inc.log, y.time ≤ tx.t)
    (hvu' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key
      (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hobl : SentEndpointObl (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more (handedOff || inc.start.isReopened))
    (hsyn_ack_ts : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true)
    (hwire_ts : tx.seg.isSynAck = true →
      (!tx.seg.tsValues.isEmpty) = (match row.incarnation.agreed.stamps with
        | .On => true | .Off => false))
    (hecn : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync)
    (hsyn_sack : tx.seg.isSyn = true → row.agreed.sack = conn.Sack.On →
      tx.seg.hasSackPermitted = true)
    (hsyn_ws : tx.seg.isSynAck = true →
      (tx.seg.wsValues.isEmpty = true ↔ row.agreed.scaling = conn.Scaling.Off))
    (hsss : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_sent_syns)
    (hstk : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .syn_ack_ts_stamps)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (htext_acked : 0 < s'.built.plan.text.val →
      row.incarnation.send.iss.val < row.incarnation.send.una.val)
    (hfin_cur2 : tx.seg.header.flags.fin = true →
      row.incarnation.send.iss.val < row.incarnation.send.una.val ∨
      (s'.built.plan.text.val = 0 ∧ row.send_buffer.len.val = 0 ∧
        textStart row ≤ s'.built.plan.seq.val ∧
        s'.built.plan.seq.val ≤ row.incarnation.send.max.val))
    (hfw2 : row.state = .FinWait2 → ∃ at' : U64, row.send.fin = .Sent at' ∧ at'.val < row.send.una.val)
    (hrfs : TcpLayerTopRowReads.RecvFinState row)
    (hheld : HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan)
    (hstamps_ss : row.state = .SynSent → row.agreed.stamps = .Off)
    (hka_urg : s'.built.plan.flags = arrive.ACK →
      s'.built.plan.seq.val < row.incarnation.send.una.val → tx.seg.header.flags.urg = false)
    (hiss_guard : TcpLayerTopRowReads.IssGuard row)
    (hfin_past : TcpLayerTopRowReads.FinPastIss row)
    (hgateRow : TcpLayerTopRowRecovery.FastGate row inc)
    (harm : row.send.una.val < row.send.max.val →
      row.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock row s'.clock ∨ row.state = .Listen)
    (hretrans : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .retrans_sync)
    (hkarn : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .karn_sync)
    (hidle_owed : row.keep_alive_owed = conn.KeepAlive.Owed → row.idle = conn.Idle.On)
    -- the owed SYN,ACK precedes our FIN and, before any SYN,ACK has gone, heads the queue
    -- (`RowReads.synack_head`)
    (hhead : row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed inc.proto)
    -- with SND.NXT at ISS a segment without SYN is the acknowledgment sent alone while the
    -- SYN,ACK's retransmission is held: it leaves the cursor at ISS (`plan_row`, `Conn::sent`)
    (hkeep_cursor : row.send.next = row.send.iss → tx.seg.header.flags.syn = false →
      row'.send.next = row'.send.iss) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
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
  have hobs := emit_obs_kept_all (mem := mem) (laws := laws) (config := config) (key := key)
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
  have hrest : ∀ f : Fld, f.Touched emitRealChangedParts emitAllKeptObs = true →
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) f := by
    intro f htf
    cases f
    -- Irreducible residual fields:
    case syn_sent_syns => exact hsss
    case early_last_newest =>
      exact TcpLayerTopSackNewest.EarlyLastNewest.of_same (TcpLayerTopFrame.rowMatchesInc_field hrm0 .early_last_newest)
        hcore.hasFourTuple_iff.mp hcore.recv_next_eq hcore.early_eq
        (congrArg conn.RecvCold.early_last hcore.recv_cold_eq) (fun y h => by
          change newestOctet inc.agreed (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]).proto y = true at h
          rw [TcpLayerTopFrame.appendOwn_proto] at h
          change newestOctet inc.agreed (inc.proto ++ [.sent tx]) y = true at h
          rwa [TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h)
    case our_syns_ws =>
      dsimp only [Fld.holds]
      refine TcpLayerTopTimersRowEmitActive.our_syns_ws_after_emit hrm0 ?_
      intro hnc hsyn s hs
      have hnc0 : crossingSyns inc.proto = false := emit_crossing_false_of_snoc hnc
      cases hack : tx.seg.header.flags.ack with
      | false =>
        have hss : row.state = .SynSent := by
          by_contra hne; exact absurd ((emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mpr hne) (by simp [hack])
        have hss' : row'.state = .SynSent := hss_iff.mpr hss
        have hall := hsss hss'
        rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hall
        have h1 := (hall s (List.mem_append_left _ hs)).1
        have h2 := (hall tx.seg (List.mem_append_right _ (by simp [hsyn]))).1
        rw [h1, h2]
      | true =>
        have hnss : row.state ≠ .SynSent := (emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mp hack
        have huna := emit_syn_una_iss hff hsyn_bit hsyn hnss f_iss_una f_una_nxt
        have hsa : tx.seg.isSynAck = true := by
          unfold Segment.isSynAck; unfold Segment.isSyn at hsyn; rw [hsyn, hack]; rfl
        obtain ⟨_, hws0⟩ := hrm0.syn_unacked_syn_acks hft huna hnss hnc0 s hs
        exact Bool.eq_iff_iff.mpr (hws0.trans (hsyn_ws hsa).symm)
    case syn_unacked_syn_acks =>
      intro _ hui' hnss' hnc s hs
      have hnc0 : crossingSyns inc.proto = false := by
        rw [hproto'] at hnc; exact emit_crossing_false_of_snoc hnc
      have hnss : row.state ≠ .SynSent := fun h => hnss' (hss_iff.mpr h)
      have hui : row.send.una = row.send.iss := by
        have h := hui'
        dsimp only [conn.Conn.send] at h ⊢
        rw [hcore.send_una_eq, hcore.send_iss_eq] at h; exact h
      have hag : row'.agreed.scaling = row.agreed.scaling := by
        show row'.incarnation.agreed.scaling = row.incarnation.agreed.scaling
        rw [hcore.agreed_eq]
      rw [hag]
      rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hs
      rcases List.mem_append.mp hs with h | h
      · exact hrm0.syn_unacked_syn_acks hft hui hnss hnc0 s h
      · cases hsyn : tx.seg.isSyn <;> simp [hsyn] at h
        subst h
        have hack := (emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mpr hnss
        have hsa : tx.seg.isSynAck = true := by
          unfold Segment.isSynAck; unfold Segment.isSyn at hsyn; rw [hsyn, hack]; rfl
        exact ⟨hsa, hsyn_ws hsa⟩
    case syn_ack_ts_stamps => exact hstk
    case unacked_rx_le =>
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
    case syn_ack_ts_offer =>
      cases hsyn : tx.seg.isSyn
      · exact syn_ack_ts_offer_of_append' hrm0 (fun _ => hft) (fun h h0 => h (hss_iff.mpr h0))
          (by show row'.incarnation.agreed.stamps = row.incarnation.agreed.stamps; rw [hcore.agreed_eq])
          (by show row'.incarnation.send.una = row.incarnation.send.una; rw [hcore.send_una_eq])
          (by show row'.incarnation.send.iss = row.incarnation.send.iss; rw [hcore.send_iss_eq])
          (by rw [hproto']; exact ourSyns_snoc_sent_keep _ _ hsyn)
          (by rw [hproto']; exact peerInitialSyn_snoc_of (fun _ h => by cases h))
          ⟨_, appendOwn_entries inc sfx⟩
      · refine syn_ack_ts_offer_of_ourSyns_ne ?_
        rw [hproto']
        simp [ourSyns, txs, List.filterMap_append, Event.tx?, hsyn]
    case syn_sent_edge =>
      intro hss'
      have hss0 : row.state = .SynSent := hss_iff.mp hss'
      have hfl : s'.built.plan.flags = arrive.SYN := by
        rw [hff.syn_flags (hff.synSent_only hss0).2.2]
        have h0 : row.incarnation.state = .SynSent := hss0
        simp only [h0]
      have hack0 : (s'.built.plan.flags &&& arrive.ACK) = 0#u8 := by
        rw [hfl]; rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
      have hedge : row'.incarnation.recv.edge = row.incarnation.recv.edge :=
        (hpost.ack_clear hack0).2.2.2.2
      obtain ⟨hn, he⟩ := hrm0.syn_sent_edge hss0
      refine ⟨?_, ?_⟩
      · show row'.incarnation.recv.next = seq.CYCLE
        rw [hcore.recv_next_eq]; exact hn
      · show row'.incarnation.recv.edge = row'.incarnation.recv.next
        rw [hedge, hcore.recv_next_eq]; exact he
    case crossing_offers =>
      dsimp only [Fld.holds]
      exact TcpLayerTopTimersRowEmitActive.crossing_offers_after_emit hft hrm0 hcore
        (emit_crossingSyns_of_snoc hrm0 hff hack_iff)
    case agreed_sack_sync => exact agreed_sack_after_emit hrm0 hcore hsyn_sack
    case repair_sack_sync =>
      intro _
      dsimp only [conn.Conn.congestion, conn.Conn.agreed]
      rw [hpost.congestion_eq, hcore.agreed_eq]
      exact hrm0.repair_sack_sync hft
    case syn_recv_crossing_offer =>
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
    case phase_eq =>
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
    case state_sync =>
      exact emit_touched_state_sync hRows hslot ready hfinOk hcur hpost hff hrm0 hloc hno_rst hseq hdlen
        hsyn_bit hfin_bit hbit0_iff hend_span htr0 f_iss_una f_una_nxt f_nxt_max hfin_cur2 hfw2 hrfs
    case snd_sync =>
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
    case sent_before =>
      exact (emit_touched_stream ready hfinOk hspan hcore hcur hff hft hrm0 hno_rst hseq hdlen hsyn_bit hfin_bit
        hbit0_iff hbit1_iff hend_span f_iss_una (span_of_room f_max_span) htext_acked hfin_cur2).1
    case written_eq =>
      exact (emit_touched_stream ready hfinOk hspan hcore hcur hff hft hrm0 hno_rst hseq hdlen hsyn_bit hfin_bit
        hbit0_iff hbit1_iff hend_span f_iss_una (span_of_room f_max_span) htext_acked hfin_cur2).2
    case owed_sync =>
      dsimp only [Fld.holds]
      exact TcpLayerTopTimersRowEmitActive.owed_sync_after_emit hft hrm0 hno_rst
        hvu'.2.2.2.2.2.2.2.2.2.2 hhead f_iss_una f_una_nxt f_nxt_max hkeep_cursor hack_val
    case ack_allowance_sync =>
      dsimp only [Fld.holds]
      exact TcpLayerTopTimersRowEmitActive.ack_allowance_sync_after_emit hcore
        (fun hst => hack_iff.mpr (and_ack_ne_zero_of_bit4 (hff.ack_unless_synSent hst)))
        (fun hack => ⟨(hpost.ack_set (hack_iff.mp hack)).1,
          (hpost.ack_set (hack_iff.mp hack)).2.2.2.1⟩)
    case ack_owed_read =>
      dsimp only [Fld.holds]
      intro _ hnss' hao
      have hnss0 : row.state ≠ .SynSent := fun h => hnss' (hss_iff.mpr h)
      have ha := hack_iff.mpr (and_ack_ne_zero_of_bit4 (hff.ack_unless_synSent hnss0))
      have hf := (hpost.ack_set (hack_iff.mp ha)).1
      change row'.incarnation.ack_owed = true at hao
      rw [hf] at hao
      cases hao
    case cong_sync =>
      have hseglen : s'.built.plan.seq.val + tx.seg.segLen = end1.val := by
        have hend := hcur.end_val
        rw [segLen_eq_end hcur hdlen hsyn_bit hfin_bit]
        split_ifs at hend <;> omega
      by_cases repeated : RepeatsSynAck row s'.built.plan
      · intro _ est
        rw [show inc2.agreed = inc.agreed from rfl, hproto',
          TcpLayerTopTimersSendRfc.established_snoc_sent, hnest_of_repeat repeated] at est
        cases est
      · exact cong_sync_after_emit_wired hft hrm0 hcore hcur (hpost.congestion_kept repeated) _hsent
          (hRows.cold_mask_sound at_ row hslot) f_iss_una f_una_nxt f_nxt_max (span_of_room f_max_span)
          hend_span ready.plan_facts.seq_le_max hseq_ge hseq hseglen hno_rst hdlen hsyn_bit hfin_bit
          hspan htr0.1 htr0.2.2.2.2.1
          (TcpLayerTopTimersRowEmitResidual.hgate_at_emit hRows hslot ready hrm0 hfin_past hgateRow
            hseq hdlen hsyn_bit hfin_bit)
    case cubic_sync =>
      intro _ notTimeWait active
      rw [hcore.cubic_eq] at active
      have old := hrm0.cubic_sync hft (fun tw => notTimeWait (htw_iff.mpr tw)) active
      have ordinary : ¬ RepeatsSynAck row s'.built.plan := fun repeated =>
        absurd old.1 (by rw [hnest_of_repeat repeated]; exact Bool.false_ne_true)
      have congestion : row'.congestion = row.congestion := hpost.congestion_kept ordinary
      have iss : row'.send.iss = row.send.iss := hcore.send_iss_eq
      have una : row'.send.una = row.send.una := hcore.send_una_eq
      rw [show inc2.agreed = inc.agreed from rfl, hproto', hentries',
        TcpLayerTopTimersSendRfc.established_snoc_sent, hcore.settings_eq,
        congestion, iss, una, hcore.cubic_eq,
        cubicCaBounds_snoc_quiet _ _ (.sent tx more)
          (fun _ _ impossible => by cases impossible)
          (fun _ _ impossible => by cases impossible)
          (fun _ impossible => by cases impossible)]
      exact old
    case ecn_sync => exact hecn
    case ts_sync =>
      exact ts_sync_of_emit (l ++ evs) ready hnow hcore hpost hrm0 hxt hno_rst hdlen hack_iff hack_val
        hheld hstamps_ss
    case alive_sync =>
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
      have hc5 := hheld.2.2.2.2.1 (runsLaw laws) hlen
      have hc6 := hheld.2.2.2.2.2.1
      have hsle : s'.built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
      -- The native keep-alive test of `idle_sent` (alive.rs).
      have hshape : s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
          (s'.built.plan.flags &&& arrive.FIN) = 0#u8 →
          s'.built.plan.seq.val + 1 = row.incarnation.send.next.val ∧
          row.incarnation.send.max = row.incarnation.send.una ∧
          s'.built.plan.text.val = 0 ∧ s'.built.plan.flags = arrive.ACK := by
        rintro ⟨hlt, ht0, hf0⟩
        rcases hc3 with ⟨_, hocc⟩ | hka
        · exfalso
          have htv : s'.built.plan.text.val = 0 := by rw [ht0]; rfl
          rcases hocc with h | h | h
          · omega
          · omega
          · exact h hf0
        · exact hka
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
        · have := congrArg UScalar.val hb; omega
      have hiff : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = true ↔
          (s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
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
            · refine ⟨by omega, UScalar.eq_of_val_eq (by rw [h3]; rfl), ?_⟩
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
      refine TcpLayerTopTimersRowEmitActive.alive_sync_after_emit hft hrm0 hcore
        (by rw [hxt, hnow']) ⟨fun hkf => ?_, fun hkf => ?_⟩ hcore.last_heard_eq ?_
        (TcpLayerTopTimersRowEmitActive.adoptedZero_snoc_sent _ _ _) ?_ ⟨fun hkf => ?_, fun hkf => ?_⟩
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
      · have hn : ¬ (s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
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
            0 < s'.built.plan.text.val
        · obtain ⟨hw, hs, ht⟩ := hc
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
          have hNo := hps.2 hw hst_ok hs ht
          refine ⟨fun _ => hNo, fun hne => ?_⟩
          exfalso
          -- the segment is the zero-window probe of `isEffProbe`
          have hwv : row.incarnation.send.window.val = 0 := by rw [hw]; rfl
          obtain ⟨ht1, hsq⟩ := hc5 hwv f_una_nxt f_nxt_max ht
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
          obtain ⟨⟨hl1, _⟩, hadz⟩ := hep
          have ht : 0 < s'.built.plan.text.val := by rw [← hdlen, hl1]; decide
          have hiu := htext_acked ht
          have hm : row.send.iss.val < row.send.max.val := by
            change row.incarnation.send.iss.val < row.incarnation.send.max.val; omega
          obtain ⟨_, _, _, _, _, hwnd, _⟩ := hrm0.snd_sync hft hm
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
            refine ⟨UScalar.eq_of_val_eq (by show row.send.window.val = 0; rw [← heff]; exact hadz), ?_, ht⟩
            apply UScalar.eq_of_val_eq
            rw [UScalar.val_and]
            have hs2 : arrive.SYN.val = 2 := arrive.SYN_val
            rw [hs2]
            have : s'.built.plan.flags.val &&& 2 = 0 := by
              rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.and_two_pow, hb1]; rfl
            rw [this]; rfl
      · -- `idle_sent` writes `last_keep_alive` for the keep-alive alone (`sent_last_keep_alive`).
        have hn := hiff.mp hkf
        have hown := (ready.plan_facts.ka_exact hn.1 hn.2.1 hn.2.2).1
        have hon : row.incarnation.idle = .On := hidle_owed hown
        show row'.incarnation.last_keep_alive.val = tx.t
        rw [TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ s'.clock row row' s'.built _hsent
          ready.rto_ge, ite_eq_left ⟨hon, hn⟩, hxt]
      · have hn : ¬ (s'.built.plan.seq.val < row.incarnation.send.next.val ∧ s'.built.plan.text = 0#u64 ∧
            (s'.built.plan.flags &&& arrive.FIN) = 0#u8) := fun h => by
          rw [hiff.mpr h] at hkf; cases hkf
        show row'.incarnation.last_keep_alive = row.incarnation.last_keep_alive
        rw [TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ s'.clock row row' s'.built _hsent
          ready.rto_ge, ite_eq_right (fun h => hn h.2)]
    case retrans_sync => exact hretrans
    case probe_at_sync =>
      show ProbeAtSync row' inc2.agreed inc2.proto
      rw [hproto']
      exact probeAtSync_after_emit hRows hslot hcore hcur hpost hrm0 hft hnl' hseq hdlen hsyn_bit
        hfin_bit htext_acked
    case retrans_timer_ge_lastSend =>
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
    case karn_sync => exact hkarn
    case stream_closed =>
      exact (TcpLayerTopStreamClosed.closures_kept_one (nm := 0) (l := []) (l' := []) (e := .sent tx more) trivial)
        hrm0.stream_closed
    -- Unconditionally untouched fields (contradict `htf`):
    case in_names | not_ended | not_awaiting_rst | not_pending_abort | no_abort_call
       | no_pending_obl | settings_reads | settings_sync | path_room | passive_binding_sync
       | release_orphaned =>
      cases htf
    -- Unconditionally discharged touched fields:
    case no_owed_rst =>
      dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
      rw [hproto']; exact no_owed_rst_snoc_sent inc.agreed inc.proto tx hno_rst hrm0.no_owed_rst
    case sent_le_now =>
      dsimp only [Fld.holds]
      rw [hproto', hcore.now_eq]
      intro t ht
      unfold bytesSent
      rw [TcpLayerTopTimersSendRfc.txs_snoc_sent, List.filter_append, List.map_append, List.sum_append,
        List.filter_append, List.map_append, List.sum_append]
      have h1 := hrm0.sent_le_now t ht
      unfold bytesSent at h1
      rw [h1]
      have hle1 : tx.t ≤ t := by rw [hxt, ← hnow]; exact ht
      have hle2 : tx.t ≤ row.now.val := by rw [hxt, ← hnow]
      simp [hle1, hle2]
    case pair_eq =>
      intro _; dsimp only [conn.Conn.ends, TcpLayerTopFrame.appendOwn_pair]
      rw [hcore.ends_eq]; exact hrm0.pair_eq hft
    case listening_eq =>
      dsimp only [Fld.holds]
      have hlc := (hobs' .calls (by decide)).1
      have hl0 := hrm0.listening_eq
      have hl0_f : listening (entries inc.log) = false := by
        rw [hl0]; cases hs : row.state <;> simp [HasFourTuple, hs] at hft ⊢
      have h1 : listening (entries inc2.log) = false := hlc.trans hl0_f
      rw [h1]
      cases hs : row'.state <;> simp [HasFourTuple, hs] at hft' ⊢
    case listen_sync =>
      intro hl'; exact absurd hl' hnl'
    case syn_recv_passive =>
      intro hsr'
      obtain ⟨hsr, hre⟩ := hsr_imp hsr'
      dsimp only [conn.Conn.opened]
      rw [hproto', hcore.opened_eq]
      have hpo : passiveOpen (inc.proto ++ [.sent tx]) = passiveOpen inc.proto := by
        unfold passiveOpen
        rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
      rw [hpo]; exact hrm0.syn_recv_passive hsr
    case syn_recv_reopened =>
      intro hsr' hreo
      obtain ⟨hsr, hre⟩ := hsr_imp hsr'
      rw [hre]; exact hrm0.syn_recv_reopened hsr hreo
    case syn_recv_reopen_log =>
      intro hsr'
      obtain ⟨hsr, hre⟩ := hsr_imp hsr'
      have hro : reopenedLog (inc.proto ++ [.sent tx]) = reopenedLog inc.proto := by
        unfold reopenedLog
        rw [TcpLayerTopTimersSendRfc.peerSyn_snoc_sent]
      rw [hproto', hro]; exact hrm0.syn_recv_reopen_log hsr
    case syn_recv_not_resumed =>
      intro hsr'
      exact hrm0.syn_recv_not_resumed (hsr_imp hsr').1
    case syn_recv_listen_carried =>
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
    case agreed_scaling_sync =>
      intro _ hnss'
      dsimp only [conn.Conn.agreed]
      rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent, hcore.agreed_eq]
      exact hrm0.agreed_scaling_sync hft (fun h => hnss' (hss_iff.mpr h))
    case live_sync =>
      intro _
      have hlive := (hobs' .live (by decide)).2.2.2.2
      have hcalls := (hobs' .calls (by decide)).2.1
      exact ⟨hlive (hrm0.live_sync hft).1, fun hss' => hcalls.trans ((hrm0.live_sync hft).2 (hss_iff.mp hss'))⟩
    case orphan_release =>
      intro _ notTw hasFin released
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
      exact (hrm0.orphan_release hft
        (fun oldTw => notTw (hcore.closing_state.2.mpr oldTw)) hadFin
        (hcore.orphaned_eq ▸ released)).append (congrArg (·.fin_timeout_ms) hcore.settings_eq)
    case fin_called_iff =>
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
    case fin_in_closing =>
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
    case fin_sent_iff =>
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
    case unsent_syn_no_syns =>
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
    case rcv_sync =>
      exact rcv_sync_after_emit hrm0 hcore hpost hloc hno_rst hack_iff hack_val hwin_le hedge_lt' hearly_fin
    case rx_ack_window_sync =>
      intro _
      have hrx : ((rxs (inc.proto ++ [.sent tx])).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) =
          ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) := by
        rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
      dsimp only [Fld.holds, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window]
      simp only [show (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] from hproto',
        hrx, hcore.has_rx_ack_window_eq, hcore.last_rx_ack_window_eq]
      simpa only [conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window] using hrm0.rx_ack_window_sync hft
    case rx_urgent_sync =>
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
    case rx_urgent_floor =>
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
    case agreed_sync =>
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
    case receive_mss_ok =>
      intro _; dsimp only [conn.Conn.agreed, conn.Conn.ends]; rw [hcore.agreed_eq, hcore.ends_eq]; exact hrm0.receive_mss_ok hft
    case device_mss_sync =>
      intro _; dsimp only [conn.Conn.agreed, conn.Conn.ends]; rw [hcore.agreed_eq, hcore.ends_eq]; exact hrm0.device_mss_sync hft
    case v6_device =>
      intro _; dsimp only [conn.Conn.ends]; rw [hcore.ends_eq]; exact hrm0.v6_device hft
    case smss_le_send_mss =>
      exact TcpLayerTopFrame.smss_le_send_mss_of_mss hrm0.smss_le_send_mss (fun _ => hft)
        (by dsimp only [conn.Conn.agreed]; rw [hcore.agreed_eq])
        (by dsimp only [conn.Conn.congestion]; rw [hpost.congestion_eq])
    case syn_unacked_no_text =>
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
    case early_fin_below_edge =>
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
    case syn_unacked_fin_sent =>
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
    case syn_ack_peer_sync =>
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
    case ecn_setup_syn_ack =>
      intro _ hecn' hui'
      dsimp only [conn.Conn.agreed, conn.Conn.send] at hecn' hui'
      rw [hcore.agreed_eq] at hecn'; rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
      rw [hproto', TcpLayerTopTimersSendRfc.peerSyns_snoc_sent]
      exact hrm0.ecn_setup_syn_ack hft hecn' hui'
    case urgent_sync =>
      intro _
      dsimp only [TcpLayerTopFrame.appendOwn_agreed, conn.Conn.send_cold, conn.Conn.send]
      rw [hentries', hproto', TcpLayerTopHandshakeSynRecvRstObsEnd.urgentEndOffset_snoc_sent,
        ackedStreamOffset_snoc_sent, hcore.send_cold_urgent_eq, hcore.send_cold_urgent_active_eq,
        hcore.send_iss_eq]
      exact hrm0.urgent_sync hft
    case ack_timer_unacked =>
      intro _ hnss' hta'
      dsimp only [conn.Conn.timers, conn.Conn.recv] at hta' ⊢
      by_cases ha : (s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8
      · exact absurd (hpost.ack_set ha).2.2.1 hta'
      · obtain ⟨_, _, hta_eq, hun_eq, _⟩ := hpost.ack_clear (Classical.not_not.mp ha)
        rw [hta_eq] at hta'; rw [hun_eq]
        exact hrm0.ack_timer_unacked hft (fun h => hnss' (hss_iff.mpr h)) hta'
    case syn_probe_unanswered =>
      intro _ hui'
      dsimp only [conn.Conn.send, conn.Conn.probe_answered] at hui' ⊢
      rw [hcore.send_una_eq, hcore.send_iss_eq] at hui'
      cases hpa : row'.incarnation.probe_answered
      · rfl
      · have := hpost.probe_answered_le hpa
        have h0 := hrm0.syn_probe_unanswered hft hui'
        change row.incarnation.probe_answered = .No at h0
        rw [h0] at this; cases this
    case tw_una_max =>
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
    case tw_retransmit_clear =>
      intro htw'
      have htw : row.state = .TimeWait := htw_iff.mp htw'
      obtain ⟨htxt0, hsf0⟩ := hff.tw_ack_only htw
      have hret0 : row.timers.retransmit = seq.FAR := hrm0.tw_retransmit_clear htw
      have heq_end : end1 = s'.built.plan.seq := UScalar.eq_of_val_eq (by
        rw [hcur.end_val, htxt0, hsf0]; simp)
      dsimp only [conn.Conn.timers] at hret0 ⊢
      exact (hpost.retransmit_kept_empty heq_end).trans hret0
    case rto_sync =>
      exact rto_sync_after_emit hrm0 hcore
    case last_send_rto =>
      exact last_send_rto_after_emit hrm0 hcore hcur ready.plan_facts.seq_le_max hseq_ge
        (le_trans f_iss_una (le_trans f_una_nxt f_nxt_max)) ready.una_max (span_of_room f_max_span) hend_span
        hseq hdlen hsyn_bit hfin_bit
    case send_buf_bytes =>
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
    case recv_buf_bytes =>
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
      exact hrm0.recv_buf_bytes hft (fun h => hnss' (hss_iff.mpr h))
    case recv_early_bytes =>
      intro _ hnss'
      have hacc : acceptedBytes inc.agreed (inc.proto ++ [.sent tx]) = acceptedBytes inc.agreed inc.proto := by
        unfold acceptedBytes; rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hro : recvOctets inc.agreed (inc.proto ++ [.sent tx]) = recvOctets inc.agreed inc.proto :=
        recvOctets_snoc_sent_of_eq inc.agreed inc.proto tx
          (emitSendLocal_receiveState_snoc inc.agreed inc.proto row s'.built.plan.seq tx hloc)
      dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed, conn.Conn.recv]
      rw [hproto', hacc, hro, hcore.early_eq, hcore.recv_buffer_eq, hcore.recv_next_eq, hcore.recv_irs_eq]
      exact hrm0.recv_early_bytes hft (fun h => hnss' (hss_iff.mpr h))
    case early_above_next =>
      intro _
      dsimp only [conn.Conn.recv]
      rw [hcore.early_eq, hcore.recv_next_eq]
      exact hrm0.early_above_next hft
    case kept_fin_backed =>
      intro _ hks'
      rw [hkf] at hks'
      dsimp only [conn.Conn.recv_cold]
      rw [hcore.early_eq, hcore.recv_cold_eq]
      exact hrm0.kept_fin_backed hft hks'
    case ka_owed_rxs_due =>
      intro _ ho hmu hpu r hr
      obtain ⟨hcO, hnka⟩ := TcpLayerTopTimersBurstSent.sent_keep_alive_owed _ _ _ _ s'.clock row row'
        s'.built _hsent ready.rto_ge ho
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
    case invalid_ack_sync =>
      intro _ rb k
      change match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc2.proto with
        | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
        | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t
      rw [hproto', TcpLayerTopInv.invalidAckAt_append_nonReceived _ _ _ [.sent tx]
          (by intro e he _ hx; obtain rfl := List.mem_singleton.mp he; cases hx),
        hcore.recv_cold_eq]
      exact hrm0.invalid_ack_sync hft rb k

  by_cases repeated : RepeatsSynAck row s'.built.plan
  · refine rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot)
      emitRepeatChangedParts (emitRepeatChangedParts_same hcore hpost) emitAllKeptObs hobs' ?_
    intro f touched
    cases htf : f.Touched emitRealChangedParts emitAllKeptObs with
    | true => exact hrest f htf
    | false =>
      -- every field that reads the congestion state also reads a part `sent` changes for
      -- any segment, so `hrest` already covers it
      cases f <;> first | exact absurd touched (by decide) | exact absurd htf (by decide)
  · exact rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot)
      emitRealChangedParts (emitRealChangedParts_same hcore hpost repeated) emitAllKeptObs hobs' hrest

end TouchedFields

#print axioms rowMatchesInc_after_emit_of_minimal

end TcpLayerTopTimersRowEmitResidual
