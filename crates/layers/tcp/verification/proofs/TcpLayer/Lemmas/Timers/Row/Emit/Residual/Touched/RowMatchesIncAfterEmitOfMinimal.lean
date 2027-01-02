import TcpLayer.Lemmas.Row.Edge.Sent
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Row.EmitRecords.PeerInitialSyn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.RowMatchesIncAfterEmitOfMinimal.Part1
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.RowMatchesIncAfterEmitOfMinimal.AliveSync
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.RowMatchesIncAfterEmitOfMinimal.Part2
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
import TcpLayer.Lemmas.Emit.Sent.TimerMoves
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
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
  emit_finAfter_obl emit_sendUrg_of_inactive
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
    (hwire_ts : tx.seg.isSynAck = true →
      (!tx.seg.tsValues.isEmpty) = (match row.incarnation.agreed.stamps with
        | .On => true | .Off => false))
    (hecn : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .ecn_sync)
    (offered : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .window_offered)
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
    (hprobe : Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .snd_sync →
      Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
        (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]) .window_probe_sync)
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
  have hPart1_alive_sync := rowMatchesInc_after_emit_alive_sync (l' := l ++ evs) (more := more) ((hRows.slot_wf at_ row hslot).connected ready.live) ready
    hfinOk hnow _hsent hcore hcur hpost hff hrm0 hxt hno_rst hseq hdlen hsyn_bit hfin_bit hack_iff hspan htext_acked hheld
    hka_urg hfin_past hidle_owed
  obtain ⟨hPart1_retrans_timer_ge_lastSend, hPart1_syn_recv_crossing_offer, hPart1_phase_eq, hPart1_snd_sync, hPart1_unacked_rx_le⟩ := rowMatchesInc_after_emit_part1 hRows hslot ready hfinOk hnow _hsent hcore hcur hpost hff hrm0 hloc hxt hno_rst hseq hdlen hsyn_bit hfin_bit hack_iff hack_val hwin_le hseq_ge hend_span hsr_fin_buf hfin_resent_at hearly_fin htr0 ht_le hvu' hobl hsyn_ack_ts opened hwire_ts hecn hsyn_sack hsyn_ws hsss hstk hspan htext_acked hfin_cur2 hfw2 hrfs hheld hstamps_ss hka_urg hiss_guard hfin_past hgateRow harm hretrans hkarn hidle_owed hhead hkeep_cursor
  obtain ⟨hPart2_agreed_sync, hPart2_send_buf_bytes, hPart2_fin_sent_iff, hPart2_ka_owed_rxs_due, hPart2_unsent_syn_no_syns, hPart2_syn_unacked_no_text, hPart2_early_fin_below_edge, hPart2_syn_unacked_fin_sent, hPart2_syn_ack_peer_sync, hPart2_fin_called_iff, hPart2_fin_in_closing, hPart2_orphan_release, hPart2_syn_recv_listen_carried, hPart2_recv_buf_bytes, hPart2_rx_urgent_sync, hPart2_rx_urgent_floor, hPart2_tw_una_max⟩ := rowMatchesInc_after_emit_part2 hRows hslot ready hfinOk hnow _hsent hcore hcur hpost hff hrm0 hloc hxt hno_rst hseq hdlen hsyn_bit hfin_bit hack_iff hack_val hwin_le hseq_ge hend_span hsr_fin_buf hfin_resent_at hearly_fin htr0 ht_le hvu' hobl hsyn_ack_ts opened hwire_ts hecn hsyn_sack hsyn_ws hsss hstk hspan htext_acked hfin_cur2 hfw2 hrfs hheld hstamps_ss hka_urg hiss_guard hfin_past hgateRow harm hretrans hkarn hidle_owed hhead hkeep_cursor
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
      refine TcpLayerTopTimersRowEmitActive.our_syns_ws_after_emit hrm0 ?_ ?_ fun hsyn =>
        List.eq_nil_of_length_eq_zero (hdlen.trans (by rw [(hff.syn_at_iss (hsyn_bit.symm.trans hsyn)).2.1]; rfl))
      swap
      · intro hsyn lacks
        by_cases hss : row.state = .SynSent
        · have offered := (hsss (hss_iff.mpr hss) tx.seg (by
            rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent]
            exact List.mem_append_right _ (by simp [hsyn]))).1
          rw [offered] at lacks; cases lacks
        · have hack := (emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mpr hss
          have hsa : tx.seg.isSynAck = true := by
            unfold Segment.isSynAck; unfold Segment.isSyn at hsyn; rw [hsyn, hack]; rfl
          obtain ⟨syn, first⟩ := TcpLayerTopRowEmitRecords.peerInitialSyn_of_unacked hrm0 htr0.2.2.2.2.1 hft
            (emit_syn_una_iss hff hsyn_bit hsyn hss f_iss_una f_una_nxt) hss
          refine ⟨syn, first, ?_⟩
          by_contra offered
          have on := (hrm0.agreed_scaling_sync hft hss).1.mpr (by
            rw [TcpLayerTopPeerWsOffered.peerWsOffered_of_peerInitialSyn first]; simpa using offered)
          rw [(hsyn_ws hsa).mp lacks] at on; cases on
      intro hnc hsyn s hs
      have hnc0 : crossingSyns inc.proto = false := emit_crossing_false_of_snoc hnc
      cases hack : tx.seg.header.flags.ack with
      | false =>
        have hss : row.state = .SynSent := by
          by_contra hne; exact absurd ((emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mpr hne) (by simp [hack])
        have hss' : row'.state = .SynSent := hss_iff.mpr hss
        have hall := hsss hss'
        rw [hproto', TcpLayerTopTimersSendRfc.ourSyns_snoc_sent] at hall
        have h1 := hall s (List.mem_append_left _ hs)
        have h2 := hall tx.seg (List.mem_append_right _ (by simp [hsyn]))
        exact ⟨by rw [h1.1, h2.1], Bool.not_inj (h1.2.1.trans h2.2.1.symm)⟩
      | true =>
        have hnss : row.state ≠ .SynSent := (emit_syn_ack_iff hff hsyn_bit hack_iff hsyn).mp hack
        have huna := emit_syn_una_iss hff hsyn_bit hsyn hnss f_iss_una f_una_nxt
        have hsa : tx.seg.isSynAck = true := by
          unfold Segment.isSynAck; unfold Segment.isSyn at hsyn; rw [hsyn, hack]; rfl
        obtain ⟨answers, hws0⟩ := hrm0.syn_unacked_syn_acks hft huna hnss hnc0 s hs
        obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp
          (List.find?_isSome (p := (·.isSynAck)).mpr ⟨s, hs, answers⟩)
        refine ⟨Bool.eq_iff_iff.mpr (hws0.trans (hsyn_ws hsa).symm),
          (hrm0.our_syns_ws.2.2.1 hnc0 s hs first (List.mem_of_find?_eq_some found)).trans (Bool.not_inj ?_)⟩
        exact (hrm0.syn_ack_ts_stamps hft first found).2.trans (hwire_ts hsa).symm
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
    case unacked_rx_le => exact hPart1_unacked_rx_le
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
    case syn_recv_crossing_offer => exact hPart1_syn_recv_crossing_offer
    case phase_eq => exact hPart1_phase_eq
    case state_sync =>
      exact emit_touched_state_sync hRows hslot ready hfinOk hcur hpost hff hrm0 hloc hno_rst hseq hdlen
        hsyn_bit hfin_bit hbit0_iff hend_span htr0 f_iss_una f_una_nxt f_nxt_max hfin_cur2 hfw2 hrfs
    case snd_sync => exact hPart1_snd_sync
    case edge_sync =>
      intro _ notWait
      dsimp only [conn.Conn.send] at *
      rw [hproto', hcore.send_iss_eq, hcore.send_una_eq, hcore.send_wl2_eq, hcore.send_window_eq,
        hcore.send_taken_eq, hcore.send_edge_eq]
      exact (hrm0.edge_sync hft fun wait => notWait (hcore.closing_state.2.mpr wait)).snoc_sent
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
    case alive_sync => exact hPart1_alive_sync
    case retrans_sync => exact hretrans
    case window_probe_sync => exact hprobe hPart1_snd_sync
    case retrans_timer_ge_lastSend => exact hPart1_retrans_timer_ge_lastSend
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
    case syn_recv_listen_carried => exact hPart2_syn_recv_listen_carried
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
    case orphan_release => exact hPart2_orphan_release
    case fin_called_iff => exact hPart2_fin_called_iff
    case fin_in_closing => exact hPart2_fin_in_closing
    case fin_sent_iff => exact hPart2_fin_sent_iff
    case unsent_syn_no_syns => exact hPart2_unsent_syn_no_syns
    case rcv_sync =>
      exact rcv_sync_after_emit hrm0 hcore hpost hloc hno_rst hack_iff hack_val hwin_le hedge_lt' hearly_fin
    case window_offered => exact offered
    case rx_ack_window_sync =>
      intro _
      have hrx : ((rxs (inc.proto ++ [.sent tx])).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) =
          ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) := by
        rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
      dsimp only [Fld.holds, conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window]
      simp only [show (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] from hproto',
        hrx, hcore.has_rx_ack_window_eq, hcore.last_rx_ack_window_eq]
      simpa only [conn.Conn.has_rx_ack_window, conn.Conn.last_rx_ack_window] using hrm0.rx_ack_window_sync hft
    case rx_urgent_sync => exact hPart2_rx_urgent_sync
    case rx_urgent_floor => exact hPart2_rx_urgent_floor
    case agreed_sync => exact hPart2_agreed_sync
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
    case syn_unacked_no_text => exact hPart2_syn_unacked_no_text
    case early_fin_below_edge => exact hPart2_early_fin_below_edge
    case syn_unacked_fin_sent => exact hPart2_syn_unacked_fin_sent
    case syn_ack_peer_sync => exact hPart2_syn_ack_peer_sync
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
    case tw_una_max => exact hPart2_tw_una_max
    case tw_retransmit_clear =>
      intro htw'
      have htw : row.state = .TimeWait := htw_iff.mp htw'
      obtain ⟨htxt0, hsf0⟩ := hff.tw_ack_only htw
      have hret0 : row.timers.retransmit = seq.FAR := hrm0.tw_retransmit_clear htw
      rcases TcpLayerTopRowEmitRecords.sent_timer_cases _ _ _ _ s'.clock row row' s'.built _hsent with
        kept | ⟨takes, _⟩ | stops
      · exact kept.trans hret0
      · simp [htxt0, hsf0] at takes
      · exact stops.stopped
    case rto_sync =>
      exact rto_sync_after_emit hrm0 hcore
    case last_send_rto =>
      exact last_send_rto_after_emit hrm0 hcore hcur ready.plan_facts.seq_le_max hseq_ge
        (le_trans f_iss_una (le_trans f_una_nxt f_nxt_max)) ready.una_max (span_of_room f_max_span) hend_span
        hseq hdlen hsyn_bit hfin_bit
    case send_buf_bytes => exact hPart2_send_buf_bytes
    case recv_buf_bytes => exact hPart2_recv_buf_bytes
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
    case ka_owed_rxs_due => exact hPart2_ka_owed_rxs_due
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
