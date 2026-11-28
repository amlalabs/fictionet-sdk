import TcpLayerTopPhases
import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusHost
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopRowsInvPlusPrepare
import TcpLayerTopHandshakeArrivalRoute
import TcpLayerTopHandshakeArriveListenSyn
import TcpLayerTopHandshakeSynSentEstTextProcRow
import TcpLayerTopHandshakeSynSentPlusJoin
import TcpLayerTopHandshakeSynRecvDuePlus
import TcpLayerTopHandshakeSynRecvDispatch
import TcpLayerTopHandshakeSynRecvCrossingStep
<<<<<<< HEAD
import TcpLayerTopHandshakeSynRecvKeepsAwaited
=======
>>>>>>> rebuild/claude-tcp-16-close-go
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopCloseArrivalInputs
import TcpLayerTopCloseArriveTwLeaves
import TcpLayerTopCloseTwStay
import TcpLayerTopCloseArriveTwNoRoom
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopCloseArriveClosingArms
import TcpLayerTopCloseArriveClosingDueClose
import TcpLayerTopCloseArriveClosingDueSurvive
import TcpLayerTopCloseArriveLastAckFinLog
import TcpLayerTopCloseArrivePeerFinResidual
import TcpLayerTopCloseArriveUnaIssOffers
import TcpLayerTopCloseArriveDuePlus
import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersIdleRestart
import TcpLayerTopTimersOfferRowResidual
import TcpLayerTopTimersRowEmitResidual
import TcpLayerTopTimersRowUnsentCond

/-! # Canonical `TcpTopInvPlus` Assembly & Discharged Top Theorem (`TcpLayerTopAssemblyDischarges`)

Single canonical top-of-DAG assembly module proving `tcp_meets_rfc_discharged` directly over
`WithHostLinkMtuZero (TcpTopInvPlus mem laws config key)` with zero parallel copies:

1. **Shared helpers:**
   - `listenerTimestamp_of_rowMatchesInc`, `twRowFacts_of_tcpTopInvPlus`,
     `closeGoStep_of_inputs_live`, `tickRecordSoundResidual_of_plus`, and
     `lastAck_arrival_quiet_of_rowReads_live`.
2. **Phase 1 (`TcpLayerTopHandshakeArrivalRoute` + `SynSentPlusJoin` + `SynRecvDuePlus`):**
   - Eliminates `icmpArrive`, `handshakeTransport`, `facts`, `crossingExtra`,
     `synRecvUnsentFresh`, and `synRecvDueTwStay`, and carries `TcpTopInvPlus` across both
     due `SYN-SENT` and due `SYN-RECEIVED` ticks.
3. **Phase 2 (`TcpLayerTopDataArriveQuietResidual`):**
   - Wires `dataArrive_plus_of_due_and_leaf` directly over `TcpTopInvPlus`, reducing
     `DataQuietGoInputs` to `DataQuietGoLeafResidual`.
4. **Phase 3 (`TcpLayerTopCloseArriveDuePlus` + `TcpLayerTopCloseArrivePeerFinResidual`):**
   - Wires `closing_due_arrive_plus`, `lastAck_due_arrive_plus`, and
     `peerFin_arrival_plus_of_residuals` with `peerFinGoInputsResidual_of_leaf`, eliminating
     `twRowFacts`, `peerFinDue`, `LAST-ACK` `deferredControl`, and `lastAckFinAckedLog`, and
     reducing `PeerFinGoInputs` to `PeerFinGoLeafResidual`.
5. **Phase 4 (`TcpLayerTopRowsInvPlusPrepare` + `RowEmitResidual` + `RowUnsentCond`):**
   - Wires `Phase4TimersPlusHz` with `meetsRfc_pair_hostLinkMtuZero` and
     `timer_row_unsent_plus_of_minimal`, eliminating `timerRowUnsent`, `hostLinkMtuZero`,
     `timerRowUnsentCond`, `timerHeldFuture`, and all 5 Phase-4 `RecordsPreserved` obligations,
     and reducing `timerTickRecordInputs`, `timerTickDeferredReceipt`, `timerIdleRestart`,
     `timerOfferRowResidual`, and `timerRowEmitResidual` to their minimal `RowsInvPlus` residuals.
6. **Host / Call / Pull / Arrive Records & Canonical `tcp_meets_rfc_discharged`:**
   - Discharges all 12 non-`arrive` and all non-matched `arrive` `RecordsPreserved` obligations
     unconditionally (`TcpLayerTopRowsInvPlusHost`, `TcpLayerTopRowsInvPlusArrive`,
     `Phase4TimersPlusHz`, `arrive_returns_done`), leaving only the 7 matched-connection / ICMP /
     unicast-decode-error `ArriveMatchedRecords` leaves.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (ReopenKept RowRecords RecordsInv RowsInvPlus TcpTopInvPlus
  ArriveOblPlus tcp_new_inv_plus)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersChosen (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersSendEndpoint (endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitSentTag emitCallsEvs
  prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil emit_ports_from_pair
  rowMatchesInc_after_emit)
open TcpLayerTopTimersRowEmitResidual (RowEmitMinimalResidual rowEmitResidual_of_minimal)
open TcpLayerTopTimersRowUnsent (HostLinkMtuZero refused_chosen_row_eq_unsent_chosen)
open TcpLayerTopTimersRowUnsentCond (WithHostLinkMtuZero meetsRfc_pair_hostLinkMtuZero
  sentCorePreserved_with_timer_resent_end rowMatchesInc_unsent_of_emit
  changedRows_unsent_of_emit changedNotBefore_unsent_of_emit changedDue_unsent_of_emit
  recordsInv_after_unsent)
open TcpLayerTopTimersIdleRestart (IdleRestartPlusResidual)
open TcpLayerTopRowsInvPlusPrepare (TimerProgressPlus RowEmitPlusResidual RowEmitPlusStepResidual
  TickRecordPlusResidual TickDeferredReceiptPlus SelectedTickReceiptPlus IdleRestartReceiptPlus
  OfferRowPlusResidual DueOfferReceiptPlus unblocked_step_plus prepare_owed_reset_step_plus
  prepare_records_of_offers_at_prior_plus offer_row_records_at_prior_plus
  dueOfferPlus_of_plus_inputs timerResetColdFallback_plus timer_row_emit_plus
  timerRowDeferred_plus prepare_none_continuations_plus sent_preserves_path_and_cmss
  progress_step_of_prepare_step_plus idleRestartReceiptPlus_of_residual
  heldFuturePlus_of_noUnansweredEce offerRowPlusResidual_of_gap offerRowPlusInputs_of_residual)
open TcpLayerTopRowsInvPlusArrive (arrive_probe_due_plus arrive_transport_of_decoded_plus
  arrive_transport_decoded_plus)
open TcpLayerTopHandshakeArriveBase (netSwap netOf decodeErrorOf)
open TcpLayerTopHandshakeArriveListenSyn (ListenSynMssUsable)
open TcpLayerTopAssembly
open TcpLayerTopPhases
open TcpLayerTopCloseArriveDuePlus (TickDeferredPlusReceipt closing_due_arrive_plus
  lastAck_due_arrive_plus peerFin_arrival_plus_of_residuals)
open TcpLayerTopCloseArrivePeerFinResidual (PeerFinGoLeafResidual peerFinGoInputsResidual_of_leaf)
open TcpLayerTopDataArriveQuietResidual (DataQuietGoLeafResidual dataArrive_plus_of_due_and_leaf)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

/-! ## Shared helpers -/

section SharedHelpers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional discharge of the `listenerTimestamp` continuation from
`RowMatchesInc.settings_reads.1` via
`TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback`. -/
theorem listenerTimestamp_of_rowMatchesInc
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (_rel : TcpTopRel mem laws config key s l h) :
    ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
        RowsInv mem laws config key s cs l →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId slot row) := by
  intro slot row selected listen cs reads rows
  exact TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot row
    selected listen reads rows (fun _ hm => hm.settings_reads.1)

/-- `TwRowFacts` discharged directly from `TcpLayerTopRowsInvPlus.TcpTopInvPlus` via
`RowsInvPlus.reads` (`RowReads.tw_probes_zero` and `RowReads.ecn_off_quiet`). -/
theorem twRowFacts_of_tcpTopInvPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
<<<<<<< HEAD
<<<<<<< HEAD
    (now : U64) (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (timerTickRecordInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now0 : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s0 l0 h0 →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l0) cs →
      SlotSome mem s0 i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s0 now0))
    (synSentUnsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (TcpLayerTopHandshakeArriveBase.netSwap
            (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem s net decoded.fields.source_port
          decoded.fields.destination_port = ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        row.send.max.val ≤ row.send.iss.val →
        ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (afterTick : TcpLayerTopHandshakeSynSentProcess.SynSentAfterTickOk mem laws config key s h
      now)
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (procRow : TcpLayerTopHandshakeSynSentEstTextArrive.SynAckTextProcRowOk)
    (finZero : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.finZeroLeaf)
    (urgText : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgTextLeaf)
    (urgZero : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgZeroLeaf)
    (urgFin : TcpLayerTopHandshakeSynSentEstTextCompose.SynAckLeafArriveOk
      TcpLayerTopHandshakeSynSentEstTextCompose.urgFinLeaf)
    (stampsOff : TcpLayerTopHandshakeSynSentFolded.SynSentStampsOff mem laws config key) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (TcpLayerTopHandshakeArriveBase.netSwap
          (TcpLayerTopHandshakeArriveBase.netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port
        decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
  TcpLayerTopHandshakeSynSentCompose.connected_synSent_of_process now H prepareTotal
    synSentUnsent
    (fun _ _ _ reads _ slotSome _ =>
      timerTickRecordInputs now H.toRel reads slotSome)
    afterTick pathRoom
    (TcpLayerTopHandshakeSynSentCrossingCompose.crossingRowOk_of
      TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
      TcpLayerTopHandshakeSynSentCrossingCompose.crossingSynSentExtra_of_records)
    TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react
    (synAckTextArriveOk_live react procRow finZero urgText urgZero urgFin) stampsOff
=======
=======
>>>>>>> rebuild/claude-tcp-16-close-go
    (hRel : TcpTopInvPlus mem laws config key s l h) (b : Bl) :
    TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b where
  idle_off_probes i row hasFin sel htw _ := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨_, last, _, _⟩ :=
      ((rowsPlus.1.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact (rowsPlus.reads hslot last).tw_probes_zero htw
  ecn_off_quiet i row hasFin sel htw := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨_, last, _, _⟩ :=
      ((rowsPlus.1.slot_wf i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        four).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact (rowsPlus.reads hslot last).ecn_off_quiet four
<<<<<<< HEAD
>>>>>>> 1955e7804d
=======
>>>>>>> rebuild/claude-tcp-16-close-go

/-- Direct export of `TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs`. -/
theorem closeGoStep_of_inputs_live :
    TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs →
      TcpLayerTopCloseArriveClosingGo.CloseGoStep :=
  TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs

/-- Derive `TickRecordSoundResidual` from `TickRecordPlusResidual` plus the `RtoR2Hit`
flight guard. -/
theorem tickRecordSoundResidual_of_plus
    {cs : Nat → List (Inc Msg)} {i : Usize} {r : conn.Conn Bf Rn} {clk : U64}
    (res : TickRecordPlusResidual (mem := mem) laws cs i r clk)
    (r2Guarded : TcpLayerTopTimersTickRtoShape.RtoR2Hit r clk →
      HasFourTuple r.state ∧ r.send.una.val < r.send.max.val) :
    TcpLayerTopTimersTickResidual.TickRecordSoundResidual (mem := mem) laws cs i r clk where
  resent_range := res.resent_range
  zwp_probe_since_ne_far := fun hbr hzwp => by
    have hlt := res.backoff_since_lt_far hbr
    unfold TcpLayerTopTimersTickRtoCond.rtoSince at hlt
    rw [hzwp] at hlt
    simp only [↓reduceIte] at hlt
    intro heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  non_zwp_una_since_ne_far := fun hbr hzwp => by
    have hlt := res.backoff_since_lt_far hbr
    unfold TcpLayerTopTimersTickRtoCond.rtoSince at hlt
    rw [hzwp] at hlt
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt
    intro heq; rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  deferred_probe_sync := fun hbr init inc hcs hzwp =>
    Or.inl (res.deferred_probe_none hbr init inc hcs hzwp)
  deferred_syn_sync := res.deferred_syn_sync
  r2_guarded := r2Guarded
  r2_all_logs := res.r2_all_logs

section CloseRowReads

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open TcpLayerTopTimersChosen
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopCloseArriveClosingArms hiding arrivalClock_val
open TcpLayerTopCloseArriveClosingGo TcpLayerTopCloseArriveClosingDueClose
open TcpLayerTopCloseArriveClosingDueSurvive hiding ClosingTickCloses
open TcpLayerTopCloseArriveLastAckFinLog
open TcpLayerTopCloseArrivePeerFin TcpLayerTopCloseArrivePeerFinDue
open TcpLayerTopDataGeneralDefs TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataArriveDueKeep

/-- Quiet `LAST-ACK` arrival discharge from `RowReads`  and
`TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed`,
eliminating both `challengeCountOk` and `lastAckFinAckedLog`. -/
theorem lastAck_arrival_quiet_of_rowReads_live
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool},
        SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .LastAck →
        ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR) →
        ArriveObl mem laws config key s l h now b := by
  intro s l h now b rel i row hasFin selected hla quiet
  have state : row.state = .Closing ∨ row.state = .LastAck := .inr hla
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  refine arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := by rw [hla]; trivial
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (close_state_closing state)
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  obtain ⟨relC, atC, onC⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  have hobs : TcpObsEq mem s1 (if now > s.clock then { s with clock := now } else s) := by
    have hrows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock]
      by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have rel1 : TcpTopRel mem laws config key s1 L h :=
    tcpTopRel_of_obsEq hobs (by simpa only [List.append_nil] using relC)
  have hL : (tcpHostForm config.receive_bytes key).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock; rw [latestClock]; omega
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow; obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b i row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
        rw [eread]; simp⟩
  have rel1b : TcpTopRel mem laws config key s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b i row0 := ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 : row0.state = .Established ∨ row0.state = .FinWait1 ∨ row0.state = .FinWait2 ∨
      row0.state = .CloseWait ∨ row0.state = .Closing ∨ row0.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hla)))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg (close_state_ne state).2.1)
    (Or.inl (close_state_ne state).2.2.1)
    (by change row.state ≠ .SynReceived; rw [hla]; exact conn.State.noConfusion)
  dsimp only at hroute
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]; rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb0.time_wait_only i row hslot (close_state_ne state).2.1).2]
    exact fun h => Bool.false_ne_true h.2
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he i row hslot]; rfl
    | true => exact Bool.or_true _
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨reply, final, hrun⟩ := close_returns now b rel selected state dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (reply, final) := by
    rw [hrow, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := by
      show row.state ≠ _; rw [hla]; exact conn.State.noConfusion
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked_closed mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      state hclk1 hle quiet htw harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L _ row0 inc h4t0 hmatch).challenge_sync h4t0).2 config.receive_bytes key)
      (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (close_state_ne state).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg := .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterR (l ++ ([.clockTick t] ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ state hclk1
      hle quiet htw harr ⟨(close_state_ne state).1, (close_state_ne state).2.2.2⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2
      (((rowReads L _ row0 inc h4t0 hmatch).challenge_sync h4t0).2 config.receive_bytes key)
      (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst; show (match row.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : row0.state ≠ .SynSent := by rw [show row0.state = .LastAck from hla]; exact conn.State.noConfusion
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s.reports_owed)) = s.reports_owed := by
      show (row.reports.pending || (row.reports.pending || s.reports_owed)) = s.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro i row hslot
          rw [hp] at this; cases this
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (close_state_ne state).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl hrep hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt; exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, hnotgo, hgo_reply⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      have hnone := hgo_reply rfl
      subst hnone
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
      rw [hup.at_row] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
      obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' final
      let s' : Tcp M Bf Rn Rw Ow := { s1b with
        rows := back' (some final)
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hrep' : s'.reports_owed =
          (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
        change (final.reports.pending || (row.reports.pending || s.reports_owed)) =
          (s.reports_owed || row.reports.pending || final.reports.pending)
        cases final.reports.pending <;> cases row.reports.pending <;> cases s.reports_owed <;> rfl
      have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
        rw [hL]; exact hnow1_t
      have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
        intro j hj
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
        rw [eread']; simp only [hj, ↓reduceIte]
      have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
        rw [eread']; simp
      let go : CloseGoStep := TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
        go (m := m) rel1b hR hRows hNb hDue hslot1b state hcs_eq hmatch env hnow0 hrecv hdec hseg
          rfl hrep hdisc hnc hce' hnet_pair hloc_a.symm hloc_port hrem_port
          (fun hr => absurd hr (by simp [arv, dgArrival]))
          hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
          hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
        hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
        (by change now1.val = max now1.val now1.val; rw [Nat.max_self]) rfl rfl rfl rfl rfl hrep'
        hadvice rfl rfl ecount' hother' hat'
      obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_closing_ticked mem laws s1
        net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
        state hclk1 hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
      let after : Tcp M Bf Rn Rw Ow := { s1 with
        clock := now1
        rows := rows_final
        reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
      have hobs' : TcpObsEq mem after s' := by
        refine ⟨rfl, ?_, ?_⟩
        · rw [hcount, ecount', ecount]
        · intro j
          by_cases hj : j = i
          · subst hj; rw [hrowF, hat']
          · rw [hotherF j hj, hother' j hj, hup.other j hj]
      let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
        (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
        rest
      have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
        tcpTopRel_of_obsEq hobs' relS
      refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
        (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      · exact (by simpa only [L, List.append_assoc] using relA :
          TcpTopRel mem laws config key after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
      · intro event member at' time
        rcases List.mem_append.mp member with inClock | inStep
        · exact atC event inClock at' time
        · rw [hL] at atS; exact atS event inStep at' time
      · intro recover
        rw [hL] at onS
        simpa only [L, List.append_assoc] using onS (onC recover)
    · have hU2 : row0.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have flight : row0.send.max.val - row0.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
      obtain ⟨ack', step', c2', hgo', hlift', -, inside⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) row0 sg (runSack row decoded sg (dgCeBit dg))
          (runSackLen row decoded sg (dgCeBit dg)) env.state env.cold env.send_buf env.sacked env.iss_lo
          (Nat.lt_of_le_of_lt env.iss_le_una hU2) env.iss_le_una env.una_le_max (le_of_lt env.max_lim) hU2
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
      rw [hgo] at hgo'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgo')
      rw [hlift] at hlift'; obtain rfl := Result.ok_injective hlift'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, after⟩ := inside ⟨hlo, hhi⟩
      by_cases finished : (match row0.send.fin with
        | .Sent at' => decide ((if row0.send.una.val < ack.val then ack.val else row0.send.una.val) > at'.val)
        | _ => false) = true
      · have hclosed := (after.2 finished).2.2.1 hla
        have hfinal : final = { c2 with owes := c2.ack_owed || c2.owes } := (hnotgo hstepGo).2
        have hfinal_st : final.state = .Closed := by rw [hfinal]; exact hclosed.2.1
        have hrst_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hflags.1
        have hsyn_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hflags.2.1
        have hack_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hflags.2.2
        obtain ⟨hmiss, hpass⟩ := lastAck_closed_run_checks
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row0 sg bytes _ _ _ reply final hla hrun hrst_f hfinal_st env.next_lim htext
        have hfin_at : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
            at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val) := by
          have hfa : (match row.send.fin with
              | .Sent at' =>
                decide ((if row.send.una.val < ack.val then ack.val else row.send.una.val) > at'.val)
              | _ => false) = true := finished
          cases hf : row.send.fin with
          | Sent at' => rw [hf] at hfa; exact ⟨at', rfl, of_decide_eq_true hfa⟩
          | None => rw [hf] at hfa; simp at hfa
          | Queued => rw [hf] at hfa; simp at hfa
        refine TcpLayerTopCloseArriveLastAckFinLog.lastAck_fin_acked_closed now b rel selected hla quiet ?_
        intro dg' src' dst' net' bytes' decoded' sg' harr'
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := decodedArrival_unique harrival harr'
        exact ⟨hrst_f, hmiss, hpass, hsyn_f, hack_f, ack, reply, final, hlift, ⟨hlo, hhi⟩, hfin_at,
          hrun⟩
      · exact absurd (after.1 (Bool.eq_false_iff.mpr finished)).1 hstepGo

end CloseRowReads

end SharedHelpers

/-! ## Phase 1 `TcpTopInvPlus` Composition (`SynSentPlusJoin` & `SynRecvDuePlus`) -/

section Phase1Plus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Full `TcpTopInvPlus` `SYN-SENT` Phase-1 continuation powered by
`TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus` and
`TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk` with `synSentFactsOk_of_records`
(eliminating `facts`, `crossingExtra`, `synw`, `procRow`, and `urgProcRow`). -/
theorem connected_synSent_plus_joined
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopRel mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (tickSound : ∀ {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn},
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row (effNow s now))
    (synSentFirstNoFast : ∀ {cs : Nat → List (Inc Msg)} (slot : Usize) (row : conn.Conn Bf Rn)
      (inc : Inc Msg),
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (cs (slotRecordId slot row)).getLast? = some inc →
      ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1 →
      row.congestion.recovery ≠ .Fast)
    (unsent : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynSent →
      row.send.max.val ≤ row.send.iss.val →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key s l h now
      .SynSent :=
  TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus now H prepareTotal unsent
    (fun _ _ _ hR hRowsPlus hslot _ =>
      TcpLayerTopTimersTickResidual.tickRecordInputs_of_sound_residual now H.toRel hR hRowsPlus
        hslot (tickSound hslot))
    (fun slot row hslot hss hsent => by
      obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
      have hfour : HasFourTuple row.state := by rw [hss]; trivial
      obtain ⟨inc, hlast, _, _⟩ :=
        TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows hslot hfour
      by_cases hgt : 1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length
      · exact TcpLayerTopHandshakeSynSentDuePlus.noFast_of_syn_resent
          (hRowsPlus.recovery hslot hlast) hss hgt
      · exact synSentFirstNoFast slot row inc hslot hss hsent hlast (Nat.le_of_not_gt hgt))
    pathRoom react
    (TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk
      TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records react)

/-- Records-aware `SYN-RECEIVED` Phase-1 continuation wiring
`TcpLayerTopHandshakeSynRecvDuePlus.{synRecv_due_arrive_plus, synRecv_unsent_route_plus,
twOrdinary_of_twChallenge, synRecvProcArmTakenPlus_of_go}` directly into
`TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing` and
`TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm_of`, eliminating `plusRecords`,
`synRecvUnsentFresh`, `synRecvDueTwStay`, and due-tick `hco`/`hnc`/`hchallenge`. -/
theorem connected_synRecv_crossing_plus_joined
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotalPlus : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      RowReads row inc)
    (tickSound : ∀ {cs : Nat → List (Inc Msg)} {i : Usize} {row : conn.Conn Bf Rn},
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row (effNow s now))
    (savedTwRecords : ∀ (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
      (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived →
      row.reopen.from_tw = true → row.reopen.saved = some sv →
      cs (slotRecordId slot row) = pre ++ [prev, inc] →
      TcpLayerTopHandshakeSynRecvDuePlus.SavedTwRecords sv prev row.now.val)
    (synRecvUnsentDue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h
      now (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvDueTwNoRoom : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {slot : Usize}
      {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw current seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom current decoded seg = 0) →
      ArriveObl mem laws config key after l' h (effNow s now) b)
    (synRecvDueTwTakenEmptyQueue : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      {slot : Usize} {current : conn.Conn Bf Rn} {hasFin : Bool} {b : Bl},
      (after.owed_len.val = 0 ∨
        ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = true) →
      TcpTopInvPlus mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current (effNow s now) = false →
      current.incarnation.timers.retransmit = seq.FAR →
      current.user_timeout_at = seq.FAR →
      TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h (effNow s now) b)
    (synRecvDueAwaitedTaken : ∀ {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)},
      TcpTopInvPlus mem laws config key after l' h →
      after.clock = effNow s now →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem after slot current → current.state = .SynReceived →
        current.incarnation.send_cold.crossing = .Awaited →
        TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h
          (effNow s now) (.Upward (.Transport proto dg)))
<<<<<<< HEAD
=======
    (generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
>>>>>>> rebuild/claude-tcp-16-close-go
    (crossingInputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key s l h now
      .SynReceived := by
  have rel := H.toRel
  have hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotalPlus now H)
  have hgo : TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep :=
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of synRecvGoInputs
      TcpLayerTopHandshakeSynRecvDuePlus.synRecvGoStepSyn_discharge
  have hdue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR) :=
    TcpLayerTopHandshakeSynRecvDuePlus.synRecv_due_arrive_plus H hprep synRecvUnsentDue
      { tickInputs := fun _ _ _ hR hRowsPlus hslot _ _ =>
          TcpLayerTopTimersTickResidual.tickRecordInputs_of_sound_residual now rel hR hRowsPlus
            hslot (tickSound hslot)
        savedTwRecords := savedTwRecords
        prepareAfter := fun H_after pos =>
          TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
            (effNow s now) H_after.toRel pos (prepareTotalPlus (effNow s now) H_after)
        twNoRoom := synRecvDueTwNoRoom
        twOrdinary :=
          TcpLayerTopHandshakeSynRecvDuePlus.twOrdinary_of_twChallenge
            (fun {_ l' slot current _ inc1} _ hact htw =>
              have four : HasFourTuple current.state := by rw [htw]; trivial
              ((rowReads l' (slotRecordId slot current) current inc1 four hact.2.2.2).challenge_sync
                four).2 config.receive_bytes key)
        twTakenEmptyQueue := synRecvDueTwTakenEmptyQueue
        awaitedTaken := synRecvDueAwaitedTaken
        hprocTaken := TcpLayerTopHandshakeSynRecvDuePlus.synRecvProcArmTakenPlus_of_go hgo }
  have hunsent : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val) :=
    TcpLayerTopHandshakeSynRecvDuePlus.synRecv_unsent_route_plus H hprep hdue
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg =>
    exact hunsent proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state (Nat.le_of_not_gt sent)
  by_cases wake : row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR
  · exact hdue proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state wake
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (TcpLayerArrive.ok_inj (netRead.symm.trans network))
  have bytesEq := TcpLayerArrive.ok_inj (dataRead.symm.trans datagram)
  have synEq := TcpLayerArrive.ok_inj (synsRead.symm.trans syns)
  subst actualNet actualBytes actualSy
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) =>
        item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source ∧
        item.facts.ce =
          (if dg.packet.val.length < 2 then false
           else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
             ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
           else
             (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← below]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
  have ceSpec : ce_of net dg = ok
      (if dg.packet.val.length < 2 then false
       else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
         ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
       else
         (((dg.packet.val.getD 1 0#u8).val % 4) == 3)) :=
    TcpLayerTopDataArrivePrep.ce_of_spec net dg
      (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net addresses network)
  have ceEq : input.facts.ce = ce := by
    rw [ceInput]
    exact TcpLayerArrive.ok_inj (ceSpec.symm.trans ceRead)
  have four : HasFourTuple row.state := by rw [state]; trivial
  have hreopened : row.reopen.from_tw = true → row.incarnation.send_cold.crossing ≠ .Awaited := by
    obtain ⟨cs, _, hRowsPlus, _, _⟩ := H.witness
    obtain ⟨inc0, hlast0, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows selected four
    exact (hRowsPlus.reads selected hlast0).reopened_settled state
  exact TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing now proto dg src dst net bytes
    sy ce input decoded slot row rel network decode syns ignore find selected state wake inputBytes
    sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses datagram ceRead
    ceEq below inputLocal returnRoute hprep sent
    (fun _ _ _ _ _ hm => hm.crossing_offers four)
    (fun hnotAw inc hm hpassive =>
      (rowReads l (slotRecordId slot row) row inc four hm).crossing_taken state hpassive hnotAw)
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go hgo)
    (fun haw inc hm hpassive =>
      (rowReads l (slotRecordId slot row) row inc four hm).awaited_syns state hpassive haw)
    hreopened
<<<<<<< HEAD
    (fun _ => TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited)
=======
    (fun _ => generalKeepsAwaited)
>>>>>>> rebuild/claude-tcp-16-close-go
    (fun _ => TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm_of crossingInputs)
    (fun inc hm =>
      ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
        ((rowReads l (slotRecordId slot row) row inc four hm).challenge_sync four).2
          config.receive_bytes key⟩)

/-- Full Phase-1 arrival handler over `TcpTopInvPlus`, wiring
`TcpLayerTopHandshakeArrivalRoute.arrive_phase_one` (eliminating `icmpArrive` and
`handshakeTransport`), `listenerTimestamp_of_rowMatchesInc`, `connected_synSent_plus_joined`, and
`connected_synRecv_crossing_plus_joined`. -/
theorem arrive_phase_one_plus
    (prepareTotal : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (prepareTotalPlus : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      RowReads row inc)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row (effNow s now))
    (synSentFirstNoFast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (slot : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (cs (slotRecordId slot row)).getLast? = some inc →
      ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1 →
      row.congestion.recovery ≠ .Fast)
    (synSentUnsent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        row.send.max.val ≤ row.send.iss.val →
        ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem laws config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (savedTwRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
      (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg),
      TcpTopInvPlus mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived →
      row.reopen.from_tw = true → row.reopen.saved = some sv →
      cs (slotRecordId slot row) = pre ++ [prev, inc] →
      TcpLayerTopHandshakeSynRecvDuePlus.SavedTwRecords sv prev row.now.val)
    (synRecvUnsentDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key s l h →
      TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key s l h now
        (fun row => row.send.max.val ≤ row.send.iss.val ∧
          (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvDueTwNoRoom : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem laws config key s l h →
      TcpTopInvPlus mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw current seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom current decoded seg = 0) →
      ArriveObl mem laws config key after l' h (effNow s now) b)
    (synRecvDueTwTakenEmptyQueue : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem laws config key s l h →
      (after.owed_len.val = 0 ∨
        ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = true) →
      TcpTopInvPlus mem laws config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current (effNow s now) = false →
      current.incarnation.timers.retransmit = seq.FAR →
      current.user_timeout_at = seq.FAR →
      TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h (effNow s now) b)
    (synRecvDueAwaitedTaken : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem laws config key s l h →
      TcpTopInvPlus mem laws config key after l' h →
      after.clock = effNow s now →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem after slot current → current.state = .SynReceived →
        current.incarnation.send_cold.crossing = .Awaited →
        TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem laws config key after l' h
          (effNow s now) (.Upward (.Transport proto dg)))
<<<<<<< HEAD
=======
    (generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
>>>>>>> rebuild/claude-tcp-16-close-go
    (crossingInputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key s l h →
      IsPhase1Arrival mem s b →
      ArriveObl mem laws config key s l h now b :=
  fun now b H phase =>
    TcpLayerTopHandshakeArrivalRoute.arrive_phase_one now b H phase
      (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        now H.toRel pos (prepareTotalPlus now H))
      (listenerTimestamp_of_rowMatchesInc H.toRel)
      (connected_synSent_plus_joined now H prepareTotal (fun slot => tickSound now H slot)
        (fun slot row inc hslot hss hsent hlast hle =>
          synSentFirstNoFast slot row inc H hslot hss hsent hlast hle)
        (synSentUnsent now H) pathRoom react)
      (connected_synRecv_crossing_plus_joined now H prepareTotalPlus rowReads
        (fun slot => tickSound now H slot)
        (fun cs slot row sv pre prev inc hR hRP hslot hsr hftw hsav hcs =>
          savedTwRecords cs slot row sv pre prev inc H hR hRP hslot hsr hftw hsav hcs)
        (synRecvUnsentDue now H)
        (fun H' target htw hne hnoRoom => synRecvDueTwNoRoom now H H' target htw hne hnoRoom)
        (fun hempty H' target htw hdue hret hut =>
          synRecvDueTwTakenEmptyQueue now H hempty H' target htw hdue hret hut)
        (fun H' hclk => synRecvDueAwaitedTaken now H H' hclk)
<<<<<<< HEAD
        crossingInputs synRecvGoInputs)
=======
        generalKeepsAwaited crossingInputs synRecvGoInputs)
>>>>>>> rebuild/claude-tcp-16-close-go

end Phase1Plus

/-! ## Section 1: Minimal Row-Emit & `HostLinkMtuZero`-Paired Phase 4 (`Phase4TimersPlusHz`) -/

section Phase4MinimalHz

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Minimal `RowEmitPlusResidual` extending `TcpLayerTopTimersRowEmitResidual.RowEmitMinimalResidual`
with only `RowRecovery` and `RowReads` preservation across `output.Conn.sent`
(`RowPathCong`, `RowSackCong`, and `ReopenKept` are already discharged by
`sent_preserves_path_and_cmss` and `recordsInv_after_emit_of_sent`). -/
structure RowEmitMinimalPlusResidual (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  minimal : RowEmitMinimalResidual mem laws config key
  records_after :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment},
      let nm := slotRecordId at_ row
      let net := rowNet row.ends.network
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s' cs l →
      NotBeforeInv mem laws s' cs l →
      DueInv mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      SentCorePreserved row row' →
      cs nm = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
      let tx : Tx :=
        { t := s'.clock.val
          seg := seg
          bytes := tcpOcts out'.val
          ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
          dontFragment := true
          loc := loc }
      let more := rowSendMore row inc.pair
      (RowRecovery row inc → RowRecovery row' (Inc.appendOwn inc [.entry (.sent tx more)])) ∧
      (RowReads row inc → RowReads row' (Inc.appendOwn inc [.entry (.sent tx more)]))

/-- Build `TcpLayerTopRowsInvPlusPrepare.RowEmitPlusResidual` directly from
`RowEmitMinimalPlusResidual` via `TcpLayerTopTimersRowEmitResidual.rowEmitResidual_of_minimal`. -/
theorem rowEmitPlusResidual_of_minimal
    (res : RowEmitMinimalPlusResidual mem laws config key) :
    RowEmitPlusResidual mem laws config key where
  step := by
    intro s' s'' cs l at_ row row' init inc hd out out' seg
    dsimp only
    intro hR hRowsP hNB hDue hslot hslot'' hcnt hother hclk hro hao
      ready hfinOk hspan hnow hwr hsent hcore hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin
    have hbase := (rowEmitResidual_of_minimal res.minimal).step hR hRowsP.1 hNB hDue
      hslot hslot'' hcnt hother hclk hro hao ready hfinOk hspan hnow hwr hsent hcore
      hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin
    have hrec := res.records_after hR hRowsP hNB hDue hslot hslot'' hcnt hother hclk hro hao
      ready hfinOk hspan hnow hwr hsent hcore hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin
    exact
      { toRowEmitStepResidual := hbase
        recovery_after := hrec.1
        reads_after := hrec.2 }

/-- `TcpTopInvPlus` obligation for `Layer.unsent` on `Prepared.Row at_` with
`HostLinkMtuZero s'` available (paired via `meetsRfc_pair_hostLinkMtuZero`). -/
def TimerRowUnsentPlusHz (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize),
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    TcpTopInvPlus mem laws config key s l h →
    m.LayerInst.prepare s now = ok (some hd, s') →
    s'.prepared = .Row at_ →
    TcpTopInvPlus mem laws config key s' (l ++ es) h →
    HostLinkMtuZero s' →
    ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)

/-- Direct `TcpTopInvPlus` discharge of `Layer.unsent` on `Prepared.Row at_` from
`RowEmitMinimalPlusResidual` and `HostLinkMtuZero s'`. -/
theorem timer_row_unsent_plus_of_minimal
    (resMin : RowEmitMinimalPlusResidual mem laws config key) :
    TimerRowUnsentPlusHz mem laws config key := by
  let res : RowEmitPlusResidual mem laws config key := rowEmitPlusResidual_of_minimal resMin
  intro s s' l es h now hd at_
  dsimp only
  intro H prep selected H' hz f
  have rel := H.toRel
  have rel' := H'.toRel
  obtain ⟨row0, hslot0, ready0, hfinOk0, hspan0, _, heff_eq, hrow_now0,
    tos, _, hsend, htos_div⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0 : out0.length = hd.len.val := by
    show out0.val.length = hd.len.val
    simp [out0]
  obtain ⟨s_emit, out', row, after, _, hout'_len, hslot, hslot_emit, hcnt_emit, hother_emit,
    hwr, hsent, hcore_after, hs_emit_clk, _, _, _, _, _, _, hs_emit_ro, hs_emit_ao, _, _⟩ :=
    emit_row_exec_spec now hd at_ out0 rel prep selected rel' hout0
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  obtain ⟨t_ref, ht_row, ht_cnt, heq_unsent⟩ :=
    refused_chosen_row_eq_unsent_chosen mem laws.rows hz selected hr_at (now := now)
  let s_ref : Tcp M Bf Rn Rw Ow := { s' with rows := t_ref }
  have hstep_ref : stepped s_ref now = s_ref := by
    unfold stepped
    split
    · rename_i hgt
      have hgt_v : s'.clock.val < now.val := hgt
      have hev := congrArg UScalar.val heff_eq
      rw [effNow_val] at hev; omega
    · rfl
  obtain ⟨o_mut, back, hread_mut, hmut⟩ := laws.rows.1 t_ref at_
  rw [ht_row at_, hr_at] at hread_mut
  obtain rfl := (ok_inj hread_mut).symm
  let row' : conn.Conn Bf Rn :=
    { after with incarnation.send_cold :=
      { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } }
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 t_ref at_ row back hmut row'
  have hat_add : at_.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := cnt.hBounds
    rw [UScalar.max_def]
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]; omega
  obtain ⟨next_turn, hnext_turn, _⟩ :=
    ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) hat_add)
  have hcnt_t_back : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row')) =
      ok cnt := hcnt_back.trans (ht_cnt.trans hcnt)
  let turn' : Usize := if next_turn < cnt then next_turn else 0#usize
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back (some row'), turn := turn', prepared := .Nothing }
  have hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'' := by
    change Tcp.refused_chosen mem s' now = ok s''
    rw [heq_unsent]
    unfold Tcp.unsent_chosen
    rw [step_clock_eq mem s_ref now, bind_ok]
    simp only [uncurry_apply_pair, hstep_ref]
    have hprep_ref : s_ref.prepared = .Row at_ := selected
    have hrows_ref : s_ref.rows = t_ref := rfl
    have heff_ref : effNow s_ref now = effNow s' now := rfl
    have hbuilt_ref : s_ref.built = s'.built := rfl
    have hrow'_eta : ({ after with incarnation := { after.incarnation with send_cold :=
        { after.incarnation.send_cold with timer_resent_end :=
          row.incarnation.send_cold.timer_resent_end } } } : conn.Conn Bf Rn) = row' := rfl
    change (match s_ref.prepared with | _ => _) = _
    rw [hprep_ref]
    simp only [hrows_ref, hmut, bind_ok, uncurry_apply_pair, hbuilt_ref, heff_ref, heff_eq, hsent]
    simp only [hrow'_eta, hnext_turn, hcnt_t_back, bind_ok]
    dsimp only [s_ref, s'', turn']
    split <;> rfl
  have hr''_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows at_ = ok (some row') := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) at_ = ok (some row')
    rw [hread_back at_]; simp
  have hslot'' : SlotSome mem s'' at_ row' := ⟨cnt, hcnt_t_back, hat_lt, hr''_at⟩
  have hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows :=
    hcnt_t_back.trans hcnt.symm
  have hother_eq : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j := by
    intro j hj
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = _
    rw [hread_back j]; simp [hj, ht_row j]
  have hs''_turn : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok n →
      0 < n.val → s''.turn.val < n.val := by
    intro n hn hpos
    rw [hcnt_t_back] at hn; obtain rfl := ok_inj hn
    dsimp only [s'', turn']
    split
    · rename_i hlt_n; exact hlt_n
    · exact hpos
  have hcore : SentCorePreserved row row' :=
    sentCorePreserved_with_timer_resent_end hcore_after row.send_cold.timer_resent_end
  obtain ⟨cs, hR, hRowsP, hNB, hDue⟩ := H'.witness
  have hRows := hRowsP.1
  set nm := slotRecordId at_ row
  have hwf_ft := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ready0.live
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, inc, hlast_inc, hrm0, _⟩ := hwf_ft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq ready0.live
  obtain ⟨seg, hencs, _, hseq, hack, hdlen, hsyn, hfin, _⟩ :=
    emit_row_wire_spec now hd at_ row inc.pair out0 out' rel prep selected rel' hslot
      hpair_eq hout'_len hwr
  have hstepP := res.step hR hRowsP hNB hDue hslot hslot_emit hcnt_emit hother_emit
    hs_emit_clk hs_emit_ro hs_emit_ao ready0 hfinOk0 hspan0 hrow_now0 hwr hsent hcore_after
    hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
      row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcPort, hdstPort, hrst_bit⟩ :=
    emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out0 out' seg inc.pair ready0 hspan0 hbuf hpair_eq hwr hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstepP.no_rst_bit
  set t := s'.clock.val
  set more := rowSendMore row inc.pair
  let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := loc }
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair tx more (tcpIpRefusalOf f)
  set sfx : List (Ev Msg) := [.entry (.sent tx more)]
  set inc2 := Inc.appendOwn inc sfx
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
  have hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ emitCallsEvs nm inc.pair t tx more emitAuxNil) nm after inc2 :=
    rowMatchesInc_after_emit hRows hslot hrm0 hcore_after hstepP.touched_holds
  obtain ⟨hCR_e, hCNB_e, hCDue_e⟩ := hstepP.post_slot hrm_emit
  have hrec_id_after : slotRecordId at_ after = nm := by
    simp only [nm, slotRecordId, hcore_after.generation_eq]
  have hft_after : HasFourTuple after.state := hcore_after.hasFourTuple_iff.mpr ready0.live
  have hgl_after : (cs' (slotRecordId at_ after)).getLast? = some inc2 := by
    rw [hrec_id_after]
    simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany, inc2]
    cases inc; rfl
  have hrm_emit' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2 := by
    simpa only [hrec_id_after] using hrm_emit
  have hrm_unsent' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ [CallsEv.unsentSeg (slotRecordId at_ after) inc.pair tx more (tcpIpRefusalOf f)])
      (slotRecordId at_ after) row' inc2 :=
    rowMatchesInc_unsent_of_emit hrm_emit'
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) ((l ++ es) ++ [ev]) nm row' inc2 := by
    simpa only [hrec_id_after] using hrm_unsent'
  have hC_rows : ChangedRows mem laws config key s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCR_e' : ChangedRows mem laws config key s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCR_e
    have h := changedRows_unsent_of_emit hslot_emit hslot'' hft_after hgl_after
      hrm_emit' hrm_unsent' hCR_e'
    simpa only [hrec_id_after] using h
  have hC_nb : ChangedNotBefore mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCNB_e' : ChangedNotBefore mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCNB_e
    have h := changedNotBefore_unsent_of_emit (s'' := s'') (refusal := tcpIpRefusalOf f)
      (v := row.send_cold.timer_resent_end) hslot_emit hs_emit_clk.symm
      hft_after hgl_after hrm_emit' hCNB_e'
    simpa only [hrec_id_after] using h
  have hC_due : ChangedDue mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCDue_e' : ChangedDue mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCDue_e
    have h := changedDue_unsent_of_emit (s'' := s'') (refusal := tcpIpRefusalOf f)
      (v := row.send_cold.timer_resent_end) hslot_emit hs_emit_clk.symm
      hft_after hgl_after hrm_emit' hCDue_e'
    simpa only [hrec_id_after] using h
  have hci := rel'.clock_inv
  have hq := rel'.host_queue
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet_eq : net0 = rowNet row.ends.network := by
    rw [← hpair_eq] at hnet0
    cases hn : row.ends.network <;> simp [endsToPair, network, rowNet, hn] at hnet0 ⊢ <;>
      exact hnet0.symm
  subst net0
  have hent_time : ∀ y ∈ entries inc.log, y.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le hrm0.in_names inc hinc_mem
  obtain ⟨htr_sent, _⟩ := endpointTraceUntimed_and_noPending_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened tx more htr0 hrm0.no_pending_obl hent_time
    (fun hr => by rw [hno_rst] at hr; cases hr) hrm0.not_ended hrm0.no_abort_call
    hstepP.valid_sent hstepP.sent_obl hstepP.syn_ack_ts
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨rowNet row.ends.network, hnet0, fun ev0 hev0 => ?_, ?_⟩
    · have hown_eq : inc2.own = inc.own ++ sfx := by cases inc; rfl
      rw [hown_eq, List.mem_append] at hev0
      rcases hev0 with h1 | h2
      · exact hown0 ev0 h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · rw [appendOwn_entries]
      exact htr_sent
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ [ev])) cs' := by
    rw [toHostLog_append]
    change HostReads _ _ _ _ (toHostLog (l ++ es) ++ [.conn nm (emitSentTag inc.pair tx more)]) cs'
    have hext_eq :
        TcpLayerTopTimersTickReads.extendMany inc ([emitSentTag inc.pair tx more].map (·.ev)) =
          inc2 := by
      cases inc; rfl
    have htag_ok : TagOk inc.pair (emitSentTag inc.pair tx more) := by
      unfold TagOk Fits
      refine ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
        by simp [emitSentTag, Ev.openCall, OpensOk]⟩
      simp only [emitSentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      exact ⟨hsrcPort, hdstPort, rfl⟩
    have hhr := TcpLayerTopTimersTickReads.hostReads_append_entries hR hrm0.in_names hcs_nm
      [emitSentTag inc.pair tx more] hci.host_time_le
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact htag_ok)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; simp [EvOk, emitSentTag])
      (fun hend => by rw [hext_eq, hrm'.not_ended] at hend; cases hend)
      (by
        intro ys _ _ p hp
        have hlen_ys : TcpLayerTopRecoverable.total init + inc.own.length + ys.length =
            TcpLayerTopRecoverable.total init +
              (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).own.length := by
          rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, Nat.add_assoc]
        rw [hlen_ys] at hp
        unfold stateOf at hp
        rw [TcpLayerTopRecoverable.current_last
          (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))) init] at hp
        dsimp only at hp
        have hpair_ext :
            (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).pair = inc.pair := by
          cases inc; rfl
        have hp_eq : p = inc.pair := by
          split at hp
          · simp at hp
          · split at hp
            · split at hp
              · split at hp <;> simp at hp
              · split at hp
                · rw [← hpair_ext]; simpa using hp
                · simp at hp
            · rw [← hpair_ext]; simpa using hp
        subst p
        unfold stateOf
        rw [TcpLayerTopRecoverable.current_last inc init]
        dsimp only
        have hlog_id : inc.carried ++ inc.own = inc.log := rfl
        have hpr_id : proj (entries (inc.carried ++ inc.own)) = inc.proto := rfl
        rw [hpr_id, hrm0.not_ended]
        by_cases hph : phase inc.agreed inc.proto = .start
        · have hst_ss : row.state = .SynSent := by
            have h1 : rowPhase row = .start := hrm0.phase_eq.symm.trans hph
            unfold rowPhase at h1
            have hft0 := ready0.live
            cases hst0 : row.state with
            | SynSent => rfl
            | Closed => simp [HasFourTuple, hst0] at hft0
            | Listen => simp [HasFourTuple, hst0] at hft0
            | _ => rw [hst0] at h1; simp at h1
          have hnl : listens inc.log = false := (hrm0.live_sync ready0.live).2 hst_ss
          have hlive_c := (hrm0.live_sync ready0.live).1
          have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
          have hany : (entries inc.log).any Entry.openCall = true := by
            unfold connectionLive at hlive_c
            simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive_c
            exact hlive_c.1
          have hao : activeOpen inc.log = true := by
            unfold activeOpen
            unfold listens at hnl
            generalize entries inc.log = tr at hany hnl ⊢
            unfold lastCall at hnl ⊢
            induction tr using List.reverseRecOn with
            | nil => simp at hany
            | append_singleton tr e ih =>
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.filterMap_cons] at hnl ⊢
              cases e with
              | user _ c =>
                cases c with
                | openActive _ _ _ => rfl
                | openPassive _ => simp at hnl
                | _ =>
                  simp only [List.any_append, List.any_cons, List.any_nil,
                    Entry.openCall, Bool.or_false] at hany
                  exact ih hany hnl
              | _ =>
                simp only [List.any_append, List.any_cons, List.any_nil,
                  Entry.openCall, Bool.or_false] at hany
                exact ih hany hnl
          rw [hlog_id]
          simp [hph, hnl, hao]
        · simp [hph])
      (by rw [hext_eq]; exact hinc2_ok)
      (by rw [hext_eq]; exact hstepP.reopens_ok)
    simpa [emitSentTag] using hhr
  have hStep : SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] t at_ row row' init inc inc2 :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt_eq
      other := hother_eq
      generation_eq := hcore.generation_eq
      cs_nm := hcs_nm
      cs'_nm := by
        simp [cs', nm, TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc2]
        cases inc; rfl
      cs'_other := fun n hn => by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm0
      quiet := fun h0 hh0 => by
        obtain rfl := List.mem_singleton.mp hh0
        exact ⟨emitSentTag inc.pair tx more, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := fun hr => hr }
  have hev_time : ∀ e ∈ ([ev] : List (CallsEv Msg)), e.time = some t := fun e he => by
    obtain rfl := List.mem_singleton.mp he; rfl
  have hnd' : NonDecreasing ((l ++ es) ++ [ev]) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hev_time
  have hlat' : (tcpHostForm config.receive_bytes key).latest ((l ++ es) ++ [ev]) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hev_time
  have hClk'' : ClockInv mem laws config.receive_bytes key s'' ((l ++ es) ++ [ev]) :=
    { key_eq := hci.key_eq
      non_decreasing := hnd'
      clock_eq := hlat'.symm
      host_time_le := fun e he ta hta => by
        rw [toHostLog_append, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain rfl := List.mem_singleton.mp he
          simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta]
      owed_cap_pos := hci.owed_cap_pos
      owed_cap_ok := hci.owed_cap_ok
      owed_len_le := hci.owed_len_le
      owed_start_lt := hci.owed_start_lt
      turn_bound := hs''_turn
      deferred_clock := hci.deferred_clock
      row_now_le := fun j r0 hs0 => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.now_eq]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old }
  have hPairs : ChangedPairs mem s'' at_ row' :=
    changedPairs_of_fourTuple hStep hRows hcore ready0.live
  have hRows'' : RowsInv mem laws config key s'' cs' ((l ++ es) ++ [ev]) :=
    rowsInv_after hStep hR hRows hR' hClk'' hC_rows hPairs
  have hNB'' : NotBeforeInv mem laws s'' cs' ((l ++ es) ++ [ev]) :=
    notBefore_after hStep hRows hNB hC_nb
  have hDue'' : DueInv mem laws s'' cs' ((l ++ es) ++ [ev]) :=
    due_after hStep hRows hDue hC_due
  obtain ⟨hpm_eq, hcm_eq, hreop_cases⟩ := sent_preserves_path_and_cmss
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row after s'.built s'.clock (hRows.cold_mask_sound at_ row hslot) hsent
  have hReopKept : ReopenKept row after :=
    TcpLayerTopTimersRowEmitInputs.reopenKept_of_emit hcore_after
      (fun _ hftw' => hreop_cases.elim
        (fun heq => ⟨by rw [← heq]; exact hftw', congrArg (·.saved) heq⟩)
        (fun hfalse => by rw [hfalse] at hftw'; cases hftw'))
  have hRec'' : RecordsInv laws s'' cs' :=
    recordsInv_after_unsent rfl hStep hRowsP.2 hcore_after hpm_eq hcm_eq
      hstepP.recovery_after hstepP.reads_after hReopKept
  obtain ⟨ost, host0, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState ((l ++ es) ++ [ev]) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    rfl
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ [ev]) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    rfl
  have hlive' : row'.state ≠ .Closed := (hcore.ne_closed_listen ready0.live).1
  have hlive0 : row.state ≠ .Closed := by
    intro hc; have hf : HasFourTuple row.state := ready0.live; rw [hc] at hf; exact hf
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ [ev]) :=
    { owed_match := by
        refine ⟨ost, host', hq1, hq2, hq3, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs0, hidr, hrs, hm⟩ := hq4 n entry hmem
          rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
          · subst j; subst r0
            exact ⟨at_, row', ends, sq, tos0, hop0, tp, tv, te, hslot'',
              (recordId_eq hStep).trans hidr, hcore.reset_eq.trans hrs, hm⟩
          · exact ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs_new, hidr, hrs, hm⟩
        · intro j r0 ends sq tos0 hop0 tp tv te hs0 hrs
          rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            rw [recordId_eq hStep]
            exact hq5 at_ row ends sq tos0 hop0 tp tv te hslot (hcore.reset_eq.symm.trans hrs)
          · exact hq5 j r0 ends sq tos0 hop0 tp tv te hs_old hrs
      deferred_rows_sync := fun ⟨j, r0, hs0, hst0, hbit⟩ => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hq.deferred_rows_sync ⟨at_, row, hslot, hlive0, hbit⟩
        · exact hq.deferred_rows_sync ⟨j, r0, hs_old, hst0, hbit⟩
      deferred_row_logged := fun j r0 hs0 hst0 hbit => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [recordId_eq hStep]
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact List.mem_append_left _ (hq.deferred_row_logged at_ row hslot hlive0 hbit)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r0 hs_old hst0 hbit)
      deferred_owed_imp := hq.deferred_owed_imp
      deferred_mask_bits := hq.deferred_mask_bits
      deferred_at_far := hq.deferred_at_far
      reports_owed_sound := fun hro0 j r0 hs0 => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.reports_eq]; exact hq.reports_owed_sound hro0 at_ row hslot
        · exact hq.reports_owed_sound hro0 j r0 hs_old
      advice_owed_sound := fun hao0 j r0 hs0 => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          have hna : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed :=
            hcore.neg_advice_eq
          rw [hna]
          exact hq.advice_owed_sound hao0 at_ row hslot
        · exact hq.advice_owed_sound hao0 j r0 hs_old
      pending_reports_match := by
        refine ⟨prs, hprs', hprs_nd, fun j r0 hs0 => ?_, fun n rp => ?_⟩
        · rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            unfold rowPendingReports; rw [hcore.reports_eq]
            exact hp2 at_ row hslot
          · exact hp2 j r0 hs_old
        · rw [hp3 n rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
            · subst j; subst r0
              exact ⟨at_, row', hslot'', (recordId_eq hStep).trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_new, hidr, hr⟩
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
            · subst j; subst r0
              exact ⟨at_, row, hslot, (recordId_eq hStep).symm.trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [← hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_old, hidr, hr⟩ }
  have hKept'' : Kept (tcpHostForm config.receive_bytes key) tcpReading
      ((l ++ es) ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) := by
    have hhost2 : (tcpHostForm config.receive_bytes key).Allowed ((l ++ es) ++ [ev]) := by
      refine ⟨⟨cs', hR'⟩, ⟨ost, host'⟩, ⟨prs, hprs'⟩, hnd', ?_,
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
      exact unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
        (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; exact fun hc => nomatch hc)
    refine TcpLayerTopDataKept.kept_step rel'.kept hhost2 ?_ ?_ ?_ ?_
    · simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow, tcpReading, ev]
    · simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, ev]
    · simp [ups, Machines.Calls.Ev.asUp, tcpHostForm, HostCalls.form, CallsEv.up, ev]
    · simp only [downs, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        tcpHostForm, HostCalls.form, CallsEv.down, ev]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
        ready0.cold_tx_sound ready0.tx_ok ready0.built_ok
      have hcast_le : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val ≤
          s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have hlen_le4 : hd.len.val ≤ 4294967295 := by
        have := ready0.len_eq; have := hbh.1; have := hbh.2.2.1; omega
      obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
        TcpLayerTopTimersReset.send_of_owed_fields
          ⟨row.ends, 0#u32, 0#u32, 0#u8, tos, row.settings.hop_limit, false, 0#u32, 0#u32⟩
          hd.len hlen_le4 hd.requested hsend
      simp only [tcpReading]
      refine ⟨?_, ?_, hrq_proto, ?_, ?_, ?_, rfl, ?_⟩
      · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · exact hrq_df
      · rw [hrq_tos, htos_div]; rfl
      · intro v hv
        have hv' : row.settings.hop_limit = some v := hrq_hop.symm.trans hv
        simp only [more, rowSendMore, hv']
      · rw [hrq_pay, ← hout'_len]; simp [tx, tcpOcts]
  have hnw'' : NoWireClose (toHostLog ((l ++ es) ++ [ev])) :=
    rel'.no_wire_close.appendCalls (NoWireClose.conn (fun _ hc => by cases hc))
  have hof'' : OpenFirstLog (toHostLog ((l ++ es) ++ [ev])) :=
    rel'.open_first.appendCalls (NoActiveOpen.conn (fun _ _ _ _ hc => by cases hc))
  have hPlus'' : TcpTopInvPlus mem laws config key s'' ((l ++ es) ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) :=
    ⟨hKept'', hClk'', hQ'', ⟨cs', hR', ⟨hRows'', hRec''⟩, hNB'', hDue''⟩, hnw'', hof''⟩
  have hclk_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) [ev] := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hev_time
  have hproto_ext : inc2.proto = inc.proto ++ [.sent tx] :=
    (appendOwn_proto inc [.entry (.sent tx more)]).trans rfl
  have howned : ActiveRowOwns mem laws s'' ((l ++ es) ++ [ev]) nm inc2 :=
    ⟨at_, row', hslot'', hlive', recordId_eq hStep, hrm'⟩
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step hci hR hRows hClk'' hQ'' hR' hRows''
      (le_refl t) (le_refl t) (active_before hStep hlive0) hStep.cs_nm hStep.cs'_nm
      hStep.cs'_other (fun n named => (names_after hStep n).mp named) hStep.agreed_eq ?_
      (Or.inl ⟨⟨[.sent tx], hproto_ext,
        (fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc),
        (fun e he => by obtain rfl := List.mem_singleton.mp he; rfl)⟩, howned⟩)
      (fun e he _ _ heq => by obtain rfl := List.mem_singleton.mp he; nomatch heq)
    intro j r0 cur hact
    rcases active_after hStep hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨[.sent tx], hproto_ext,
        fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc⟩,
        recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  exact ⟨s'', [ev], hunsent, by simpa only [List.append_assoc] using hPlus'', hAt, hOnTime⟩

/-- `PrepareStepPlus` variant where `HostLinkMtuZero s'` is available to the `o = some hd`
continuation, matching `meetsRfc_pair_hostLinkMtuZero`. -/
def PrepareStepPlusHz (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s l h} (now : U64),
    TcpTopInvPlus mem laws config key s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → HostLinkMtuZero s' →
        hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))

/-- Complete Phase-4 interface over `TcpTopInvPlus` with `HostLinkMtuZero`-paired `prepare`. -/
structure Phase4TimersPlusHz (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  prepare_step : PrepareStepPlusHz mem laws config key
  unblocked_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key s l h →
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key s' l h
  wake_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key s l h →
    let r := tcpHostForm config.receive_bytes key
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  progress_step : TimerProgressPlus mem laws config key

/-- Build `Phase4TimersPlusHz` directly from `PrepareStepPlusHz`. -/
theorem phase_four_timers_plus_hz (prepare : PrepareStepPlusHz mem laws config key) :
    Phase4TimersPlusHz mem laws config key where
  prepare_step := prepare
  unblocked_step := unblocked_step_plus
  wake_step := fun H => TcpLayerTopTimersWakeStep.wake_step H.toRel
  progress_step :=
    progress_step_of_prepare_step_plus (fun now H => by
      obtain ⟨o, s', es, run, kept, _⟩ := prepare now H
      exact ⟨o, s', es, run, kept⟩)

/-- Unified `PrepareStepPlusHz` composer powered by `RowEmitMinimalPlusResidual` and
`timer_row_unsent_plus_of_minimal` (no `hostLinkMtuZero`, no `timerRowUnsentCond`, no
`RowEmitResidual`, no Phase-4 `RecordsPreserved`). -/
theorem prepareStepPlusHz_of_minimal
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      TickRecordPlusResidual (mem := mem) laws cs i row (effNow s now))
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowPlusResidual row (effNow s now))
    (rowEmitMinimal : RowEmitMinimalPlusResidual mem laws config key) :
    PrepareStepPlusHz mem laws config key := by
  have dueOffer : DueOfferReceiptPlus mem laws config key :=
    dueOfferPlus_of_plus_inputs tickResidual tickDeferred
  let rowEmitPlus := rowEmitPlusResidual_of_minimal rowEmitMinimal
  intro s l h now H
  have rel := H.toRel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      prepare_owed_reset_step_plus now H hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, fun hd eq _ => rest hd eq, hnone⟩
  · have hrem : s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = effNow s now) := by
      by_cases hemp : s.owed_len = 0#usize
      · exact Or.inl hemp
      · right
        have hpos : s.owed_len.val > 0 :=
          Nat.pos_of_ne_zero (fun z => hemp (UScalar.eq_of_val_eq z))
        by_cases hbit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact absurd ⟨hpos, Or.inl hbit⟩ hcase
        · refine ⟨hbit, ?_⟩
          by_contra hne
          exact hcase ⟨hpos, Or.inr hne⟩
    obtain ⟨_, _, rowsP, _, _⟩ := H.witness
    obtain ⟨count, counted, _⟩ := rowsP.1.count_ok
    obtain ⟨o, s', es, run, kept, timed, onTime⟩ :=
      prepare_records_of_offers_at_prior_plus now H count counted
        (fun asked current prior i hAsked currPlus priorAt _ => by
          obtain ⟨present, back, actual, write⟩ := laws.rows.1 current.rows i
          cases present with
          | none =>
            have offerNone : Tcp.offer mem current i asked = ok (none, current) := by
              unfold Tcp.offer
              rw [write, bind_ok]
              have hback := laws.rows.2.2.2 current.rows i back write
              simp [hback]
            exact ⟨none, current, [], offerNone,
              by simpa only [List.append_nil] using currPlus,
              (fun _ hmem => nomatch hmem),
              (fun hrec => by simpa only [List.append_nil] using hrec)⟩
          | some row =>
            exact offer_row_records_at_prior_plus now asked H hAsked currPlus priorAt actual
              dueOffer idleRestart (fun {_ _ _} now0 {_ _} plus0 slot0 =>
                offerRowPlusInputs_of_residual now0 plus0 slot0 (offerResidual now0 plus0 slot0)))
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq hz'
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ :=
        TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          timerResetColdFallback_plus now hd H hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow,
          trivial, onTime,
          timer_row_emit_plus rowEmitPlus now hd at_ H run hrow kept,
          timer_row_unsent_plus_of_minimal rowEmitMinimal now hd at_ H run hrow kept hz',
          timerRowDeferred_plus now hd at_ H run hrow kept⟩
    · intro eq
      subst o
      exact prepare_none_continuations_plus now H run kept onTime

/-- Complete `Phase4TimersPlusHz` builder from minimal `RowsInvPlus` inputs powered by
`RowEmitMinimalPlusResidual`. -/
theorem phaseFourTimersPlusHz_of_minimal
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      TickRecordPlusResidual (mem := mem) laws cs i row (effNow s now))
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key)
    (offerResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s i row →
      OfferRowPlusResidual row (effNow s now))
    (rowEmitMinimal : RowEmitMinimalPlusResidual mem laws config key) :
    Phase4TimersPlusHz mem laws config key :=
  phase_four_timers_plus_hz
    (prepareStepPlusHz_of_minimal tickResidual tickDeferred idleRestart offerResidual
      rowEmitMinimal)

end Phase4MinimalHz

/-! ## Section 2: Phase-3 `TcpTopInvPlus` Due-Arrival Wiring (`TcpLayerTopCloseArriveDuePlus` & `PeerFinResidual`) -/

section CloseDuePlusWire

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Definitional bridge from `TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus` to
`TcpLayerTopCloseArriveDuePlus.TickDeferredPlusReceipt` (sharing `unheld` and `heldExpiry`
between Phase 3 and Phase 4). -/
theorem tickDeferredPlusReceipt_of_prepare
    (h : TickDeferredReceiptPlus (mem := mem) laws config key) :
    TickDeferredPlusReceipt (mem := mem) laws config key where
  unheld := h.unheld
  heldExpiry := h.heldExpiry

/-- Phase-3 `CloseArrivalInputs` composer over `TcpTopInvPlus` wiring
`TcpLayerTopCloseArriveDuePlus.{closing_due_arrive_plus, lastAck_due_arrive_plus,
peerFin_arrival_plus_of_residuals}` and `TcpLayerTopCloseArrivePeerFinResidual.peerFinGoInputsResidual_of_leaf`,
eliminating `twRowFacts`, `peerFinDue`, `LAST-ACK` `deferredControl`, `lastAckFinAckedLog`,
`timerTickRecordInputs`, and `timerTickDeferredReceipt`, and shrinking `PeerFinGoInputs` to
`PeerFinGoLeafResidual`. -/
theorem closeInputs_plus_of_duePlus
    (total : TcpLayerTopCloseArrivalInputs.PrepareTotal mem laws config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      RowReads row inc)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinLeaf : PeerFinGoLeafResidual)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row (effNow s now))
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg} (now : U64),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row (effNow s now) →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now) →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (deferredPlus : TickDeferredPlusReceipt (mem := mem) laws config key)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (effNow s now) →
        s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      laws config key) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem laws config key s l h now b := by
  intro s l h now b hRelPlus h3
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  exact TcpLayerTopCloseArrivalInputs.close_arrival_inputs now b hRelPlus.toRel total
    { time_wait_due_listener :=
        TcpLayerTopCloseArriveTwLeaves.time_wait_due_listener hRelPlus.toRel total hoffer
      time_wait_stay :=
        TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_tcpTopInvPlus hRelPlus b)
      time_wait_retransmit := fun _ _ _ sel htw => by
        obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
        exact hact.2.2.2.tw_retransmit_clear htw
      time_wait_timestamp := fun _ _ _ _ _ _ _ act => act.2.2.2.settings_reads.1
      time_wait_challenge := fun i row _ _ htw _ inc act =>
        have four : HasFourTuple row.state := by rw [htw]; trivial
        ⟨act.2.2.2.settings_reads.2.1, act.2.2.2.settings_reads.2.2,
          ((rowReads l (slotRecordId i row) row inc four act.2.2.2).challenge_sync four).2
            config.receive_bytes key⟩
      time_wait_no_room :=
        TcpLayerTopCloseArriveTwNoRoom.time_wait_no_room now b hRelPlus.toRel h3
      closing := fun i row hasFin sel hcl => by
        have hslot : SlotSome mem s i row := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := sel.target
          exact hs
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · refine TcpLayerTopCloseArriveClosingArms.close_arrival_quiet now b hRelPlus.toRel sel
            (.inl hcl) hquiet
            (closeGoStep_of_inputs_live closeGoInputs)
            (fun hu L nm inc hm =>
              TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live
                (mem := mem) (laws := laws) now row L nm inc (.inl hcl) hu hm)
            (fun L nm inc hm =>
              have four : HasFourTuple
                  ({ row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now } :
                    conn.Conn Bf Rn).state := by
                show HasFourTuple row.state; rw [hcl]; trivial
              ⟨hm.settings_reads.2.1, hm.settings_reads.2.2,
                ((rowReads L nm
                  { row with now := TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now }
                  inc four hm).challenge_sync four).2 config.receive_bytes key⟩)
            (fun hla => absurd (hcl.symm.trans hla) (by intro h0; cases h0))
        · have hdue := Classical.not_not.mp hquiet
          exact closing_due_arrive_plus total closeGoInputs now b hRelPlus sel (.inl hcl)
            ⟨hdue.1, hdue.2⟩
            (fun _ _ _ => tickSound now hRelPlus hslot)
            (fun _ reads rowsP _ hlast hheld hndue =>
              noUnansweredEce now hRelPlus.toRel reads rowsP hslot hlast hheld hndue)
            (fun _ => deferredPlus)
            (fun hdef hr2 hfull proto dg net bytes decoded seg hb hdg hdec hseg hnrst =>
              closingDueDeferredControl now b hRelPlus.toRel i row hasFin sel hcl hdef hr2 hfull
                proto dg net bytes decoded seg hb hdg hdec hseg hnrst)
      last_ack := fun i row hasFin sel hla => by
        have hslot : SlotSome mem s i row := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := sel.target
          exact hs
        by_cases hquiet : ¬ (row.timers.wake ≤ TcpLayerTopCloseArriveClosingLastAck.arrivalClock s now ∧
            row.timers.wake < seq.FAR)
        · exact lastAck_arrival_quiet_of_rowReads_live rowReads closeGoInputs
            now b hRelPlus.toRel sel hla hquiet
        · have hdue := Classical.not_not.mp hquiet
          exact lastAck_due_arrive_plus total closeGoInputs now b hRelPlus sel hla
            ⟨hdue.1, hdue.2⟩
            (fun _ _ _ => tickSound now hRelPlus hslot)
      peer_fin := fun i row sel hopen => by
        have hslot : SlotSome mem s i row := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := sel.target
          exact hs
        exact peerFin_arrival_plus_of_residuals total (peerFinGoInputsResidual_of_leaf peerFinLeaf)
          peerFinDeferredControl now b hRelPlus sel hopen
          (fun _ _ _ => tickSound now hRelPlus hslot)
          (fun _ reads rowsP _ hlast hheld hndue =>
            noUnansweredEce now hRelPlus.toRel reads rowsP hslot hlast hheld hndue)
          (fun _ => deferredPlus) }

end CloseDuePlusWire

/-! ## Section 3: Matched-Connection Arrival Leaves (`ArriveMatchedLeaves` & `ArriveMatchedRecords`) -/

section MatchedArriveLeaves

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Every `Takes.arrive` step on `Tcp` returns `Arrival.Done`: neither `Arrival.Held`
nor `Arrival.Up` is ever emitted by `arrive`. -/
theorem arrive_returns_done
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {b : Bl}
    {a : fictionet_core.layer.Arrival
      (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))}
    (ha : (tcpTakes mem).arrive s now b = ok (a, s')) :
    a = .Done := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now b = ok (a, s') at ha
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    at ha
  cases b with
  | ProbeDue p pn =>
    obtain ⟨⟨_, s1⟩, _, hres⟩ := bind_ok_inv ha
    exact (Prod.mk.inj (ok_inj hres)).1.symm
  | Upward u =>
    cases u with
    | Error _ e =>
      obtain ⟨⟨_, s1⟩, _, hrest⟩ := bind_ok_inv ha
      obtain ⟨s2, _, hres⟩ := bind_ok_inv hrest
      exact (Prod.mk.inj (ok_inj hres)).1.symm
    | Transport _ d =>
      obtain ⟨b6, _, hrest1⟩ := bind_ok_inv ha
      obtain ⟨net?, _, hrest2⟩ := bind_ok_inv hrest1
      cases net? with
      | none =>
        obtain ⟨⟨_, s1⟩, _, hres⟩ := bind_ok_inv hrest2
        exact (Prod.mk.inj (ok_inj hres)).1.symm
      | some net1 =>
        cases hlink : d.link with
        | Unicast =>
          cases hdb : d.directed_broadcast with
          | false =>
            simp [hlink, hdb] at hrest2
            obtain ⟨sy, _, hrest4⟩ := bind_ok_inv hrest2
            obtain ⟨b2, _, hrest5⟩ := bind_ok_inv hrest4
            cases b2 with
            | true =>
              simp only [↓reduceIte] at hrest5
              obtain ⟨sl, _, hrest6⟩ := bind_ok_inv hrest5
              obtain ⟨⟨_, s1⟩, _, hres⟩ := bind_ok_inv hrest6
              exact (Prod.mk.inj (ok_inj hres)).1.symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hrest5
              obtain ⟨sl, _, hrest6⟩ := bind_ok_inv hrest5
              obtain ⟨⟨_, s1⟩, _, hres⟩ := bind_ok_inv hrest6
              exact (Prod.mk.inj (ok_inj hres)).1.symm
          | true =>
            simp [hlink, hdb] at hrest2
            obtain ⟨⟨_, s1⟩, _, hres⟩ := bind_ok_inv hrest2
            exact (Prod.mk.inj (ok_inj hres)).1.symm
        | Multicast =>
          simp [hlink] at hrest2
          obtain ⟨⟨_, s1⟩, _, hres⟩ := bind_ok_inv hrest2
          exact (Prod.mk.inj (ok_inj hres)).1.symm
        | Broadcast =>
          simp [hlink] at hrest2
          obtain ⟨⟨_, s1⟩, _, hres⟩ := bind_ok_inv hrest2
          exact (Prod.mk.inj (ok_inj hres)).1.symm

/-- Lift any `ArriveObl` (on `TcpTopRel`) to `ArriveOblPlus` (on `TcpTopInvPlus`) from
records preservation at that `(now, b)`, discharging `Arrival.Held` and `Arrival.Up`
vacuously via `arrive_returns_done`. -/
theorem arriveOblPlus_of_arriveObl
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (hObl : ArriveObl mem laws config key s l h now b)
    (hRec : ∀ {s' : Tcp M Bf Rn Rw Ow} {es : List (CallsEv Msg)} {h' : List LayerEv} {a},
      (tcpTakes mem).arrive s now b = ok (a, s') →
      TcpTopRel mem laws config key s' (l ++ es) h' →
      TcpTopInvPlus mem laws config key s' (l ++ es) h') :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨a, s', ha, hh, hdisj⟩ := hObl
  have hdone : a = .Done := arrive_returns_done ha
  rcases hdisj with ⟨es, hr, hat, hon, _, _⟩ | ⟨ha', howes, hctrl, es, hr, hat, hon⟩
  · exact ⟨a, s', ha, hh, Or.inl ⟨es, hRec ha hr, hat, hon,
      (fun hheld => by rw [hdone] at hheld; cases hheld),
      (fun _ hup => by rw [hdone] at hup; cases hup)⟩⟩
  · exact ⟨a, s', ha, hh, Or.inr ⟨ha', howes, hctrl, es, hRec ha hr, hat, hon⟩⟩

/-- The strictly minimal 7 matched-connection / ICMP / unicast-decode-error `ArriveOblPlus`
leaves remaining after `TcpLayerTopRowsInvPlusArrive` discharges `ProbeDue`, group decoded,
group decode-error, ignored SYN, closed-port stateless reset, and `LISTEN` non-SYN / RST /
ACK / full-queue / zero-MSS arrivals unconditionally on `TcpTopInvPlus`. -/
structure ArriveMatchedLeaves (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  icmp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)),
    TcpTopInvPlus mem laws config key s l h →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Error p e))
  discardedUnicast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
    TcpTopInvPlus mem laws config key s l h →
    (∀ event ∈ toHostLog l, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key).clock l now) →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
    input.bytes = tcpOcts bytes.val →
    input.ip.localAddress = tcpToAddr dst →
    (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
      some (netSwap (netOf net))) →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
    Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
       else Tcp.take mem s net bytes sy now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))
  listenSynUsable : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .Listen →
    (Flags.ofNat decoded.fields.flags.val).rst = false →
    (Flags.ofNat decoded.fields.flags.val).ack = false →
    (Flags.ofNat decoded.fields.flags.val).syn = true →
    ListenSynMssUsable row decoded →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))
  synSent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))
  synReceived : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))
  openData : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → IsOpenDataState row.state →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))
  closing : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → IsClosingState row.state →
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg))

/-- Route ANY arrival `b : Bl` over `TcpTopInvPlus` through `TcpLayerTopRowsInvPlusArrive`,
discharging `ProbeDue`, group decoded/decode-error, ignored SYN, closed-port stateless RST,
`LISTEN` non-SYN / RST / ACK / full-queue / zero-MSS, and `listenerTimestamp` unconditionally
and leaving only `ArriveMatchedLeaves`. -/
theorem arriveOblPlus_of_matched_leaves
    (prepareTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (leaves : ArriveMatchedLeaves mem laws config key)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (H : TcpTopInvPlus mem laws config key s l h) :
    ArriveOblPlus mem laws config key s l h now b := by
  cases b with
  | ProbeDue p pn => exact arrive_probe_due_plus now p pn H
  | Upward up =>
    cases up with
    | Error p e => exact leaves.icmp now p e H
    | Transport proto dg =>
      refine arrive_transport_of_decoded_plus now proto dg H
        (fun src dst net bytes sy ce input decErr =>
          leaves.discardedUnicast now proto dg src dst net bytes sy ce input decErr H)
        (fun src dst net bytes d addresses network datagram decode unicast => ?_)
      exact arrive_transport_decoded_plus now proto dg src dst net bytes d H
        addresses network datagram decode unicast
        (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
          mem now H.toRel pos (prepareTotalPlus now H))
        (listenerTimestamp_of_rowMatchesInc H.toRel)
        (leaves.listenSynUsable now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (leaves.synSent now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (leaves.synReceived now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (leaves.openData now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)
        (leaves.closing now proto dg src dst net bytes d · · · H addresses network datagram decode unicast)

/-- Records preservation restricted strictly to the 7 matched-connection / ICMP /
unicast-decode-error leaves (zero assumption on `ProbeDue`, group decoded/decode-error,
ignored SYN, closed port, or `LISTEN` non-SYN/RST/ACK/zero-MSS arrivals). -/
structure ArriveMatchedRecords (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  icmp : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {p : U8} {e : fictionet_interface_datagrams.Errored (Slice U8)} {a},
    TcpTopInvPlus mem laws config key s l h →
    (tcpTakes mem).arrive s now (.Upward (.Error p e)) = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpTopInvPlus mem laws config key s' (l ++ es) h'
  discardedUnicast : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decErr : fictionet_proto_tcp.segment.DecodeError} {a},
    TcpTopInvPlus mem laws config key s l h →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpTopInvPlus mem laws config key s' (l ++ es) h'
  listenSynUsable : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {decoded : fictionet_proto_tcp.segment.Decoded} {slot : Usize} {row : conn.Conn Bf Rn} {a},
    TcpTopInvPlus mem laws config key s l h →
    SlotSome mem s slot row → row.state = .Listen →
    (Flags.ofNat decoded.fields.flags.val).rst = false →
    (Flags.ofNat decoded.fields.flags.val).ack = false →
    (Flags.ofNat decoded.fields.flags.val).syn = true →
    ListenSynMssUsable row decoded →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpTopInvPlus mem laws config key s' (l ++ es) h'
  synSent : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {slot : Usize} {row : conn.Conn Bf Rn} {a},
    TcpTopInvPlus mem laws config key s l h →
    SlotSome mem s slot row → row.state = .SynSent →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpTopInvPlus mem laws config key s' (l ++ es) h'
  synReceived : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {slot : Usize} {row : conn.Conn Bf Rn} {a},
    TcpTopInvPlus mem laws config key s l h →
    SlotSome mem s slot row → row.state = .SynReceived →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpTopInvPlus mem laws config key s' (l ++ es) h'
  openData : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {slot : Usize} {row : conn.Conn Bf Rn} {a},
    TcpTopInvPlus mem laws config key s l h →
    SlotSome mem s slot row → IsOpenDataState row.state →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpTopInvPlus mem laws config key s' (l ++ es) h'
  closing : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h h' : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {slot : Usize} {row : conn.Conn Bf Rn} {a},
    TcpTopInvPlus mem laws config key s l h →
    SlotSome mem s slot row → IsClosingState row.state →
    (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (a, s') →
    TcpTopRel mem laws config key s' (l ++ es) h' →
    TcpTopInvPlus mem laws config key s' (l ++ es) h'

/-- Build `ArriveMatchedLeaves` from the Phase-1/2/3 `ArriveObl` producers and
`ArriveMatchedRecords`. -/
theorem arriveMatchedLeaves_of_producers
    (phase1Plus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key s l h →
      IsPhase1Arrival mem s b →
      ArriveObl mem laws config key s l h now b)
    (dataArrivePlus : TcpLayerTopDataArriveQuietInputs.DataArrivePlus mem laws config key)
    (closeInputsPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem laws config key s l h now b)
    (matchedRec : ArriveMatchedRecords mem laws config key) :
    ArriveMatchedLeaves mem laws config key := by
  have hOblAll : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      ArriveObl mem laws config key s l h now b := by
    intro s l h now b H
    by_cases h2 : IsPhase2Arrival mem s b
    · exact dataArrivePlus now b H h2
    · by_cases h3 : IsPhase3Arrival mem s b
      · exact TcpLayerTopCloseArrivalRoute.arrive_phase_three now b H.toRel h3
          (closeInputsPlus now b H h3)
      · exact phase1Plus now b H ⟨h2, h3⟩
  exact
    { icmp := fun now p e H =>
        arriveOblPlus_of_arriveObl (hOblAll now _ H) (fun ha hr => matchedRec.icmp H ha hr)
      discardedUnicast := fun now proto dg _ _ _ _ _ _ _ _ H _ hdec _ _ _ _ _ _ =>
        arriveOblPlus_of_arriveObl (hOblAll now _ H)
          (fun ha hr => matchedRec.discardedUnicast H hdec ha hr)
      listenSynUsable := fun now proto dg _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ hslot hst hrst hack hsyn hms =>
        arriveOblPlus_of_arriveObl (hOblAll now _ H)
          (fun ha hr => matchedRec.listenSynUsable H hslot hst hrst hack hsyn hms ha hr)
      synSent := fun now proto dg _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ hslot hst =>
        arriveOblPlus_of_arriveObl (hOblAll now _ H)
          (fun ha hr => matchedRec.synSent H hslot hst ha hr)
      synReceived := fun now proto dg _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ hslot hst =>
        arriveOblPlus_of_arriveObl (hOblAll now _ H)
          (fun ha hr => matchedRec.synReceived H hslot hst ha hr)
      openData := fun now proto dg _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ hslot hst =>
        arriveOblPlus_of_arriveObl (hOblAll now _ H)
          (fun ha hr => matchedRec.openData H hslot hst ha hr)
      closing := fun now proto dg _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ hslot hst =>
        arriveOblPlus_of_arriveObl (hOblAll now _ H)
          (fun ha hr => matchedRec.closing H hslot hst ha hr) }

/-- Direct `MeetsRfc` composition over `WithHostLinkMtuZero (TcpTopInvPlus ...)` from ONLY
`ArriveMatchedLeaves` and `Phase4TimersPlusHz` — requiring **ZERO `RecordsPreserved`**! -/
theorem tcp_meets_rfc_plus_of_matched_arrive_leaves
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (arriveLeaves : ArriveMatchedLeaves mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (p4Hz : Phase4TimersPlusHz mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have hprepTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now H
    obtain ⟨o, s', _, run, _⟩ := p4Hz.prepare_step now H
    exact ⟨o, s', run⟩
  obtain ⟨hInitPair, hMeets⟩ :=
    meetsRfc_pair_hostLinkMtuZero mem config arenas key s₀ start
      (TcpTopInvPlus mem laws config key)
      (tcp_new_inv_plus hBuf hRuns hRows hOwed config arenas key s₀ start)
      (fun hRel _ => hRel.toRel.kept)
      (fun {s l h} now b hRel _ => by
        obtain ⟨a, s', ha, hh, ⟨es, hr, hat, hon, hhe, hrf⟩ | h2⟩ :=
          arriveOblPlus_of_matched_leaves hprepTotalPlus arriveLeaves now b hRel
        · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
        · exact ⟨a, s', ha, hh, Or.inr h2⟩)
      (fun now q hRel _ => by
        rcases q with ⟨c, data, out⟩
        cases c with
        | OpenActive row la lp ra rp =>
          exact TcpLayerTopRowsInvPlusHost.call_open_active_plus now row la lp ra rp data out hRel
        | OpenPassive row lp bound =>
          exact TcpLayerTopRowsInvPlusHost.call_open_passive_plus now row lp bound data out hRel
        | Send nm urgent =>
          exact TcpLayerTopDataSend.call_send_plus now nm urgent data out hRel
        | Receive nm =>
          exact TcpLayerTopDataRecv.call_receive_plus now nm data out hRel
        | Close nm =>
          exact TcpLayerTopCloseCall.call_close_plus now nm data out hRel
        | Abort nm =>
          exact TcpLayerTopCloseAbort.call_abort_plus now nm data out hRel
        | Status nm =>
          exact TcpLayerTopRowsInvPlusHost.call_status_plus now nm data out hRel
        | Set nm setting =>
          exact TcpLayerTopRowsInvPlusHost.call_set_plus now nm setting data out hRel)
      (fun now hRel _ => TcpLayerTopRowsInvPlusHost.pull_step_plus now hRel)
      (fun now hRel _ => p4Hz.prepare_step now hRel)
      (fun hRel _ => p4Hz.unblocked_step hRel)
      (fun hRel _ => p4Hz.wake_step hRel)
      p4Hz.progress_step
  exact ⟨WithHostLinkMtuZero (TcpTopInvPlus mem laws config key), hInitPair, hMeets⟩

end MatchedArriveLeaves

/-! ## Section 4: Canonical Discharged Top Theorem (`tcp_meets_rfc_discharged`) -/

section CanonicalTopTheorem

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Canonical discharged top theorem (`tcp_meets_rfc_discharged`):**
proves `∃ Rel, Rel s₀ [] [] ∧ MeetsRfc ... Rel` directly over
`WithHostLinkMtuZero (TcpTopInvPlus mem laws config key)` by composing all four landed
Phase-1/2/3/4 `TcpTopInvPlus` producers together with `ArriveMatchedRecords`:
- **Phase 1:** `arrive_phase_one_plus` (`icmpArrive`, `handshakeTransport`, `facts`,
  `crossingExtra`, `synRecvUnsentFresh`, and `synRecvDueTwStay` deleted);
- **Phase 2:** `dataArrive_plus_of_due_and_leaf` (`dataQuietGoInputs` reduced to
  `DataQuietGoLeafResidual`);
- **Phase 3:** `closeInputs_plus_of_duePlus` (`twRowFacts`, `peerFinDue`, `LAST-ACK`
  `deferredControl`, and `lastAckFinAckedLog` deleted; `peerFinGoInputs` reduced to
  `PeerFinGoLeafResidual`);
- **Phase 4:** `phaseFourTimersPlusHz_of_minimal` (`timerRowUnsent`, `hostLinkMtuZero`,
  `timerRowUnsentCond`, and `timerHeldFuture` deleted; `timerTickRecordInputs`,
  `timerTickDeferredReceipt`, `timerIdleRestart`, `timerOfferRowResidual`, and
  `timerRowEmitResidual` reduced to their minimal `RowsInvPlus` residuals);
- **Carrier:** all 12 non-`arrive` and all non-matched `arrive` `RecordsPreserved` obligations
  deleted, leaving only `ArriveMatchedRecords` (7 matched-connection / ICMP / unicast-decode-error
  leaves). -/
theorem tcp_meets_rfc_discharged
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    -- Shared legacy `TcpTopRel` callbacks (`PrepareTotal` & quiet-arrival `RowReads`):
    (prepareTotal : TcpLayerTopCloseArrivalInputs.PrepareTotal mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      RowReads row inc)
    -- Phase 1 (`SYN-SENT` & `SYN-RECEIVED` leaves; `icmpArrive`, `handshakeTransport`, `facts`,
    -- `crossingExtra`, `synRecvUnsentFresh`, and `synRecvDueTwStay` deleted):
    (synSentFirstNoFast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (slot : Usize) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s slot row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
      (cs (slotRecordId slot row)).getLast? = some inc →
      ((ourSyns inc.proto).filter (·.isInitialSyn)).length ≤ 1 →
      row.congestion.recovery ≠ .Fast)
    (synSentUnsent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem s slot row → row.state = .SynSent →
        row.send.max.val ≤ row.send.iss.val →
        ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now (.Upward (.Transport proto dg)))
    (pathRoom : TcpLayerTopHandshakeSynSentProcess.PathRoomOk mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk)
    (savedTwRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (cs : Nat → List (Inc Msg)) (slot : Usize) (row : conn.Conn Bf Rn)
      (sv : conn.Incarnation) (pre : List (Inc Msg)) (prev inc : Inc Msg),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s slot row → row.state = .SynReceived →
      row.reopen.from_tw = true → row.reopen.saved = some sv →
      cs (slotRecordId slot row) = pre ++ [prev, inc] →
      TcpLayerTopHandshakeSynRecvDuePlus.SavedTwRecords sv prev row.now.val)
    (synRecvUnsentDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key
        s l h now (fun row => row.send.max.val ≤ row.send.iss.val ∧
          (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR)))
    (synRecvDueTwNoRoom : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      after.owed_len ≠ Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view after.owed) →
      (∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
        TcpLayerTopCloseArriveSpec.canReopenTw current seg = true ∧
        TcpLayerTopCloseArriveReopen.reopenSendRoom current decoded seg = 0) →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h (effNow s now) b)
    (synRecvDueTwTakenEmptyQueue : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) {slot : Usize} {current : conn.Conn Bf Rn}
      {hasFin : Bool} {b : Bl},
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      (after.owed_len.val = 0 ∨
        ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem after b slot decoded seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = true) →
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h →
      TargetsRow mem after b slot current hasFin →
      current.state = .TimeWait →
      TcpLayerTopCloseSpec.isTimeWaitDue current (effNow s now) = false →
      current.incarnation.timers.retransmit = seq.FAR →
      current.user_timeout_at = seq.FAR →
      TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key
        after l' h (effNow s now) b)
    (synRecvDueAwaitedTaken : ∀ {s after : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key after l' h →
      after.clock = effNow s now →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
        (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
        (sy : Syns) (slot : Usize) (current : conn.Conn Bf Rn),
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        (dg.directed_broadcast ||
          (match dg.link with | .Unicast => false | _ => true) ||
          (netSwap (netOf net)).localGroup) = false →
        syns_of dg = ok sy →
        syn_ignored decoded.fields.flags sy net = ok false →
        Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
          ok (some slot) →
        SlotSome mem after slot current → current.state = .SynReceived →
        current.incarnation.send_cold.crossing = .Awaited →
        TcpLayerTopHandshakeSynRecvDue.TakenArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key
          after l' h (effNow s now) (.Upward (.Transport proto dg)))
<<<<<<< HEAD
=======
    (generalKeepsAwaited : TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
>>>>>>> rebuild/claude-tcp-16-close-go
    (crossingInputs : TcpLayerTopHandshakeSynRecvCrossingStep.SynRecvCrossingStepInputs)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs)
    -- Phase 2 (`DataQuietGoInputs` reduced to `DataQuietGoLeafResidual`):
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (dataQuietLeaf : DataQuietGoLeafResidual)
    -- Phase 3 (`twRowFacts`, `peerFinDue`, & `LAST-ACK` `deferredControl` deleted;
    -- `peerFinGoInputs` reduced to `PeerFinGoLeafResidual`):
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinLeaf : PeerFinGoLeafResidual)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (effNow s now) →
        s.owed_len = Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    -- Phase 4 (`timerRowUnsent`, `hostLinkMtuZero`, `timerRowUnsentCond`, & `timerHeldFuture` deleted):
    (tickResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TickRecordPlusResidual (mem := mem) ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row (effNow s now))
    (r2Guarded : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoShape.RtoR2Hit row (effNow s now) →
      HasFourTuple row.state ∧ row.send.una.val < row.send.max.val)
    (tickDeferredUnheld : SelectedTickReceiptPlus (mem := mem) ⟨hBuf, hRuns, hRows, hOwed⟩
      config key TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (tickDeferredHeldExpiry : SelectedTickReceiptPlus (mem := mem) ⟨hBuf, hRuns, hRows, hOwed⟩
      config key (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now))
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg} (now : U64),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row (effNow s now) →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now) →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (offerGap : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowResidual.OfferRowGap row ((cs (slotRecordId i row)).getLast?)
        (effNow s now))
    (seatNoHandoff : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max = row.send.iss → row.retrans.first_handoff = .None)
    (rowEmitMinimal : RowEmitMinimalPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    -- Carrier preservation restricted strictly to the 7 matched-connection / ICMP /
    -- unicast-decode-error `arrive` leaves (all 12 non-`arrive` and all non-matched `arrive`
    -- transitions discharged unconditionally):
    (matchedArriveRecords : ArriveMatchedRecords mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have hNoUnansClk : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc := by
    intro s cs l h i row inc rel reads rowsP slot hlast hheld hndue
    have heff : effNow s s.clock = s.clock := by
      unfold effNow; simp
    exact noUnansweredEce s.clock rel reads rowsP slot hlast
      (by simpa only [heff] using hheld) (by simpa only [heff] using hndue)
  have hTickDefPlus : TickDeferredReceiptPlus (mem := mem) laws config key :=
    { unheld := tickDeferredUnheld
      heldFuture := heldFuturePlus_of_noUnansweredEce hNoUnansClk
      heldExpiry := tickDeferredHeldExpiry }
  have hp4Hz : Phase4TimersPlusHz mem laws config key :=
    phaseFourTimersPlusHz_of_minimal
      (by intro _ _ _ _ now _ _ H _ _ slot; exact tickResidual now H slot)
      hTickDefPlus
      (idleRestartReceiptPlus_of_residual idleResidual)
      (by
        intro _ _ _ now _ _ H slot
        obtain ⟨cs, reads, rowsP, _, _⟩ := H.witness
        exact offerRowPlusResidual_of_gap rowsP.1 slot
          (offerGap now H reads rowsP.1 slot)
          (seatNoHandoff H slot))
      rowEmitMinimal
  have hprepTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now H
    obtain ⟨o, s', _, run, _⟩ := hp4Hz.prepare_step now H
    exact ⟨o, s', run⟩
  have htickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row (effNow s now) := by
    intro _ _ _ _ now _ _ H slot
    exact tickRecordSoundResidual_of_plus (tickResidual now H slot) (r2Guarded now H slot)
  have hPhase1 : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      IsPhase1Arrival mem s b → ArriveObl mem laws config key s l h now b :=
    arrive_phase_one_plus prepareTotal hprepTotalPlus rowReads htickSound synSentFirstNoFast
      synSentUnsent pathRoom react savedTwRecords synRecvUnsentDue synRecvDueTwNoRoom
      synRecvDueTwTakenEmptyQueue synRecvDueAwaitedTaken
<<<<<<< HEAD
      crossingInputs synRecvGoInputs
=======
      generalKeepsAwaited crossingInputs synRecvGoInputs
>>>>>>> rebuild/claude-tcp-16-close-go
  have hPhase2 : TcpLayerTopDataArriveQuietInputs.DataArrivePlus mem laws config key :=
    dataArrive_plus_of_due_and_leaf dataDuePlus dataQuietLeaf
  have hPhase3 : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem laws config key s l h now b :=
    closeInputs_plus_of_duePlus prepareTotal rowReads closeGoInputs peerFinLeaf
      htickSound noUnansweredEce (tickDeferredPlusReceipt_of_prepare hTickDefPlus)
      closingDueDeferredControl peerFinDeferredControl
  exact tcp_meets_rfc_plus_of_matched_arrive_leaves mem hBuf hRuns hRows hOwed
    config arenas key s₀ start
    (arriveMatchedLeaves_of_producers hPhase1 hPhase2 hPhase3 matchedArriveRecords)
    hp4Hz

end CanonicalTopTheorem

#print axioms listenerTimestamp_of_rowMatchesInc
#print axioms twRowFacts_of_tcpTopInvPlus
#print axioms closeGoStep_of_inputs_live
#print axioms tickRecordSoundResidual_of_plus
#print axioms lastAck_arrival_quiet_of_rowReads_live
#print axioms connected_synSent_plus_joined
#print axioms connected_synRecv_crossing_plus_joined
#print axioms arrive_phase_one_plus
#print axioms rowEmitPlusResidual_of_minimal
#print axioms timer_row_unsent_plus_of_minimal
#print axioms phase_four_timers_plus_hz
#print axioms prepareStepPlusHz_of_minimal
#print axioms phaseFourTimersPlusHz_of_minimal
#print axioms tickDeferredPlusReceipt_of_prepare
#print axioms closeInputs_plus_of_duePlus
#print axioms arrive_returns_done
#print axioms arriveOblPlus_of_arriveObl
#print axioms arriveOblPlus_of_matched_leaves
#print axioms arriveMatchedLeaves_of_producers
#print axioms tcp_meets_rfc_plus_of_matched_arrive_leaves
#print axioms tcp_meets_rfc_discharged

end TcpLayerTopAssemblyDischarges
