import TcpLayer.Lemmas.Close.Call.Records.CallClose
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Inputs
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.DuePlus.LastRecordsCloseOpenRtoBackoff
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Records.ArriveIcmpPlus
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvGoStepSynDischarge
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Inputs
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Selected
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Quiet
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.GoNoPendingSynRecv
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.SynRecvGoStepOf
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.GeneralKeepsAwaited
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckReactOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckRttOff
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.ConnectedSynSentPlus
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenDataPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.RecordsPreservedArriveOfLeaves
import TcpLayer.Lemmas.RowsInvPlus.Close.ArriveResetRecordsStep
import TcpLayer.Lemmas.RowsInvPlus.Host.PullUp
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Plus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.IdleRestart.RestartAfterIdleTotalLocal
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Inputs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Rows
import TcpLayer.Lemmas.RowsInvPlus.Prepare.PrepareRecords
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.TimerResetColdFallbackPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.RowUnsent.Cond.SentCorePreservedUnsentAfterSent
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Step.Close.Abort.Records.CallAbortPlus
import TcpLayer.Step.Close.Call.Records.CallClosePlus
import TcpLayer.Step.Data.Recv.CallReceivePlus
import TcpLayer.Step.Data.Send.CallSendPlus
import TcpLayer.Step.Handshake.ArrivalRoute
import TcpLayer.Step.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvProcArmTakenPlusOfGo
import TcpLayer.Step.Handshake.SynRecv.DuePlus.Unsent.Arrive.ArriveSynRecvUnsentCalmOwedPlus
import TcpLayer.Step.Handshake.SynRecv.ProcGo.SynRecvProcArmOfGo
import TcpLayer.Step.Handshake.SynSent.Est.Text.ProcRow.SynAckTextArriveOk
import TcpLayer.Step.OpenGo.RowRecords.OpenGoRowRecords
import TcpLayer.Step.RowsInvPlus.Arrive.ArriveListenResetFullRecords
import TcpLayer.Step.RowsInvPlus.Arrive.Closing.LastAckDueArrivePlus
import TcpLayer.Step.RowsInvPlus.Arrive.Matched
import TcpLayer.Step.RowsInvPlus.Arrive.SynRecvJoin
import TcpLayer.Step.RowsInvPlus.Arrive.SynSent.ArriveSynSentPlus
import TcpLayer.Step.RowsInvPlus.ConnRstRowsInvPlusAfter
import TcpLayer.Step.RowsInvPlus.PreparePhase4
import TcpLayer.Step.RowsInvPlus.Host.Active
import TcpLayer.Step.RowsInvPlus.Host.Passive
import TcpLayer.Step.RowsInvPlus.Host.Set
import TcpLayer.Step.RowsInvPlus.Host.Status
import TcpLayer.Step.Timers.RowUnsent.Cond.ChangedDueUnsentOfEmit
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal
import TcpLayer.Top.Phases.PhaseFourTimers
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Lemmas.Cookie.Tag
import LayerDeferred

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
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv RowsInvPlus TcpTopInvPlus
  ArriveOblPlus tcp_new_inv_plus)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersSendEndpoint (endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitSentTag emitCallsEvs
  prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil emit_ports_from_pair
  rowMatchesInc_after_emit)
open TcpLayerTopTimersRowEmitResidual (rowEmitStep_of_minimal)
open TcpLayerTopTimersRowUnsentCond (rowMatchesInc_unsent_of_emit
  changedRows_unsent_of_emit changedNotBefore_unsent_of_emit changedDue_unsent_of_emit
  recordsInv_after_unsent)
open TcpLayerTopRowsInvPlusPrepare (TimerProgressPlus PrepareStepPlus Phase4TimersPlus
  phase_four_timers_plus RowEmitPlusResidual RowEmitPlusStepResidual
  TickDeferredReceiptPlus SelectedTickReceiptPlus IdleRestartReceiptPlus
  DueOfferReceiptPlus unblocked_step_plus prepare_owed_reset_step_plus
  prepare_records_of_offers_at_prior_plus offer_row_records_at_prior_plus
  dueOfferPlus_of_plus_inputs timerResetColdFallback_plus timer_row_emit_plus
  timerRowDeferred_plus prepare_none_continuations_plus sent_preserves_path_and_cmss
  progress_step_of_prepare_step_plus idleRestartReceiptPlus
  heldFuturePlus offerRowPlusInputs_of_residual)
open TcpLayerTopRowsInvPlusArrive (arrive_probe_due_plus arrive_transport_of_decoded_plus
  arrive_transport_decoded_plus)
open TcpLayerTopHandshakeArriveBase (netSwap netOf decodeErrorOf)
open TcpLayerTopHandshakeArriveListenSyn (ListenSynMssUsable)
open TcpLayerTopAssembly
open TcpLayerTopPhases
open TcpLayerTopCloseArriveDuePlus (TickDeferredPlusReceipt)
open TcpLayerTopRowsInvPlusArriveClosing (closing_due_arrive_plus lastAck_due_arrive_plus)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey}

section SharedHelpers

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Direct export of `TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs`. -/
theorem closeGoStep_of_inputs_live [noCookie : NoCookieKey cookieKey] :
    (TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs cookieKey) →
      (TcpLayerTopCloseArriveClosingGo.CloseGoStep cookieKey) :=
  TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs

end SharedHelpers

section Phase1Plus

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Phase 1 `TcpTopInvPlus` Composition (`SynSentPlusJoin` & `SynRecvDuePlus`) -/

/-- Full `TcpTopInvPlus` `SYN-SENT` Phase-1 continuation powered by
`TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus`,
`TcpLayerTopHandshakeSynSentEstReact.synAckReactOk`, and
`TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk` with `synSentFactsOk_of_records`
(eliminating `synSentFirstNoFast`, `facts`, `crossingExtra`, `react`, `synw`, `procRow`, and
`urgProcRow`). -/
theorem connected_synSent_plus_joined [noCookie : NoCookieKey cookieKey]
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (prepareTotalPlus : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key cookieKey s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus (mem := mem) laws config key cookieKey
      TcpLayerTopTimersTickRtoOk.TickDeferredDue) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key cookieKey s l h now
      .SynSent :=
  TcpLayerTopHandshakeSynSentPlusJoin.connected_synSent_plus now H prepareTotalPlus unheld
    (fun _ _ _ hR hRowsPlus hslot _ =>
      TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now H.toRel hR hRowsPlus
        hslot)
    TcpLayerTopHandshakeSynSentProcess.pathRoomOk_of_plus
    (TcpLayerTopHandshakeSynSentEstReact.synAckReactOk (cookieKey := cookieKey))
    (TcpLayerTopHandshakeSynSentEstTextProcRow.synAckTextArriveOk
      (TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records (cookieKey := cookieKey))
      (TcpLayerTopHandshakeSynSentEstReact.synAckReactOk (cookieKey := cookieKey)))

/-- Records-aware `SYN-RECEIVED` Phase-1 continuation wiring
`TcpLayerTopHandshakeSynRecvDuePlus.{synRecv_due_arrive_plus, synRecv_unsent_route_plus,
synRecvProcArmTakenPlus_of_go}`,
`TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited`, and
`TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm` directly into
`TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing`, eliminating `rowReads`,
`plusRecords`, `generalKeepsAwaited`, `crossingInputs`, `synRecvUnsentFresh`,
and due-tick `hco`/`hnc`/`hchallenge`. -/
theorem connected_synRecv_crossing_plus_joined [noCookie : NoCookieKey cookieKey]
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (prepareTotalPlus : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key cookieKey s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey)
    (synRecvUnsentDue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key cookieKey s l h
      now (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))) ∧
        (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val))) :
    TcpLayerTopHandshakeArrivalRoute.ConnectedHandshakeArrival mem laws config key cookieKey s l h now
      .SynReceived := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have rel := H.toRel
  have hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotalPlus now H)
  have hgo : (TcpLayerTopHandshakeSynRecvProcGo.SynRecvGoStep none) :=
    TcpLayerTopHandshakeSynRecvGoStep.synRecvGoStep_of
      TcpLayerTopHandshakeSynRecvDuePlus.synRecvGoStepSyn_discharge
  have hunsentDue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key none s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) := by
    intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state ⟨unsent, wake⟩
    by_cases retry : row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases held : row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))
      · obtain ⟨hold, noHandoff | future⟩ := held
        · exact TcpLayerTopHandshakeSynRecvDuePlus.arrive_synRecv_unsent_paced_plus H hprep
            prepareTotalPlus proto dg src dst net bytes decoded sy slot row addresses network
            datagram decode unicast syns ignore find selected state ⟨unsent, wake, retry, hold, noHandoff⟩
        · exact TcpLayerTopHandshakeSynRecvDuePlus.arrive_synRecv_unsent_held_future_plus H hprep
            prepareTotalPlus proto dg src dst net bytes decoded sy slot row addresses
            network datagram decode unicast syns ignore find selected state ⟨unsent, wake, retry, hold, future⟩
      · by_cases retryLimit : 3 ≤ row.retrans.retransmissions.val ∧
            row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val
        · exact synRecvUnsentDue proto dg src dst net bytes decoded sy slot row addresses network
            datagram decode unicast syns ignore find selected state ⟨unsent, wake, retry, held, retryLimit⟩
        · exact TcpLayerTopHandshakeSynRecvDuePlus.arrive_synRecv_unsent_deferred_waiting_plus
            H hprep prepareTotalPlus deferred proto dg src dst net bytes decoded sy slot row
            addresses network datagram decode unicast syns ignore find selected state
            ⟨unsent, wake, retry, held, retryLimit⟩
    · exact TcpLayerTopHandshakeSynRecvDuePlus.arrive_synRecv_unsent_calm_plus H hprep
        prepareTotalPlus proto dg src dst net bytes decoded sy slot row addresses network
        datagram decode unicast syns ignore find selected state ⟨unsent, wake, retry⟩
  have hdue : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key none s l h now
      (fun row => row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) :=
    TcpLayerTopHandshakeSynRecvDuePlus.synRecv_due_arrive_plus H hprep hunsentDue
      { tickInputs := fun _ _ _ hR hRowsPlus hslot _ _ =>
          TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now rel hR hRowsPlus
            hslot
        prepareAfter := fun H_after pos =>
          TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
            (effNow s now) H_after.toRel pos (prepareTotalPlus (effNow s now) H_after)
        hprocTaken := TcpLayerTopHandshakeSynRecvDuePlus.synRecvProcArmTakenPlus_of_go hgo }
  have hunsent : TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key none s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val) :=
    TcpLayerTopHandshakeSynRecvDuePlus.synRecv_unsent_route_plus H hprep hdue
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg =>
    exact hunsent proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state (Nat.le_of_not_gt sent)
  by_cases wake : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR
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
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  have sendMax : row.send.max.val ≤ row.send.iss.val + 1 := by
    obtain ⟨inc, last, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows selected four
    exact (hRowsPlus.reads selected last).synrecv_max state
  exact TcpLayerTopHandshakeSynRecvDispatch.synRecv_dispatch_crossing now proto dg src dst net bytes
    sy ce input decoded slot row rel cs hR hRowsPlus hNB hDue
    network decode syns ignore find selected state wake inputBytes
    sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses datagram ceRead
    ceEq below inputLocal returnRoute hprep sent sendMax
    (fun _ _ _ _ _ hm => hm.crossing_offers four)
    (fun hnotAw inc hgl _ initial =>
      (hRowsPlus.reads selected hgl).crossing_taken state initial hnotAw)
    (TcpLayerTopHandshakeSynRecvProcGo.synRecvProcArm_of_go hgo)
    (fun haw inc hgl _ hpassive =>
      (hRowsPlus.reads selected hgl).awaited_syns state hpassive haw)
    (fun _ => TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited)
    (fun _ => TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm)
    (fun _ _ hgl _ => hRowsPlus.reads selected hgl)
    (fun inc hgl hm =>
      ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
        ((hRowsPlus.reads selected hgl).challenge_sync four).2
          config.receive_bytes key⟩)

/-- Full Phase-1 arrival handler over `TcpTopInvPlus`, wiring
`TcpLayerTopHandshakeArrivalRoute.arrive_phase_one` (eliminating `icmpArrive` and
`handshakeTransport`), `listenerTimestamp_of_rowMatchesInc`, `connected_synSent_plus_joined`, and
`connected_synRecv_crossing_plus_joined`. -/
theorem arrive_phase_one_plus [noCookie : NoCookieKey cookieKey]
    (prepareTotalPlus : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key cookieKey s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus (mem := mem) laws config key cookieKey
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey)
    (synRecvUnsentDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey s l h →
      TcpLayerTopHandshakeSynRecvConnected.SynRecvRoute mem laws config key cookieKey s l h now
        (fun row => row.send.max.val ≤ row.send.iss.val ∧
          (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
          (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
          ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
            (row.retrans.first_handoff = .Deferred ∧
              ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row (effNow s now)))) ∧
          (3 ≤ row.retrans.retransmissions.val ∧
            row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val))) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      IsPhase1Arrival mem s b →
      ArriveObl mem laws config key cookieKey s l h now b :=
  fun now b H phase =>
    TcpLayerTopHandshakeArrivalRoute.arrive_phase_one now b H phase
      (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        now H.toRel pos (prepareTotalPlus now H))
      (listenerTimestamp_of_rowMatchesInc H.toRel)
      (connected_synSent_plus_joined now H prepareTotalPlus unheld)
      (connected_synRecv_crossing_plus_joined now H prepareTotalPlus
        deferred (synRecvUnsentDue now H))

end Phase1Plus

section Phase4Minimal

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unified `PrepareStepPlus` composer powered by `rowEmitPlusResidual_of_minimal` and
`timer_row_unsent_plus_of_minimal` (no `timerRowUnsentCond`, no
`RowEmitResidual`, no Phase-4 `RecordsPreserved`). -/
theorem prepareStepPlus_of_minimal [noCookie : NoCookieKey cookieKey]
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey) :
    PrepareStepPlus mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have dueOffer : DueOfferReceiptPlus mem laws config key none :=
    dueOfferPlus_of_plus_inputs tickDeferred
  let rowEmitPlus : RowEmitPlusResidual mem laws config key none := rowEmitPlusResidual_of_minimal
  intro s l h now H
  have rel := H.toRel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      prepare_owed_reset_step_plus now H hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, rest, hnone⟩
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
              simp only [TcpEffect.Tcp.offer_eq]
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
                offerRowPlusInputs_of_residual now0 plus0 slot0))
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ :=
        TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          timerResetColdFallback_plus now hd H hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow,
          trivial, onTime,
          timer_row_emit_plus rowEmitPlus now hd at_ H run hrow kept,
          timer_row_unsent_plus_of_minimal now hd at_ H run hrow kept,
          timerRowDeferred_plus now hd at_ H run hrow kept⟩
    · intro eq
      subst o
      exact prepare_none_continuations_plus now H run kept onTime

/-- Complete `Phase4TimersPlus` builder from minimal `RowsInvPlus` inputs. -/
theorem phaseFourTimersPlus_of_minimal [noCookie : NoCookieKey cookieKey]
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey) :
    Phase4TimersPlus mem laws config key cookieKey :=
  phase_four_timers_plus
    (prepareStepPlus_of_minimal tickDeferred idleRestart)

end Phase4Minimal

section MatchedArriveLeaves

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 3: Matched-Connection Arrival Leaves (`ArriveMatchedLeaves`) -/

/-- The strictly minimal 7 matched-connection / ICMP / unicast-decode-error `ArriveOblPlus`
leaves remaining after `TcpLayerTopRowsInvPlusArrive` discharges `ProbeDue`, group decoded,
group decode-error, ignored SYN, closed-port stateless reset, and `LISTEN` non-SYN / RST /
ACK / full-queue / zero-MSS arrivals unconditionally on `TcpTopInvPlus`. -/
structure ArriveMatchedLeaves (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop where
  icmp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)),
    TcpTopInvPlus mem laws config key cookieKey s l h →
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Error p e))
  discardedUnicast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
    TcpTopInvPlus mem laws config key cookieKey s l h →
    (∀ event ∈ toHostLog l, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now) →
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))
  listenSynUsable : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey s l h →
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
    (Flags.ofNat decoded.fields.flags.val).fin = false →
    ListenSynMssUsable row decoded →
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))
  synSent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey s l h →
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))
  synReceived : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey s l h →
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))
  openData : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey s l h →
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))
  closing : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey s l h →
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
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg))

/-- Route ANY arrival `b : Bl` over `TcpTopInvPlus` through `TcpLayerTopRowsInvPlusArrive`,
discharging `ProbeDue`, group decoded/decode-error, ignored SYN, closed-port stateless RST,
`LISTEN` non-SYN / RST / ACK / full-queue / zero-MSS, and `listenerTimestamp` unconditionally
and leaving only `ArriveMatchedLeaves`. -/
theorem arriveOblPlus_of_matched_leaves [noCookie : NoCookieKey cookieKey]
    (prepareTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (leaves : ArriveMatchedLeaves mem laws config key cookieKey)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h) :
    ArriveOblPlus mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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

/-- Build `ArriveMatchedLeaves` from the Phase-1/2/3 `ArriveObl` producers, the carried
unicast decode-error and ICMP arrivals and the carried `SYN-RECEIVED` arrival
(`TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`). -/
theorem arriveMatchedLeaves_of_producers [noCookie : NoCookieKey cookieKey]
    (prepareTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus (mem := mem) laws config key cookieKey
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (deferredPlus : TickDeferredPlusReceipt laws config key cookieKey)
    (quietGo : (TcpLayerTopDataArriveQuietInputs.DataQuietGoPlusStep cookieKey))
    (peerFinGo : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinGoPlusStep cookieKey))
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey
      (fun row clock => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row clock ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row clock))
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey) :
    ArriveMatchedLeaves mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact
    { icmp := fun now p e H => TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_plus now p e H
      discardedUnicast :=
        TcpLayerTopRowsInvPlusArriveMatched.arrive_transport_discarded_unicast_plus
      listenSynUsable := TcpLayerTopRowsInvPlusArrive.arrive_listen_syn_usable_plus
      synSent := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst =>
        TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_plus now proto dg src dst net bytes d
          sy slot row H
          (fun now0 H0 pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
            mem now0 H0.toRel pos (prepareTotalPlus now0 H0))
          unheld
          a1 a2 a3 a4 a5 a6 a7 a8 hslot hst
      synReceived := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst =>
        TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus prepareTotalPlus unheld
          heldExpiry tickDeferred now H proto dg src dst net bytes d sy slot row
          a1 a2 a3 a4 a5 a6 a7 a8 hslot hst trivial
      openData := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst =>
        TcpLayerTopRowsInvPlusArriveOpenData.arrive_openData_plus
          ⟨(@TcpLayerTopOpenGoRowRecords.openGoRowRecords none _)⟩ prepareTotalPlus deferredPlus quietGo
          peerFinGo now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8 hslot
          hst
      closing := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst => by
        have target : TargetsRow mem _ (.Upward (.Transport proto dg)) slot row
            ((d.fields.flags.val &&& arrive.FIN.val) != 0) :=
          ⟨proto, dg, src, dst, net, bytes, d, sy, rfl, a1, a2, a3, a4, a6, a7, a8, hslot, rfl⟩
        have unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast
            (.Upward (.Transport proto dg)) := by
          intro p dg' src' dst' net' input addresses network
          injection input with up
          injection up with hp hd
          subst p
          subst dg'
          rw [a1] at addresses
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
          rw [a2] at network
          obtain rfl := Option.some.inj (Result.ok_injective network)
          exact a5
        by_cases timeWait : row.state = .TimeWait
        · exact TcpLayerTopRowsInvPlusClose.arrive_time_wait_plus now _ H target timeWait unicast
            (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
              mem now H.toRel pos (prepareTotalPlus now H))
        · have closing : row.state = .Closing ∨ row.state = .LastAck := by
            cases state : row.state <;> simp_all [IsClosingState]
          have four : HasFourTuple row.state := by
            rcases closing with h0 | h0 <;> rw [h0] <;> trivial
          obtain ⟨_, reads, rowsPlus, _, _⟩ := H.witness
          exact (TcpLayerTopRowsInvPlusArriveClosing.closing_due_unicast_plus
            (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
              mem now H.toRel pos (prepareTotalPlus now H))
              TcpLayerTopCloseArriveClosingGoInputs.closeGoInputs_holds _ H
            (TcpLayerTopCloseArrivalRoute.selectedCloseArrival H.toRel target four) closing
            (fun _ => deferredPlus)
            (fun hdef _ _ =>
              TcpLayerTopCloseArriveDeferredControl.fourTuple_deferred_controlOnly_of_plus
                reads rowsPlus
                (fun selected _ last =>
                  (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rowsPlus
                    selected last).unheld_deferred)
                target four hdef)
            unicast).2 (@TcpLayerTopOpenGoRowRecords.openGoRowRecords none _) }

/-- Direct `MeetsRfc` composition over `TcpTopInvPlus` from ONLY
`ArriveMatchedLeaves` and `Phase4TimersPlus` — requiring **ZERO `RecordsPreserved`**! -/
theorem tcp_meets_rfc_plus_of_matched_arrive_leaves [noCookie : NoCookieKey cookieKey]
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (arriveLeaves : ArriveMatchedLeaves mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey)
    (p4 : Phase4TimersPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey) :
    MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q =>
             match q.1 with
             | .SendWritten nm _ urgent => do
               let (room, back) ← stream.Tcp.send_room mem s nm
               let s₁ := match room with
                 | none => back none
                 | some (a, b) =>
                   back (some (TcpProtoSpec.HostCalls.writtenOver a q.2.val,
                     TcpProtoSpec.HostCalls.writtenOver b (q.2.val.drop a.val.length)))
               let (ans, s') ← Tcp.host_call mem s₁ now (.SendWritten nm (Slice.len q.2) urgent)
               ok ((ans, []), s')
             | .ReceiveRead nm count => do
               let (a, b) ← stream.Tcp.readable mem s nm
               let (ans, s') ← Tcp.host_call mem s now (.ReceiveRead nm count)
               ok ((ans, a.val ++ b.val), s')
             | c => do
               let (ans, s') ← Tcp.host_call mem s now c
               ok ((ans, []), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × List U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey))
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        (TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have hprepTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key none s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now H
    obtain ⟨o, s', _, run, _⟩ := p4.prepare_step now H
    exact ⟨o, s', run⟩
  exact
    { kept := fun hRel => hRel.toRel.kept
      arrive := fun now b hRel => by
        obtain ⟨a, s', ha, hh, ⟨es, hr, hat, hon, hhe, hrf⟩ | h2⟩ :=
          arriveOblPlus_of_matched_leaves hprepTotalPlus arriveLeaves now b hRel
        · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
        · obtain ⟨hdone, howes, hctl, hrest⟩ := h2
          exact ⟨a, s', ha, hh, Or.inr ⟨hdone, Or.inl howes, hctl, hrest⟩⟩
      call := fun now q _ hRel => by
        rcases q with ⟨c, data⟩
        cases c with
        | OpenActive row la lp ra rp =>
          exact TcpLayerTopRowsInvPlusHost.call_open_active_plus now row la lp ra rp data hRel
        | OpenPassive row lp bound =>
          exact TcpLayerTopRowsInvPlusHost.call_open_passive_plus now row lp bound data hRel
        | SendWritten nm count urgent =>
          exact TcpLayerTopDataSend.call_send_plus now nm count urgent data hRel
        | ReceiveRead nm count =>
          exact TcpLayerTopDataRecv.call_receive_plus now nm count data hRel
        | Close nm =>
          exact TcpLayerTopCloseCall.call_close_plus now nm data hRel
        | Release nm =>
          exact TcpLayerTopRowsInvPlus.callOblPlus_of_records hRel (fun _ reads rows nb due =>
            TcpLayerTopCloseCall.call_release_records now nm data hRel.toRel reads rows nb due)
        | Abort nm =>
          exact TcpLayerTopCloseAbort.call_abort_plus now nm data hRel
        | Status nm =>
          exact TcpLayerTopRowsInvPlusHost.call_status_plus now nm data hRel
        | Set nm setting =>
          exact TcpLayerTopRowsInvPlusHost.call_set_plus now nm setting data hRel
      pull := fun now hRel => TcpLayerTopRowsInvPlusHost.pull_step_plus now hRel
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now hRel => Machines.Calls.prepare_of_plain (sizedDown := fun _ _ => True)
        (fun _ h => h) (fun _ _ _ _ r => { r with kept := r.kept.deferred (fun _ => rfl) })
        (p4.prepare_step now hRel)
      unblocked := fun hRel => p4.unblocked_step hRel
      wake := fun hRel => p4.wake_step hRel
      progress := p4.progress_step }

end MatchedArriveLeaves

#print axioms closeGoStep_of_inputs_live
#print axioms connected_synSent_plus_joined
#print axioms connected_synRecv_crossing_plus_joined
#print axioms arrive_phase_one_plus
#print axioms prepareStepPlus_of_minimal
#print axioms phaseFourTimersPlus_of_minimal
#print axioms arriveOblPlus_of_matched_leaves
#print axioms arriveMatchedLeaves_of_producers
#print axioms tcp_meets_rfc_plus_of_matched_arrive_leaves
end TcpLayerTopAssemblyDischarges
