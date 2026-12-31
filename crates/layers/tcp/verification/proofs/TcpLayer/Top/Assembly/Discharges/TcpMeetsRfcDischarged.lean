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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Inputs
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PublicTake
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Due.PeerFinKeptArm
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Tw.Stay
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.OtherGoEstAdvCutStepHolds
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.OtherGoEstQuietCutStepHolds
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Entry
import TcpLayer.Lemmas.Data.Arrive.OtherGo.FinWait.OtherGoFinWait1AdvStepHolds
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Fw1.FinAcked
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Fw1.Iss.Adv
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Geom
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Iss.Step
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Quiet.OtherGoKeptJoinFw1Quiet
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait2
import TcpLayer.Lemmas.Data.Arrive.OtherGo.SackEntry
import TcpLayer.Lemmas.Data.Arrive.OtherGo.ZeroWindow
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Step.Close.Arrive.DuePlus.PeerFinArrivalPlusOfResiduals
import TcpLayer.Step.Close.Arrive.PeerFin.KeptJoinStep
import TcpLayer.Step.Close.Arrive.PeerFin.Residual.Leaf.PeerFinArrivalPlusOfSteps
import TcpLayer.Step.Close.Arrive.PeerFin.Untaken
import TcpLayer.Step.Close.Arrive.Tw.Leaves.TimeWaitDueListener
import TcpLayer.Step.Data.Arrive.OtherGo.FinWait.FastCutVacuous
import TcpLayer.Step.Data.Arrive.OtherGo.Kept.Quiet.OtherGoKeptJoinStepHolds
import TcpLayer.Step.Data.Arrive.OtherGoCloseWait
import TcpLayer.Step.RowsInvPlus.Arrive.Closing.LastAckDueArrivePlus
import TcpLayer.Step.RowsInvPlus.PreparePhase4
import TcpLayer.Top.Assembly.Discharges.ArrivePhaseOnePlus
import TcpLayer.Top.Assembly.Discharges.PhaseFourTimers
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Top.Join.NamesStart
import TcpLayer.Top.Join.ReceiveStep
import TcpLayer.Top.Join.StrictMeets
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Inv.FreeToAnswer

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
open TcpLayerTopRowsInvPlus (RowRecords RecordsInv RowsInvPlus TcpTopInvPlus PairsFree
  ArriveOblPlus)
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
  DueOfferReceiptPlus unblocked_step_plus
  prepare_records_of_offers_at_prior_plus offer_row_records_at_prior_plus
  dueOfferPlus_of_plus_inputs timer_row_emit_told
  timerRowDeferred_plus prepare_none_continuations_plus sent_preserves_path_and_cmss
  progress_step_of_prepare_step_plus idleRestartReceiptPlus
  heldFuturePlus offerRowPlusInputs_of_residual)
open TcpLayerTopRowsInvPlusArrive (arrive_probe_due_plus arrive_transport_of_decoded_plus
  arrive_transport_decoded_over)
open TcpLayerTopHandshakeArriveBase (netSwap netOf decodeErrorOf)
open TcpLayerTopHandshakeArriveListenSyn (ListenSynMssUsable)
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveDuePlus (peerFin_arrival_plus_of_residuals)
open TcpLayerTopRowsInvPlusArriveClosing (closing_due_arrive_plus lastAck_due_arrive_plus)
open TcpLayerTopCloseArrivePeerFinResidual (peerFinGoInputsResidual_holds)
open TcpLayerTopDataArriveQuietResidual (dataQuietGoPlusStep_of_arms)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section CanonicalTopTheorem

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Section 4: The host meets its RFC spec -/

/-- Every arrival a related host meets, by the kind of segment. -/
theorem arriveMatchedLeaves : ArriveMatchedLeaves mem laws config key cookieKey deviceMtu :=
  arriveMatchedLeaves_of_producers prepare_total selectedDeferredTickReceiptsPlus.1
    (dataQuietGoPlusStep_of_arms
      TcpLayerTopDataArriveOtherGoKeptQuiet.otherGoKeptJoinStep_holds
      TcpLayerTopDataArriveOtherGoCloseWait.otherGoCloseWaitStep_holds
      TcpLayerTopDataArriveOtherGoSackEntry.otherGoEstSackEntryStep_holds
      TcpLayerTopDataArriveOtherGoZeroWindow.otherGoEstZeroWindowStep_holds
      TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWaitSameStep_holds
      TcpLayerTopDataArriveOtherGoEceCut.otherGoEstAdvCutStep_holds
      TcpLayerTopDataArriveOtherGoEceCut.otherGoEstQuietCutStep_holds
      TcpLayerTopDataArriveOtherGoZeroWindow.otherGoTakesTextQuietStep_holds
      TcpLayerTopDataArriveOtherGoEntry.otherGoEstAdvEntryStep_holds
      TcpLayerTopDataArriveOtherGoFinWait.otherGoFinWait1AdvStep_holds
      TcpLayerTopDataArriveOtherGoFw1IssAdv.otherGoFw1IssAdvStep_holds
      TcpLayerTopDataArriveOtherGoFw1FinAcked.otherGoFw1FinAckedMarkStep_holds
      TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet.otherGoKeptJoinFw1Quiet
      TcpLayerTopDataArriveOtherGoKeptFinWait2.otherGoKeptJoinFw2
      TcpLayerTopDataArriveOtherGoKeptFinWaitIssStep.otherGoKeptJoinFw1Iss
      TcpLayerTopDataArriveOtherGoKeptGeom.estJoinGeomCase_holds
      TcpLayerTopDataArriveOtherGoKeptGeom.fw1JoinGeomCase_holds
      TcpLayerTopDataArriveOtherGoKeptGeom.fw2JoinGeomCase_holds
      TcpLayerTopDataArriveOtherGoKeptGeom.fw1IssJoinGeomCase_holds)
    (TcpLayerTopCloseArrivePeerFinResidual.peerFinGoPlusStep_of_steps
      TcpLayerTopCloseArrivePeerFinUntaken.peerFinUntakenStep_holds
        TcpLayerTopCloseArrivePeerFinKeptJoinStep.peerFinKeptJoinStep_holds)
    selectedDeferredTickReceiptsPlus.2 tickDeferredReceiptPlus

/-- A taken or left arrival, including the waits retired by its log suffix. -/
theorem arrive_taken_or_left {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (b : Bl)
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (evidence : tcpArrivalEvidence deviceMtu b)
    (shut : OrphansShut mem s := by assumption) (free : PairsFree mem s := by assumption) :
    TcpLayerAnswers.TakenOrLeft mem laws config key cookieKey deviceMtu s l h now b :=
  arrive_taken_or_left_of_leaves prepare_total arriveMatchedLeaves tickDeferredReceiptPlus now b rel evidence

/-- **The TCP host meets its RFC spec, RECEIVE included, with no name settled but those `settled`
says**: a RECEIVE on a name the host still holds is not answered with "connection does not exist".
The relation is the host's invariant with the names it gave (`TcpLayerTopJoin.NamesOk`). -/
theorem tcp_meets_rfc_strict (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) {settled : Nat → Nat → Prop} (lasting : TcpProtoSpec.HostCalls.Lasting settled) :
    MeetsRfc (tcpTakes mem) { call := inPlaceCall mem, admits := fun _ => tcpAdmits deviceMtu }
      (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled)
      tcpReading TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (TcpLayerTopJoin.WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu))
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) :=
  TcpLayerTopJoin.meets_strict lasting
    (fun now b rel evidence => by
      obtain ⟨s', es, ev, run, ⟨after, _⟩, timed, onTime, how⟩ := arrive_taken_or_left now b rel.1 evidence rel.2.1.released rel.2.2
      exact ⟨s', es, ev, run, after, timed, onTime, how.imp_right fun ⟨is, held, control, _⟩ => ⟨is, held, control⟩⟩)
    TcpLayerTopJoin.receive_meets

end CanonicalTopTheorem

#print axioms tcp_meets_rfc_strict

end TcpLayerTopAssemblyDischarges
