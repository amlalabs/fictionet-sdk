import TcpLayer.Lemmas.RowsInvPlus.Close.TimeWaitDueWaits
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
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Inputs
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PublicTake
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Records.ArriveIcmpPlus
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Step
import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRouteQuiet
import AddressOctets
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited.Agree
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.ClassifySynReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.Defs
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvDueInputs
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Listen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Room
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SentDue.SynRecvDueTickPlus
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.CalmTick
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Steps
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.Rel
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.PathRetry.EcnRelease
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Classify
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.GoNoPendingSynRecv
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Step.SynRecvGoStepOf
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.GeneralKeepsAwaited
import TcpLayer.Lemmas.Handshake.SynRecv.ProcGo.AcceptAckSynAckedGo
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckReactOk
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckRttOff
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Lemmas.Handshake.SynSent.Compose.ConnectedSynSentOfProcess
import TcpLayer.Lemmas.Handshake.SynSent.Due.ArriveSynSentDue
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.SynSentRemainderOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ConnectedSynSentOfRemainder
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentDeferredRetryWaitingFields
import TcpLayer.Lemmas.Handshake.SynSent.Process.SynSentRemainderOf
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.UnsentPlus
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
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.AfterPrepare
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Top.Answers.ArriveOpening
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
import TcpLayer.Top.Join.ReceiveMeets
import TcpLayer.Step.Data.Send.CallSendPlus
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Lemmas.Handshake.Listen.SynByte
import TcpLayer.Lemmas.Handshake.Listen.IgnoredRoute
import TcpLayer.Lemmas.Handshake.Listen.NoRoomReply
import TcpLayer.Lemmas.Handshake.Listen.UntakenMtu
import TcpLayer.Lemmas.Handshake.Listen.UndecodedRoute
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Handshake.Arrive.Discarded
import TcpProtoSpec.WireRoundTrip
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Cookie.Stash.RouteNone
import TcpLayer.Step.Data.Arrive.Cookie.ArriveTransportCookie
import TcpLayer.Lemmas.Cookie.OverflowCases
import TcpLayer.Step.Data.Arrive.Cookie.HeldRel
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Listen.MappedAfterTimeout
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.StepHostNonConnWithRec
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Host.HandoffIssued
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Arrive.SynRecvDueOutcomeOfDeferredR2
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Compose
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.ProcRow.SynAckTextTakenOk
import TcpLayer.Step.OpenGo.RowRecords.OpenGoRowRecords
import TcpLayer.Step.RowsInvPlus.Arrive.ArriveListenResetFullRecords
import TcpLayer.Step.RowsInvPlus.Arrive.Closing.LastAckDueArrivePlus
import TcpLayer.Step.RowsInvPlus.Arrive.Matched
import TcpLayer.Step.RowsInvPlus.Arrive.SynRecvJoin
import TcpLayer.Step.RowsInvPlus.Arrive.SynSent.ArriveSynSentPlus
import TcpLayer.Step.RowsInvPlus.StartAndSlot
import TcpLayer.Step.RowsInvPlus.PreparePhase4
import TcpLayer.Step.RowsInvPlus.Host.Active
import TcpLayer.Step.RowsInvPlus.Host.Passive
import TcpLayer.Step.RowsInvPlus.Host.Set
import TcpLayer.Step.RowsInvPlus.Host.Status
import TcpLayer.Step.Timers.RowUnsent.Cond.ChangedDueUnsentOfEmit
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Top.Assembly.Discharges.TimerRowUnsentPlusOfMinimal
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Lemmas.Cookie.Tag
import LayerDeferred
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Effect.Conn.V6Arrival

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
open TcpLayerTopRowsInvPlusPrepare (PrepareStepPlus Phase4TimersPlus phase_four_timers_plus
  TickDeferredReceiptPlus IdleRestartReceiptPlus prepareStepPlus_of_plus_inputs)
open TcpLayerTopRowsInvPlusArrive (arrive_probe_due_plus arrive_transport_of_decoded_plus
  arrive_transport_decoded_over)
open TcpLayerTopHandshakeArriveBase (netSwap netOf decodeErrorOf)
open TcpLayerTopHandshakeArriveListenSyn (ListenSynMssUsable)
open TcpLayerTopAssembly
open TcpLayerTopArriveOver (TakenOver)
open TcpLayerTopRowsInvPlusHost (TickEnds Lives)
open TcpLayerTopRowsInvPlusArriveClosing (closing_due_arrive_plus lastAck_due_arrive_plus)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section SharedHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Direct export of `TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs`. -/
theorem closeGoStep_of_inputs_live :
    (TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs cookieKey deviceMtu) →
      (TcpLayerTopCloseArriveClosingGo.CloseGoStep cookieKey deviceMtu) :=
  TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs

end SharedHelpers

section Phase1Plus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Phase 1 `TcpTopInvPlus` Composition (`SynSentPlusJoin` & `SynRecvDuePlus`) -/

end Phase1Plus

section Phase4Minimal

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Unified `PrepareStepPlus` composer powered by `rowEmitPlusResidual_of_minimal` and
`timer_row_unsent_plus_of_minimal` (no `timerRowUnsentCond`, no
`RowEmitResidual`, no Phase-4 `RecordsPreserved`). -/
theorem prepareStepPlus_of_minimal
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey deviceMtu) :
    PrepareStepPlus mem laws config key cookieKey deviceMtu :=
  prepareStepPlus_of_plus_inputs tickDeferred idleRestart rowEmitPlusResidual_of_minimal
    timer_row_unsent_plus_of_minimal

/-- Complete `Phase4TimersPlus` builder from minimal `RowsInvPlus` inputs. -/
theorem phaseFourTimersPlus_of_minimal
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey deviceMtu) :
    Phase4TimersPlus mem laws config key cookieKey deviceMtu :=
  phase_four_timers_plus
    (prepareStepPlus_of_minimal tickDeferred idleRestart)

end Phase4Minimal

section MatchedArriveLeaves

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Section 3: Matched-Connection Arrival Leaves (`ArriveMatchedLeaves`) -/

/-- The strictly minimal 7 matched-connection / ICMP / unicast-decode-error `ArriveOblPlus`
leaves remaining after `TcpLayerTopRowsInvPlusArrive` discharges `ProbeDue`, group decoded,
group decode-error, ignored SYN, closed-port stateless reset, and `LISTEN` non-SYN / RST /
ACK / full-queue / zero-MSS arrivals unconditionally on `TcpTopInvPlus`. -/
structure ArriveMatchedLeaves (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  icmp : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (p : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Error p e))
  discardedUnicast : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (decErr : fictionet_proto_tcp.segment.DecodeError),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    (∀ event ∈ toHostLog l, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Err decErr) →
    input.bytes = tcpOcts bytes.val →
    input.ip.localAddress = tcpToAddr dst →
    (∀ sp dp : UInt16, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
      some (netSwap (netOf net))) →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input) →
    Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf decErr)) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem s net bytes sy ce now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))
  listenSynUsable : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .Listen →
    (Flags.ofNat decoded.fields.flags.val).rst = false →
    (Flags.ofNat decoded.fields.flags.val).ack = false →
    (Flags.ofNat decoded.fields.flags.val).syn = true →
    (Flags.ofNat decoded.fields.flags.val).fin = false →
    ListenSynMssUsable deviceMtu net row decoded →
    TcpEffect.V6Device net deviceMtu →
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))
  synSent : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynSent →
    TcpEffect.V6Device net deviceMtu →
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))
  synReceived : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived →
    TcpEffect.V6Device net deviceMtu →
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))
  openData : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → IsOpenDataState row.state →
    TcpEffect.V6Device net deviceMtu →
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) ∨
      TickEnds mem row (effNow s now) ∧
        TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))
  closing : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → IsClosingState row.state →
    TcpEffect.V6Device net deviceMtu →
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) ∨
      TickEnds mem row (effNow s now) ∧
        TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg))

/-- Route ANY arrival `b : Bl` over `TcpTopInvPlus` through `TcpLayerTopRowsInvPlusArrive`,
discharging `ProbeDue`, group decoded/decode-error, ignored SYN, closed-port stateless RST,
`LISTEN` non-SYN / RST / ACK / full-queue / zero-MSS, and `listenerTimestamp` unconditionally
and leaving only `ArriveMatchedLeaves`. -/
theorem arriveWithWaits_of_matched_leaves
    (prepareTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (leaves : ArriveMatchedLeaves mem laws config key cookieKey deviceMtu)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  cases b with
  | ProbeDue p pn => exact TcpLayerTopRowsInvPlusArrive.arrive_probe_due_waits now p pn H
  | Upward up =>
    cases up with
    | Error p e => exact leaves.icmp now p e H
    | Transport proto dg =>
      refine arrive_transport_of_decoded_plus now proto dg H
        (fun src dst net bytes sy ce input decErr =>
          fun time decode same address pair below wire finish =>
            (leaves.discardedUnicast now proto dg src dst net bytes sy ce input decErr H time decode same address pair below
              wire finish).over)
        (fun src dst net bytes d addresses network datagram decode unicast => ?_) (·.over)
      have v6ev : TcpEffect.V6Device net deviceMtu :=
        TcpEffect.v6Device_of_arrival v6ev addresses network
      exact arrive_transport_decoded_over (carry := fun _ _ _ kept => kept) (v6ev := fun _ => v6ev) now proto dg src dst net bytes d H
        addresses network datagram decode unicast
        (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
          mem now H.toRel pos (prepareTotalPlus now H))
        (listenerTimestamp_of_rowMatchesInc H.toRel)
        (fun sy slot row syns ignored find selected listens rst ack syn fin usable =>
          (leaves.listenSynUsable now proto dg src dst net bytes d sy slot row H addresses network datagram
            decode unicast syns ignored find selected listens rst ack syn fin usable v6ev).over)
        (leaves.synSent now proto dg src dst net bytes d · · · H addresses network datagram decode unicast
          · · · · · v6ev)
        (leaves.synReceived now proto dg src dst net bytes d · · · H addresses network datagram decode unicast
          · · · · · v6ev)
        (fun sy slot row syns ignored find selected state => (leaves.openData now proto dg src dst net bytes d sy slot row
          H addresses network datagram decode unicast syns ignored find selected state v6ev).elim (·.over) (·.2))
        (fun sy slot row syns ignored find selected state => (leaves.closing now proto dg src dst net bytes d sy slot row
          H addresses network datagram decode unicast syns ignored find selected state v6ev).elim (·.over) (·.2))

/-- A segment for a connection that its next tick does not end is taken. -/
theorem taken_of_lives (leaves : ArriveMatchedLeaves mem laws config key cookieKey deviceMtu)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {proto : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {bytes : Slice U8} {source destination : U16} {slot : Usize}
    {row : conn.Conn Bf Rn} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (evidence : tcpArrivalEvidence deviceMtu (.Upward (.Transport proto dg)))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (ports : TcpEffect.portsOf bytes = ok (source, destination))
    (find : Tcp.find_for mem s (TcpEffect.endpointsNetwork dg.endpoints) source destination = ok (some slot))
    (selected : SlotSome mem s slot row) (lives : Lives row (effNow s now)) :
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) := by
  refine arrive_transport_of_decoded_plus now proto dg H
    (fun src dst net bytes sy ce input decErr => leaves.discardedUnicast now proto dg src dst net bytes sy ce input decErr H)
    (fun src dst net bytes' d addresses network datagram decode unicast => ?_) id
  cases Library.ok_inj (data.symm.trans datagram)
  cases Library.ok_inj ((TcpEffect.network_of_addresses dg addresses network).symm.trans (TcpEffect.transport_network_eq _))
  obtain ⟨_, _, header, -⟩ := TcpLayerCalls.decode_received_rfc_with_options _ bytes (.Ok d) decode
  obtain ⟨sy, syns, ignored⟩ := TcpLayerHost.syn_ignored_rfc dg (TcpEffect.endpointsNetwork dg.endpoints) d.fields.flags _
    (by rw [header])
  generalize discardsSyn _ = ignore at ignored
  cases ignore with
  | true =>
    exact TcpLayerTopRowsInvPlusArrive.arrive_transport_ignored_decoded_plus now proto dg src dst _ bytes d H addresses
      network datagram decode unicast syns ignored
  | false =>
    have v6ev := TcpEffect.v6Device_of_arrival evidence addresses network
    replace find : Tcp.find_for mem s (TcpEffect.endpointsNetwork dg.endpoints) d.fields.source_port
        d.fields.destination_port = ok (some slot) := by
      obtain ⟨long, -⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
      obtain ⟨_, _, read, sourcePort, destinationPort⟩ :=
        TcpLayerTopHandshakeSpecs.portsOf_spec (bytes := bytes) (by omega)
      cases Library.ok_inj (ports.symm.trans read)
      obtain ⟨sourcePort', destinationPort', -⟩ := TcpLayerTopCloseArriveCommon.header_of_decoded decode
      rwa [(TcpLayerDispatch.u16_ofNat_inj _ _).mp (sourcePort'.trans sourcePort.symm),
        (TcpLayerDispatch.u16_ofNat_inj _ _).mp (destinationPort'.trans destinationPort.symm)]
    obtain ⟨_, _, rows, notBefore, due⟩ := H.witness
    have premises := TcpLayerTopTimersTickCloseRow.tick_premises
      (TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due selected) lives.state.four
    exact (lives.state.elim
      (leaves.openData now proto dg src dst _ bytes d sy slot row H addresses network datagram decode unicast syns ignored
        find selected · v6ev)
      fun closing => leaves.closing now proto dg src dst _ bytes d sy slot row H addresses network datagram decode unicast
        syns ignored find selected (by rcases closing with is | is <;> rw [is] <;> trivial) v6ev).resolve_right
          fun ends => lives.stays premises ends.1

/-- Build `ArriveMatchedLeaves` from the Phase-1/2/3 `ArriveObl` producers, the carried
unicast decode-error and ICMP arrivals and the carried `SYN-RECEIVED` arrival
(`TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`). -/
theorem arriveMatchedLeaves_of_producers
    (prepareTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus (mem := mem) laws config key cookieKey deviceMtu
      TcpLayerTopTimersTickRtoOk.TickDeferredDue)
    (quietGo : (TcpLayerTopDataArriveQuietInputs.DataQuietGoPlusStep cookieKey deviceMtu))
    (peerFinGo : (TcpLayerTopCloseArrivePeerFinInputs.PeerFinGoPlusStep cookieKey deviceMtu))
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row clock ∧
        TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row clock))
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) :
    ArriveMatchedLeaves mem laws config key cookieKey deviceMtu := by
  exact
    { icmp := fun now p e H => TcpLayerTopJoin.ArriveWithWaits.of_cleared
        (TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_receipt now p e H)
      discardedUnicast :=
        TcpLayerTopRowsInvPlusArriveMatched.arrive_transport_discarded_unicast_plus
      listenSynUsable := TcpLayerTopRowsInvPlusArrive.arrive_listen_syn_usable_plus
      synSent := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst v6ev =>
        TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_plus (v6ev := v6ev) now proto dg src dst net bytes d
          sy slot row H
          (fun now0 H0 pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
            mem now0 H0.toRel pos (prepareTotalPlus now0 H0))
          unheld
          a1 a2 a3 a4 a5 a6 a7 a8 hslot hst
      synReceived := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst v6ev =>
        TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_retires prepareTotalPlus unheld
          heldExpiry tickDeferred now H proto dg src dst net bytes d sy slot row
          a1 a2 a3 a4 a5 a6 a7 a8 hslot hst trivial v6ev
      openData := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst v6ev =>
        (TcpLayerTopRowsInvPlusArriveOpenData.arrive_openData_plus (v6ev := v6ev)
          ⟨(@TcpLayerTopOpenGoRowRecords.openGoRowRecords cookieKey deviceMtu)⟩ prepareTotalPlus tickDeferred quietGo
          peerFinGo now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8 hslot
          hst)
      closing := fun now proto dg src dst net bytes d sy slot row H a1 a2 a3 a4 a5 a6 a7 a8
          hslot hst v6ev => by
        have v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu (.Upward (.Transport proto dg)) :=
          TcpEffect.arrival_of_v6Device v6ev a1 a2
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
        · exact .inr ⟨.inl timeWait, TcpLayerTopRowsInvPlusClose.arrive_time_wait_with_waits (v6ev := v6ev) now _ H target timeWait
            unicast (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
              mem now H.toRel pos (prepareTotalPlus now H))⟩
        · have closing : row.state = .Closing ∨ row.state = .LastAck := by
            cases state : row.state <;> simp_all [IsClosingState]
          have four : HasFourTuple row.state := by
            rcases closing with h0 | h0 <;> rw [h0] <;> trivial
          obtain ⟨_, reads, rowsPlus, _, _⟩ := H.witness
          exact ((TcpLayerTopRowsInvPlusArriveClosing.closing_due_unicast_plus (v6ev := v6ev)
            (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total
              mem now H.toRel pos (prepareTotalPlus now H))
              TcpLayerTopCloseArriveClosingGoInputs.closeGoInputs_holds _ H
            (TcpLayerTopCloseArrivalRoute.selectedCloseArrival H.toRel target four) closing
            (fun _ => tickDeferred)
            (fun hdef _ =>
              TcpLayerTopCloseArriveDeferredControl.fourTuple_deferred_controlOnly_of_plus
                reads rowsPlus
                (fun selected _ last =>
                  (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rowsPlus
                    selected last).unheld_deferred)
                target four hdef)
            unicast).2 (@TcpLayerTopOpenGoRowRecords.openGoRowRecords cookieKey deviceMtu)) }

/-- **One arrival at a related host**: it is taken, or it is left by a host with a reset or a reply to send. -/
theorem arrive_taken_or_left_of_leaves
    (prepareTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (leaves : ArriveMatchedLeaves mem laws config key cookieKey deviceMtu)
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64) (b : Bl)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (evidence : tcpArrivalEvidence deviceMtu b) :
    TcpLayerAnswers.TakenOrLeft mem laws config key cookieKey deviceMtu s l h now b :=
  TcpLayerAnswers.arrive_taken_or_left
    (fun H => arriveWithWaits_of_matched_leaves prepareTotalPlus leaves now b H evidence)
    (fun H is data ports find slot lives => by
      subst is
      exact taken_of_lives leaves H evidence data ports find slot lives)
    tickDeferred H fun owes => TcpLayerTopTimersProgressWrap.held_back_of_owes H.toRel owes fun s₁ unblocked => by
      obtain ⟨_, run₁, rel₁⟩ := TcpLayerTopRowsInvPlusPrepare.unblocked_step_plus H
      cases Library.ok_inj (run₁.symm.trans unblocked)
      exact prepareTotalPlus now rel₁

/-- Direct `MeetsRfc` composition over `TcpTopInvPlus` from ONLY
`ArriveMatchedLeaves` and `Phase4TimersPlus` — requiring **ZERO `RecordsPreserved`**!
For every call but RECEIVE, which reads the names the host gave (`TcpLayerTopJoin.ReceiveMeets`). -/
theorem tcp_meets_rfc_plus_of_matched_arrive_leaves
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
    (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (arriveLeaves : ArriveMatchedLeaves mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)
    (p4 : Phase4TimersPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu) :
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
           admits := fun _ q => TcpProtoSpec.HostCalls.tcpAdmits deviceMtu q ∧ ¬ TcpLayerTopJoin.IsReceive q } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × List U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        (TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu)
        (arrivalEvidence := some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu)) := by
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have hprepTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now H
    obtain ⟨o, s', _, run, _⟩ := p4.prepare_step now H
    exact ⟨o, s', run⟩
  exact
    { kept := fun hRel => hRel.toRel.kept
      arrive := fun now b hRel v6ev => by
        obtain ⟨s', es, _, run, ⟨rel, _⟩, at_, fine, rfl | ⟨rfl, held, control, -⟩⟩ :=
          arrive_taken_or_left_of_leaves hprepTotalPlus arriveLeaves tickDeferred now b hRel v6ev
        · exact ⟨.Done, s', run, trivial, .inl ⟨es, fun _ => rel, at_, fine, nofun, nofun⟩⟩
        · exact ⟨.Done, s', run, trivial, .inr ⟨rfl, .inr held, control, es, rel, at_, fine⟩⟩
      call := fun now q hadm hRel => by
        rcases q with ⟨c, data⟩
        cases c with
        | OpenActive row la lp ra rp =>
          exact (TcpLayerTopRowsInvPlusHost.call_open_active_plus now row la lp ra rp data hadm.1 hRel).toObl
        | OpenPassive row lp bound =>
          exact (TcpLayerTopRowsInvPlusHost.call_open_passive_plus now row lp bound data hRel).toObl
        | SendWritten nm count urgent =>
          exact (TcpLayerTopDataSend.call_send_plus now nm count urgent data hRel).toObl
        | ReceiveRead nm count =>
          exact (hadm.2 ⟨nm, count, rfl⟩).elim
        | Close nm =>
          exact (TcpLayerTopCloseCall.call_close_plus now nm data hRel).toObl
        | Release nm =>
          exact (TcpLayerTopCloseCall.call_release_plus now nm data hRel).toObl
        | Abort nm =>
          exact (TcpLayerTopCloseAbort.call_abort_plus now nm data hRel).toObl
        | Status nm =>
          exact (TcpLayerTopRowsInvPlusHost.call_status_plus now nm data hRel).toObl
        | Set nm setting =>
          exact (TcpLayerTopRowsInvPlusHost.call_set_plus now nm setting data hRel).toObl
      pull := fun now hRel => TcpLayerTopRowsInvPlusHost.pull_step_plus now hRel
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now hRel => Machines.Calls.prepare_of_plain (sizedDown := fun _ _ => True)
        (fun _ h => h) (fun _ _ _ _ r => { r with kept := r.kept.deferred (fun _ => rfl) })
        (by
          obtain ⟨o, s', es, run, kept, made, _, rest⟩ := p4.prepare_step now hRel
          exact ⟨o, s', es, run, kept, made.at, rest⟩)
      unblocked := fun hRel => p4.unblocked_step hRel
      wake := fun hRel => p4.wake_step hRel
      progress := ⟨_, _, p4.progress_step⟩ }

end MatchedArriveLeaves

#print axioms closeGoStep_of_inputs_live
#print axioms prepareStepPlus_of_minimal
#print axioms phaseFourTimersPlus_of_minimal
#print axioms arriveWithWaits_of_matched_leaves
#print axioms arriveMatchedLeaves_of_producers
#print axioms tcp_meets_rfc_plus_of_matched_arrive_leaves
end TcpLayerTopAssemblyDischarges
