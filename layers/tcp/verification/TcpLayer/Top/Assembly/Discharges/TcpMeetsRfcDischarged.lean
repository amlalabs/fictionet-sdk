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
import TcpLayer.Lemmas.Seat.SeatKeeps
import TcpLayer.Lemmas.Seat.UnseatKeeps
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Inputs
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.DuePlus.LastRecordsCloseOpenRtoBackoff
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
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Fw1.Iss.Quiet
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
import TcpLayer.Top.Assembly.Discharges.RowEmitPlusResidualOfMinimal
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Top.Join.NamesStart
import TcpLayer.Top.Join.NamesUnseat
import TcpLayer.Top.Join.ReceiveStep
import TcpLayer.Top.Join.StrictMeets
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos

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
open TcpLayerTopCloseArriveDuePlus (TickDeferredPlusReceipt peerFin_arrival_plus_of_residuals)
open TcpLayerTopRowsInvPlusArriveClosing (closing_due_arrive_plus lastAck_due_arrive_plus)
open TcpLayerTopCloseArrivePeerFinResidual (peerFinGoInputsResidual_holds)
open TcpLayerTopDataArriveQuietResidual (dataQuietGoPlusStep_of_arms)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopAssemblyDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section CloseDuePlusWire

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Phase-3 `CloseArrivalInputs` composer over `TcpTopInvPlus` wiring
`TcpLayerTopCloseArriveDuePlus.{closing_due_arrive_plus, lastAck_due_arrive_plus,
peerFin_arrival_plus_of_residuals}` and `TcpLayerTopCloseArrivePeerFinResidual.peerFinGoInputsResidual_holds`,
eliminating `prepareTotal`, `rowReads`, `twRowFacts`, `peerFinDue`, `LAST-ACK` `deferredControl`,
`lastAckFinAckedLog`, `timerTickRecordInputs`, and `timerTickDeferredReceipt`, and shrinking
`PeerFinGoInputs` to nothing. -/
theorem closeInputs_plus_of_duePlus
    (prepareTotalPlus : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (deferredPlus : TickDeferredPlusReceipt (mem := mem) laws config key cookieKey deviceMtu) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      IsPhase3Arrival mem s b →
      TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem laws config key cookieKey deviceMtu s l h now b := by
  intro s l h now b hRelPlus h3 v6ev
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := hRelPlus.witness
  have hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now hRelPlus.toRel pos (prepareTotalPlus now hRelPlus)
  have hoffer : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  exact
    { time_wait_due := fun _ _ _ selected state due =>
        TcpLayerTopCloseArriveTwLeaves.time_wait_due_full (v6ev := v6ev) hRelPlus.toRel hprep hoffer selected
          state due
      time_wait_stay :=
        TcpLayerTopCloseTwStay.time_wait_stay (twRowFacts_of_tcpTopInvPlus hRelPlus b)
      time_wait_retransmit := fun _ _ _ sel htw => by
        obtain ⟨_, _, _, _, _, _, hact⟩ := sel.active
        exact hact.2.2.2.tw_retransmit_clear htw
      time_wait_timestamp := fun _ _ _ _ _ _ _ act => act.2.2.2.settings_reads.1
      time_wait_challenge := fun _ row _ _ htw => by
        obtain ⟨cs, hR, hRowsPlus, hNb, hDue⟩ := hRelPlus.witness
        have four : HasFourTuple row.state := by rw [htw]; trivial
        exact ⟨cs, hR, hRowsPlus.1, hNb, hDue, fun _ act =>
          ⟨act.2.2.2.settings_reads.2.1, act.2.2.2.settings_reads.2.2.1,
            ((hRowsPlus.reads act.1 act.2.2.1).challenge_sync four).2 config.receive_bytes key⟩⟩
      prepare_owed := hprep
      closing := fun i row hasFin sel hcl => by
        exact closing_due_arrive_plus (v6ev := v6ev) hprep
          TcpLayerTopCloseArriveClosingGoInputs.closeGoInputs_holds b hRelPlus sel (.inl hcl)
          (fun _ => deferredPlus)
          (fun hdef _ _ =>
            TcpLayerTopCloseArriveDeferredControl.fourTuple_deferred_controlOnly_of_plus
              (h := h) reads rowsPlus
              (fun selected _ last =>
                (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rowsPlus selected last).unheld_deferred)
              sel.target (by rw [hcl]; trivial) hdef)
      last_ack := fun i row hasFin sel hla => by
        exact lastAck_due_arrive_plus (v6ev := v6ev) hprep
          TcpLayerTopCloseArriveClosingGoInputs.closeGoInputs_holds b hRelPlus sel hla
      peer_fin := fun i row sel hopen => by
        exact peerFin_arrival_plus_of_residuals (v6ev := v6ev) hprep peerFinGoInputsResidual_holds
          TcpLayerTopCloseArrivePeerFinUntaken.peerFinUntakenStep_holds
          TcpLayerTopCloseArrivePeerFinKeptJoinStep.peerFinKeptJoinStep_holds
          (by
            intro _ _ h' _ _ _ _ input selected openRow defDue _ _
            obtain ⟨cs, reads, rowsPlus, nb, due⟩ := input.witness
            exact TcpLayerTopCloseArriveDeferredControl.fourTuple_deferred_controlOnly_of_plus
              (h := h') reads rowsPlus
              (fun slot _ last =>
                (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rowsPlus slot last).unheld_deferred)
              selected.target
              (TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple openRow) defDue)
          b hRelPlus sel hopen
          (fun _ => deferredPlus) }

end CloseDuePlusWire

section CanonicalTopTheorem

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 4: Canonical Discharged Top Theorem (`tcp_meets_rfc_discharged`) -/

/-- **The TCP host meets its RFC spec on `TcpTopInvPlus`**: the relation
`tcp_meets_rfc_discharged` exhibits without the names the host gave, so facts about it (the
bridges the driven stack takes of TCP) can be stated and used. It is of every call but RECEIVE
and over the form with every name settled; `tcp_meets_rfc_strict` is of all calls. -/
theorem tcp_meets_rfc_plus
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
    (config : memory.Config) (key : Std.Array U8 32#usize) :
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
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  obtain ⟨unheld, heldExpiry⟩ :=
    TcpLayerTopRowsInvPlusPrepare.selectedDeferredTickReceiptsPlus_of_native (cookieKey := cookieKey) (deviceMtu := deviceMtu)
      (laws := laws) (config := config) (key := key)
      (by
        intro _ _ _ _ _ reads rows _ _ _ _ selected _ last
        exact ⟨rows.recovery selected last, TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rows selected last⟩)
  have hTickDefPlus : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu :=
    { unheld := unheld.toSelectedTickReceiptPlus
      heldFuture := heldFuturePlus
      heldExpiry := heldExpiry.toSelectedTickReceiptPlus }
  have hp4 : Phase4TimersPlus mem laws config key cookieKey deviceMtu :=
    phaseFourTimersPlus_of_minimal
      hTickDefPlus
      idleRestartReceiptPlus
  have hprepTotalPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now H
    obtain ⟨o, s', _, run, _⟩ := hp4.prepare_step now H
    exact ⟨o, s', run⟩
  exact tcp_meets_rfc_plus_of_matched_arrive_leaves mem hBuf hRuns hRows hOwed
    config key
    (arriveMatchedLeaves_of_producers hprepTotalPlus unheld
      (tickDeferredPlusReceipt_of_prepare hTickDefPlus)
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
        TcpLayerTopDataArriveOtherGoFw1IssQuiet.otherGoFw1IssQuietStep_holds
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
      heldExpiry hTickDefPlus)
    hp4

/-- **The TCP host meets its RFC spec, RECEIVE included, with no name settled but those `settled`
says**: a RECEIVE on a name the host still holds is not answered with "connection does not exist".
The relation is the host's invariant with the names it gave (`TcpLayerTopJoin.NamesOk`). -/
theorem tcp_meets_rfc_strict (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) {settled : Nat → Nat → Prop} (lasting : TcpProtoSpec.HostCalls.Lasting settled) :
    MeetsRfc (tcpTakes mem) { call := inPlaceCall mem, admits := fun _ => tcpAdmits deviceMtu }
      (tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey) settled)
      tcpReading TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (TcpLayerTopJoin.WithNames mem settled (TcpTopInvPlus mem laws config key cookieKey deviceMtu))
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) :=
  TcpLayerTopJoin.meets_strict (laws := laws) (fun rel => rel.toRel) lasting
    (tcp_meets_rfc_plus mem laws.buf laws.runs laws.rows laws.owed config key)
    TcpLayerTopJoin.receive_meets

/-- **Canonical discharged top theorem (`tcp_meets_rfc_discharged`):**
proves `∃ Rel, Rel (no name settled) s₂ [] [] ∧ ∀ settled, MeetsRfc ... (Rel settled)`, `s₂` the
new host with its cookie key put on a device of IP MTU `deviceMtu`, directly over
`TcpTopInvPlus mem laws config key` and the names the host gave. The form is `tcpHostFormStrict`:
a RECEIVE on a name is refused with "connection does not exist" only when no OPEN gave the name,
its record was given up, its row was opened again, or it is settled. `Rel settled` is kept by
`Tcp::seat` of a row that fits the configuration's layout; `Tcp::unseat` (whose flush of an owed
reset is an event at the log's latest time) settles the names of the place it empties and no
other (`SettledFrom`), on storage whose places keep `PlacesLawful`; by composing all four landed
Phase-1/2/3/4 `TcpTopInvPlus` producers:
- **Phase 1:** `arrive_phase_one_plus` (`prepareTotal`, `rowReads`, `savedTwRecords`,
  `synSentFirstNoFast`, `icmpArrive`, `handshakeTransport`, `facts`, `crossingExtra`, `react`,
  `generalKeepsAwaited`, `crossingInputs`, `synRecvUnsentFresh`, and `synRecvDueTwStay` deleted);
- **Phase 2:** `dataArrive_plus_of_due_and_arms` (`dataQuietGoInputs` and `dataQuietLeaf`
  deleted);
- **Phase 3:** `closeInputs_plus_of_duePlus` (`prepareTotal`, `rowReads`, `twRowFacts`, `peerFinDue`,
  `LAST-ACK` `deferredControl`, and `lastAckFinAckedLog` deleted; `peerFinGoInputs` deleted,
  `peerFinGoInputsResidual_holds`);
- **Phase 4:** `phaseFourTimersPlus_of_minimal` (`r2Guarded`, `timerRowUnsent`, `hostLinkMtuZero`,
  `timerRowUnsentCond`, `timerHeldFuture`, `timerIdleRestart` and `timerOfferRowResidual`
  deleted; `timerTickRecordInputs`, `timerTickDeferredReceipt`, and
  `timerRowEmitResidual` reduced to their minimal `RowsInvPlus` residuals);
- **Carrier:** all 12 non-`arrive` and all non-matched `arrive` `RecordsPreserved` obligations
  and the unicast decode-error, ICMP and `LISTEN` usable-SYN arrivals deleted, and the matched
  arrivals discharged (`SYN-RECEIVED` is
  `TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`, `SYN-SENT` is
  `TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_plus`, open data and `CLOSING` /
  `LAST-ACK` are discharged with `OpenGoRowRecords`).

The statement names the key's cookie tag by its reading
`TcpLayerCookieTag.keyTag` (`RfcFormTcpCookieTag`) and writes out what
installing the key is, so every constant in it is of the RFC spec, the
framework or the translation (the RFC acceptance test, check 2). -/
theorem tcp_meets_rfc_discharged {cookieKey : Option (Std.Array U8 32#usize)}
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
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (s₁ : Tcp M Bf Rn Rw Ow)
    (installed : cookieKey.elim (s₁ = s₀)
      fun k => Tcp.set_cookie_key mem s₀ { seed := k } = ok s₁)
    (deviceMtu : Aeneas.Std.U32) (s₂ : Tcp M Bf Rn Rw Ow)
    (onDevice : Tcp.set_device_mtu mem s₁ deviceMtu = ok s₂)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)) :
    -- Phase 1 (`SYN-SENT` & `SYN-RECEIVED` leaves; `prepareTotal`, `rowReads`, `savedTwRecords`,
    -- `synSentUnsent`, `synSentFirstNoFast`, `icmpArrive`, `handshakeTransport`, `facts`,
    -- `crossingExtra`, `react`, `generalKeepsAwaited`, `crossingInputs`, `synRecvUnsentFresh`,
    -- and `synRecvDueTwStay` deleted):
    -- Phase 2 (due arrivals composed from the timer and quiet-step inputs; `dataQuietLeaf`
    -- deleted: `TcpLayerTopDataArriveQuietResidual.other_go_unreachable`):
    -- Phase 3 (`twRowFacts`, `peerFinDue`, & `LAST-ACK` `deferredControl` deleted;
    -- `peerFinGoInputs` deleted: `peerFinGoInputsResidual_holds`; `closeGoInputs` deleted:
    -- `TcpLayerTopCloseArriveClosingGoInputs.closeGoInputs_holds`):
    -- Phase 4 (`r2Guarded`, `timerRowUnsent`, `hostLinkMtuZero`, `timerRowUnsentCond`,
    -- `timerHeldFuture` & `deferredOrigin` deleted; `rowEmitMinimal` deleted: the row emit takes
    -- `SendOk` from `TcpLayerTopEmitSendOk.sendOk_of_ctx` and `retrans_sync` from
    -- `TcpLayerTopEmitRetransSync.retrans_sync_of_ctx`):
    ∃ Rel : (Nat → Nat → Prop) → Tcp M Bf Rn Rw Ow →
        List (TcpProtoSpec.HostCalls.CallsEv fictionet_interface_datagrams.IcmpMessage) → List _ → Prop,
      Rel (fun _ _ => False) s₂ [] [] ∧
      (∀ settled, TcpProtoSpec.HostCalls.Lasting settled → MeetsRfc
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
           admits := fun _ q => TcpProtoSpec.HostCalls.tcpAdmits deviceMtu q } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × List U8))
        (TcpProtoSpec.HostCalls.tcpHostFormStrict config.receive_bytes deviceMtu key (cookieKey.map TcpLayerCookieTag.keyTag)
          settled)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        (Rel settled)
        (arrivalEvidence := some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu))) ∧
      (Machines.Storage.PlacesLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst →
        (∀ settled s l h at_ row r s', Rel settled s l h →
          (∃ lay, memory.layout config = ok lay ∧
            memory.row_fits mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row lay = ok true) →
          Tcp.seat mem s at_ row = ok (r, s') → Rel settled s' l h) ∧
        (∀ settled, TcpProtoSpec.HostCalls.Lasting settled → ∀ s l h at_ o s', Rel settled s l h →
          Tcp.unseat mem s at_ = ok (o, s') →
          let r := TcpProtoSpec.HostCalls.tcpHostFormStrict config.receive_bytes deviceMtu key
            (cookieKey.map TcpLayerCookieTag.keyTag) (TcpProtoSpec.HostCalls.SettledFrom settled l at_)
          ∃ es, Rel (TcpProtoSpec.HostCalls.SettledFrom settled l at_) s' (l ++ es) h ∧ r.At (r.latest l) es ∧
            OnTime r l es (r.latest l) (r.latest l))) := by
  have installs : TcpLayerTopStart.InstallsCookieKey mem s₀ s₁ cookieKey := by
    cases cookieKey <;> exact installed
  simp only [← tcpCookieTags_eq_map]
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  refine ⟨fun settled => TcpLayerTopJoin.WithNames mem settled
      (TcpTopInvPlus mem laws config key cookieKey deviceMtu),
    ⟨TcpLayerTopStart.tcp_new_inv_plus_keyed mem hBuf hRuns hRows hOwed config arenas key s₀ s₁ start
      cookieKey deviceMtu installs s₂ onDevice range, .of_new hRows start installs onDevice⟩,
    fun _ lasting => tcp_meets_rfc_strict laws config key lasting,
    fun places => ⟨fun _ _ _ _ _ _ _ _ rel fits run =>
      ⟨TcpLayerSeat.seat_keeps places rel.1 fits run, rel.2.of_seat places run⟩, ?_⟩⟩
  intro settled lasting s l h at_ o s' rel run
  exact TcpLayerTopJoin.withNames_unseat places lasting rel run

end CanonicalTopTheorem

#print axioms closeInputs_plus_of_duePlus
#print axioms tcp_meets_rfc_plus
#print axioms tcp_meets_rfc_strict
#print axioms tcp_meets_rfc_discharged

end TcpLayerTopAssemblyDischarges
