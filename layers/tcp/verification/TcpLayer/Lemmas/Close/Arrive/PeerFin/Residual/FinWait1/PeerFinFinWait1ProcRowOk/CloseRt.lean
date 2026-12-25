import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Fin.Log
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.PeerFin.AckDataKept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Recv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.State
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Timers.PeerFinInOrderTimers
import TcpLayer.Lemmas.Close.Arrive.PeerFin.InOrder.Timers.PeerFinInOrderTsAndProbes
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BareFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinAdvOfSynUnacked
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvCubicCwBound
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AdvancingAckUrgentSync
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Rtt
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SndShift
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPin
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}


theorem peerFin_fw1_close_rt {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw1 : c.state = .FinWait1)
    (hfresh : c.recv.fin = false)
    (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (htaken : c'.recv.fin = true)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hready : (established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) || ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (holdClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val)
    (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg))
    (hrsDef : pinReaction c c2 c' ack sg c.now.val = rs)
    (hcrDef : pinCwndRed c c2 ack sg = emitCwndRed)
    (hocDef : pinCong c c2 c' ack = optCong)
    (hsnd :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hadv_rto :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
      c.send.una.val < ack.val →
        Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
          (procInc inc (Entry.received x m :: es)) ∧
        Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
          (procInc inc (Entry.received x m :: es)) ∧
        Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
          (procInc inc (Entry.received x m :: es)) ∧
        Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
          (procInc inc (Entry.received x m :: es)) ∧
        TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
    let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
    c'.state = .Closing →
      Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (Or.inr (Or.inl hfw1))
      (by rw [hcs_nm]; simp) hmatch0
  have hsa : c.send.iss.val < c.send.una.val ∨ c.send.una = c.send.iss := by
    by_cases hui : c.send.una = c.send.iss
    · exact Or.inr hui
    · left
      have := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      omega
  have hestAfterOf : ¬ (c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val) →
      established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
        (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) = true := by
    intro hn
    by_cases hui : c.send.una = c.send.iss
    · exact peerFin_est_after_of_syn_adv hmatch0 env hft hiss_max hui hseg hsyn hack hgo hlift
        (Classical.byContradiction fun h => hn ⟨hui, h⟩)
    · exact peerFin_est_after_of_una_ne hmatch0 env hft hsyn hui
  obtain ⟨hrs_all, hpin, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he => (hrs_all e (hrsDef ▸ he)).1
  have hrs_nortt : ¬ c.send.una.val < ack.val →
      ∀ e ∈ rs, e.isRtt = false := fun _ e he => (hrs_all e (hrsDef ▸ he)).2
  rw [hocDef, hcrDef, hrsDef] at hpin
  have hpinE := fun (hA : c.send.una.val < ack.val) (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    hocDef ▸ hcrDef ▸ hrsDef ▸ And.intro ((hpinE0 hE).1 hA) (hpinE0 hE).2
  clear hrs_all hpinE0
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  have hflight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
    (Or.inr (Or.inr hfw1))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
  obtain ⟨hcl_tw, _, hTW, _, hcl_nacked⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync hRows hslot
      hmatch0 env hfw1 hiss_max hflight hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes
      hchecks hgo hrun htaken samp hready
  obtain ⟨_, _, _, hntw_t, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
      htaken (fun h2 => by rw [hfw1] at h2; cases h2) holdClock hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, _, _, _, -, -, -, -, -, -, -, _, _, _, _, _⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  change c'.state = .Closing →
      Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es))
  intro hcl
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hnacked := hcl_nacked hcl ack hlift
  obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift0
  have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
  rw [hack_eq0] at hlo0 hhi0
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hrange : TcpEffect.AckInside c ack :=
    TcpEffect.inside_of_go _ _ _ _ hgo hlift
  have hntw' : c'.state ≠ .TimeWait := by rw [hcl]; intro h; cases h
  have hft' : HasFourTuple c'.state := by rw [hcl]; trivial
  have hrt_c2 : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
  obtain ⟨-, hout_since⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_and_outstanding hRows hslot hmatch0 env
    (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes
    hchecks hgo hrun htaken
  by_cases hadv : c.send.una.val < ack.val
  · obtain ⟨huna2, -, r_rt, r_lt, -, r_probe, -⟩ :=
      peerFin_est_adv_ack_stage env (Or.inl hnacked) hlift hadv hhi0 hgo
    have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
    -- retransmission state
    have hret : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      by_cases hlt_m : ack.val < c.send.max.val
      · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
        have hmoved : ((sndState inc.agreed inc.proto).una !=
            (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
          have h1 : acksNew inc.agreed inc.proto x = true := by
            rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg
              hack hgo hlift]
            exact decide_eq_true hadv
          unfold acksNew at h1
          rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
          simp only [bne_iff_ne, ne_eq]
          intro heq; rw [heq] at h1; omega
        exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
          (by rw [g_iss, huna_eq]; have := env.iss_le_una; omega)
          (by rw [g_max, huna_eq]; have := env.flight_le; omega)
          hntw' hack rfl
          (by rw [htk.retrans, hru]; rfl)
          (by rw [htk.retrans]; exact hrr1)
          (fun hon => by
            have hon0 : c.idle = .On := by rw [← hidle']; exact hon
            rw [hout_since, htk.retrans, hru]; exact hros hon0)
          (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
      · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
    -- retransmission timer
    let es2 : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (fun n => Entry.report x.t (.urgent n)) ++
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
    have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
      simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
    have hes2_eq : es2 = burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs := by
      simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
    have hes2_react : ∀ e ∈ es2, ReactEntry e := by
      rw [hes2_eq]; exact burstEs_react hrs
    have hrto' := (hadv_rto hadv).1
    have htimer_disj : c'.timers.retransmit = seq.FAR ∨
        (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c')).val ≤
          c'.timers.retransmit.val ∨
        c'.send.una = c'.send.max := by
      rcases r_rt with h1 | h2 | hfull
      · exact Or.inl (hrt_c2.trans h1)
      · exact Or.inr (Or.inl (by
          rw [hrt_c2]; simpa [TcpEffect.rtoMs, htk.rtt] using h2))
      · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
    refine ⟨hret, ?_⟩
    rcases hsa with hiu | _hui
    · -- past our SYN: the old log is established (`advancing_ack_retrans_timer`)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
        intro e he
        by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
        · obtain ⟨-, -, hor⟩ := hpinE hadv hent
          rw [hor] at he
          unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
            at he
          simp only [List.mem_cons] at he
          rcases he with rfl | rfl | he
          · rfl
          · rfl
          · split at he
            · simp at he; subst he; rfl
            · simp at he
        · obtain ⟨-, -, hor⟩ := hpin hadv hent
          rw [hor] at he; cases he
      have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
        rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
      have hrto_le : (rtoAfter tcpEndpointConfig.rto
          (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
          (entries (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
          ≤ (c'.rtt.rto.val : Rat) := by
        rw [← hes_split]; exact (hrto' hft').1
      have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
          lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
            (UInt32.ofNat c'.send.una.val) = some (t0, r0) →
          r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
        intro _ hlt t0 r0 hls
        have hout0 : outstanding (sndState inc.agreed inc.proto)
            (UInt32.ofNat c'.send.una.val) = true := by
          unfold outstanding
          rw [hss0.2.1, hss0.2.2.1, huna_eq]
          rw [huna_eq, g_max] at hlt
          exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
            inRange32_of_lt_of_le hadv hlt env.flight_le⟩
        exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL
        (hestAfterOf (fun h => h.2 hadv))
        hes2_react hes2_nortt htime hrto_le hlastRto htimer_disj
    · -- the ACK of our SYN (SND.UNA = ISS), as on CLOSING (`close_go_retrans_timer_synack`):
      -- SND.UNA's last send is an old send (`lastSend_time_keep`), at most now (`htime`), and its
      -- RTO is at most the RTO now (`lastSend_rto_le`), at most the row's (`rto_sync`).
      have hlog : entries (procInc inc (.received x m :: es)).log =
          entries inc.log ++ Entry.received x m :: es := by
        rw [procInc_entries]
      have hshape : ShapeOk (entries inc.log) := by
        obtain ⟨_, -, -, het0⟩ :=
          (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
        exact het0.1
      have hshape' : ShapeOk (entries (procInc inc (.received x m :: es)).log) := by
        rw [hlog, hes_split]
        exact TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m x.t optRtt es2
          hshape hes2_react
      have hnosent : ∀ e ∈ Entry.received x m :: es, ∀ x' n', e ≠ .sent x' n' := by
        intro e he x' n' heq
        subst heq
        rcases List.mem_cons.mp he with h0 | h0
        · cases h0
        · rcases hes _ h0 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
            cases h'
      dsimp only [Fld.holds]
      intro _ running houts t0 r0 last
      have hr0 := TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ hshape' _ t0 r0 last
      have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := le_trans hr0 (hrto' hft').1
      rw [hlog] at last
      obtain ⟨_r1, h1⟩ :=
        TcpLayerTopCloseArriveClosingGoTiming.lastSend_time_keep _ _ _ _ t0 _ hnosent r0 last
      obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      rcases htimer_disj with afar | deadline | full
      · exact absurd afar running
      · rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
          at deadline
        have hfar : seq.FAR.val = 18446744073709551615 := by
          simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          simp [U64.max, U64.numBits]
        rw [hmax, hfar] at deadline
        have below : c'.timers.retransmit.val < 18446744073709551616 := by
          have := UScalar.hmax c'.timers.retransmit
          rw [UScalarTy.U64_numBits_eq] at this
          exact this
        have notFar : c'.timers.retransmit.val ≠ 18446744073709551615 := by
          intro hv
          apply running
          apply UScalar.eq_of_val_eq
          rw [hv, hfar]
        have restart : t0 + c'.rtt.rto.val ≤ c'.timers.retransmit.val := by
          have _rtt_1 : c'.rtt.rto.val = c'.incarnation.rtt.rto.val := rfl
          have _rtt_2 : c2.rtt.rto.val = c2.incarnation.rtt.rto.val := rfl
          omega
        have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (c'.timers.retransmit.val : Rat) :=
          Nat.cast_le.mpr restart
        push_cast at cast
        linarith
      · rw [full] at houts
        exact absurd houts (Nat.lt_irrefl _)
  · -- an ACK that moves nothing: past our SYN on an established log, or at SND.UNA = ISS on an
    -- unestablished one (FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED)
    have hestL : c.send.iss.val < c.send.una.val → established inc.agreed inc.proto = true :=
      fun hiu => by
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
    have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
      show ∀ e ∈ burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs, e.isRtt = false
      rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
    have k_una : c'.send.una = c.send.una := by
      obtain ⟨ack', step', c2', hstep', hlift', hout, hin2'⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.flight.planning env.sacked
          env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hfl
      rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
      rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
      have hrangeInside : TcpEffect.AckInside c ack :=
        TcpEffect.AckInside.of_out hout (by intro h; cases h)
      have huna2 := (hin2' hrangeInside).una_after
      rw [htk.send, huna2]; simp [hadv]
    -- retransmission state: the same-ACK walk
    have hret : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      obtain ⟨w_zero, w_nz, w_pre⟩ :=
        TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
          (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inr (Or.inl hfw1)) hgo hlift
          (Nat.le_of_not_lt hadv)
      have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
        dsimp only [Fld.holds] at hsnd ⊢
        intro h1 h2
        have h := hsnd h1 h2
        rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
          TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
      have hum' : c'.send.una.val ≤ c'.send.max.val := by
        rw [k_una, g_max]; exact env.una_le_max
      have hss1 := hsnd1 hft' (by rw [g_iss, g_max]; exact hiss_max)
      have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
        rw [proto_procInc inc x m []]; exact List.append_nil _
      have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
      rw [hp1, ha1] at hss1
      have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked =
          decide (c.send.iss.val < c.send.una.val) := by
        rw [hss1.2.2.2.1, g_iss, k_una]
      have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat c.send.una.val := by
        rw [hss1.2.1, k_una]
      have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
          (decide (c.send.iss.val < c.send.una.val) && decide (c'.send.window = 0#u64)) := by
        by_cases hiu : c.send.iss.val < c.send.una.val
        · have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
          have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
            hiu' hum'
          unfold zeroWindowRegime
          rw [hsa1, decide_eq_true hiu, Bool.true_and, Bool.true_and, Bool.eq_iff_iff,
            decide_eq_true_eq]
          exact hadz
        · unfold zeroWindowRegime
          rw [hsa1, decide_eq_false hiu, Bool.false_and, Bool.false_and]
      exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
        (by rw [hfw1]; intro h; cases h) env.iss_le_una env.una_le_max env.flight_le k_una g_max
        hidle' hsa1 huna1 hzw1 hack hsyn rfl rfl hes
        (fun flight hiu0 hz => by
          rw [htk.retrans, hout_since]
          exact w_zero flight hiu0 (by rwa [htk.send] at hz))
        (fun h0 h1 => by
          rw [htk.retrans, hout_since]
          exact w_nz h0 (by rwa [htk.send] at h1))
        (fun flight early => by
          obtain ⟨p1, p2, p3, p4⟩ := w_pre flight early
          rw [htk.retrans, hout_since]
          exact ⟨p1, p2, p3, fun hw => p4 (by rwa [htk.send] at hw)⟩)
    refine ⟨hret, ?_⟩
    -- retransmission timer: the stage's kept-or-armed timer
    obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) ack hlift hrange env.state env.cold
        env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    have hc2r : c2 = r := (r_after.1 hnacked).2
    obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
    dsimp only [Fld.holds]
    intro _ running houts t0 r0 last
    have hlog : entries (procInc inc (.received x m :: es)).log =
        (entries inc.log ++ [Entry.received x m]) ++ es := by
      rw [procInc_entries]; simp
    have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
    rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
      TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
        (entries inc.log) (Entry.received x m) _ trivial
        (by
          by_cases hiu : c.send.iss.val < c.send.una.val
          · exact synRtoReinit_false_of_established _ (hestL hiu)
          · refine synRtoReinit_false_of_unestablished ?_
            have hui : c.send.una = c.send.iss :=
              UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
            rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
            unfold established
            have hS := peerFin_synAcked_false_of_syn_nonadv (bts := bts)
              (ceHon := arv.ce && ecnOn c) (q := []) (samp := samp) hmatch0 env hft hiss_max hui
              hseg hack hgo hlift hadv
            rw [show (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).synAcked =
              false from hS, Bool.and_false]), k_una] at last
    rw [k_una] at houts
    have hk_max := congrArg UScalar.val g_max
    have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
        true :=
      TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
        c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
        (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
    have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
      by_cases hiu : c.send.iss.val < c.send.una.val
      · exact hmatch0.last_send_rto hft (hestL hiu) _ t0 r0 hout_old last
      · obtain ⟨_, -, -, het0⟩ :=
          (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
        exact TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ het0.1 _ t0 r0 last
    have hrto_old := ((hmatch0.rto_sync hft).1)
    have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
    rcases hrt with kept | armed
    · have hold : c.timers.retransmit ≠ seq.FAR := by
        rw [← kept, ← hrt']; exact running
      have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
      rw [hrt', kept]
      exact h0
    · obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
      have sentBy : t0 ≤ c.now.val := het ▸ htime e he
      have deadline :
          (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val
            = r.timers.retransmit.val := by rw [armed]
      rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
        at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at deadline
      have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt']
        apply UScalar.eq_of_val_eq
        rw [hv, hfar]
      have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by
        have _rtt_1 : c.rtt.rto.val = c.incarnation.rtt.rto.val := rfl
        have _rtt_2 : c'.rtt.rto.val = c'.incarnation.rtt.rto.val := rfl
        have _rtt_3 : c2.rtt.rto.val = c2.incarnation.rtt.rto.val := rfl
        omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt']
      linarith [hr0', hrto_old]

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidual
