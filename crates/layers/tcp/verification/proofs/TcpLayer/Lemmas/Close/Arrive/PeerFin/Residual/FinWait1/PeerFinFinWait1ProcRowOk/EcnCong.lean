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
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}


theorem peerFin_fw1_ecn_cong_epoch {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw1 : c.state = .FinWait1)
    (hfresh : c.recv.fin = false)
    (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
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
    (hready : (established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))]) || ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg))
    (hrsDef : pinReaction c c2 c' ack sg c.now.val = rs)
    (hcrDef : pinCwndRed c c2 ack sg = emitCwndRed)
    (hocDef : pinCong c c2 c' ack = optCong)
    (hsnd :
      let samp := sampOf (runsLaw laws) c sg.stamps ack tv
      let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
      Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)))
    (hcongPast :
      let samp := sampOf (runsLaw laws) c sg.stamps ack tv
      let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
      c.send.iss.val < c.send.una.val →
        Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
          (procInc inc (Entry.received x m :: es)))
    (hadv_rto :
      let samp := sampOf (runsLaw laws) c sg.stamps ack tv
      let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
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
    (hcongNone : c.send.una = c.send.iss → congestionNow (entries inc.log) = none) :
    let samp := sampOf (runsLaw laws) c sg.stamps ack tv
    let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
    let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) ∧
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) ∧
    (c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true → c'.state = .TimeWait) := by
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by
      have := env.next_lim; have : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      omega))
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
        (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true := by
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
  let samp := sampOf (runsLaw laws) c sg.stamps ack tv
  let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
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
  have hissQuiet : c.send.una = c.send.iss → ¬ c.send.una.val < ack.val →
      c2.congestion.recovery = c.congestion.recovery ∧ c.congestion.recovery ≠ .Fast ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := fun hui hadv => by
    obtain ⟨-, -, -, hnf, hkept, hep⟩ := TcpLayerTopDataArriveQuietResidual.fw1_iss_quiet_ack hR
      hRows hslot hcs_nm hmatch0 hrec env (Or.inr (Or.inl hfw1)) hui hseg
      (peerFin_noadv_of_le env hseg hlift (Nat.le_of_not_lt hadv)) hgo
    exact ⟨hkept, hnf, hep⟩
  obtain ⟨_, _, _, hntw_t, _, _, _, _, _, _, hftw, _, _, _, _, _, _, _, _, _, _, _, had_eq, hch_eq, hsum_eq, hlen_eq, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
      htaken (fun h2 => by rw [hfw1] at h2; cases h2)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
  obtain ⟨-, -, -, -, -, g_iss, g_max, _, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends, g_has, g_lastw, _⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  obtain ⟨ack1, hlift1, hlo1, hhi1⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift1
  have hack1 : ack1 = ack := (TcpLayerArrive.ok_inj hlift1).symm
  rw [hack1] at hlo1 hhi1
  have hun2' := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift hgo).una_after
  have huna_syn : c.send.una.val < ack.val → c'.send.una = ack := fun hadv => by
    rw [htk.send, hun2']; simp [hadv]
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · have hft' : HasFourTuple c'.state := by
        rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
      have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
        ((hadv_rto hadv).1 hft').1
      rw [procInc_entries] at hrto0
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      have ackStage :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift hgo
      have hst2 := ackStage.state_after
      have hrecv2 := ackStage.recv_kept
      have hun2 := ackStage.una_after
      have hc2open : c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
        cases hsf : c.send.fin with
        | Sent at' =>
          simp only [hfw1, hsf] at hst2
          by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
          · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr hst2
          · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inl hst2
        | None | Queued => simp only [hfw1, hsf] at hst2; exact Or.inl hst2
      have hc2tw : c2.state ≠ .TimeWait := by
        rcases hc2open with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
      have huna_eq : c'.send.una = ack := by rw [htk.send, hun2]; simp [hadv]
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
        rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
          huna_eq] at h1
        exact h1
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨hoc, hoe, hor⟩ := hpinE hadv hent
        have hes_eq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
            (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              TcpLayerTopDataProcBurst.optCwnd
                (pinEntryRed c c2 sg) x.t) := by
          show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor]
          exact burstEs_exit_eq _ _ _ _ _
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.records.2.1.fin_past_iss)
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.records.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id fun hui => ⟨hcongNone hui, hestAfterOf (fun h => h.2 hadv)⟩) rfl hcex rfl
          hlift hadv huna_rx hrb.ecn_off_quiet hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
          (fun hF => by
            rcases hsa with hiu | hui
            · have hss0 := hmatch0.snd_sync hft hiss_max
              exact TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft
                (by unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl) hF
            · exact absurd hent.1 (peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift
                hpos hlo1 hhi1 hadv).2.2.2.1)
      · obtain ⟨hoc, hoe, hor⟩ := hpin hadv hent
        have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) ++
            [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩] ++
            TcpLayerTopDataProcBurst.optCwnd
              (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
          show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor, burstEs_some_eq]
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.records.2.1.fin_past_iss)
          (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.records.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo (fun _ => hc2tw)
          htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id hcongNone) rfl hcex rfl hlift hadv huna_rx
          hrb.ecn_off_quiet hrb.ecn_may_mark hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
    · -- an ACK of nothing new: the same-ACK walk, in and outside a SACK entry
      -- (`peerFin_nonAdv_ecn_sync`); SND.UNA stays past ISS
      obtain ⟨hoc, hoe⟩ :=
        (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_eq : es = TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (fun n => Entry.report x.t (.urgent n)) ++ pinReaction c c2 c' ack sg c.now.val := by
        show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
        rw [hr0, ← hocDef, ← hcrDef, hoc, hoe, ← hrsDef]
        exact burstEs_urg_eq _ _ _
      rw [hes_eq]
      -- past our SYN the log is established; at SND.UNA = ISS it holds no congestion record and
      -- the ACK check takes no SACK entry (`hissQuiet`)
      have hestC : established inc.agreed inc.proto = true ∨
          (congestionNow (entries inc.log) = none ∧
            ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) := by
        rcases hsa with hiu | hui
        · left
          unfold established
          rw [env.peer_syn, (hmatch0.snd_sync hft hiss_max).2.2.2.1, decide_eq_true hiu]; rfl
        · obtain ⟨hkept, hnf, -⟩ := hissQuiet hui hadv
          exact Or.inr ⟨hcongNone hui, fun hE => hnf (hkept ▸ hE.1)⟩
      have k_una : c'.send.una = c.send.una := by rw [htk.send, hun2']; simp [hadv]
      have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      exact peerFin_nonAdv_ecn_sync_gen (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hfin hgo hlift hadv g_agr k_una g_max
        hfin'
        (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
          (Or.inl hfin) hgo hlift hadv).1)
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (fun htw => (hTW htw).1.retransmit) hiss_max hestC
        (fun h => TcpLayerTopHandshakeTickTrace.established_mono _ _ _ h) rfl
        hcex rfl
        (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
          hlift hadv _ _ _)
        hrb.ecn_off_quiet hrb.ecn_may_mark
        g_iss (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1) hrec.records.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.records.2.1.recv_fin_state env.state)
        hrec.records.2.1.fast_una_le hrec.records.2.1.cwnd_le_largest htk.congestion (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
  -- `cong_sync`: past our SYN from `hleaf`; at SND.UNA = ISS the ACK of our SYN on an
  -- unestablished log (`synRecv_go_cong_sync`), which takes no SACK entry (`peerFin_fw1_iss_ack`).
  have hcong' : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact hcongPast hiu
    by_cases hadv : c.send.una.val < ack.val
    swap
    · -- an ACK of nothing new at SND.UNA = ISS: the log stays unestablished, so `cong_sync`
      -- holds vacuously
      intro _ hestI
      exfalso
      rw [proto_procInc] at hestI
      have hws := cwndOnly_proj hes
      have hsynF := peerFin_synAcked_false_of_syn_nonadv (bts := bts) (ceHon := arv.ce && ecnOn c)
        (q := []) (samp := samp) hmatch0 env hft hiss_max hui hseg hack hgo hlift hadv
      unfold established at hestI
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws] at hestI
      change (_ && (sndState inc.agreed (inc.proto ++ [.received x])).synAcked) = true at hestI
      rw [hsynF, Bool.and_false] at hestI
      cases hestI
    have hss0 := hmatch0.snd_sync hft hiss_max
    obtain ⟨-, hmss2, hdup2, hnf2, hprev2, hrecover2, -⟩ :=
      peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
    obtain ⟨hoc, hoe, hor⟩ := hpin hadv (fun hE => hnf2 hE.1)
    have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) ++
        [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩] ++
        TcpLayerTopDataProcBurst.optCwnd
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
      show burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs = _
      rw [hoc, hoe, hor, burstEs_some_eq]
    have hcongR := (hrec.records.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      unfold established; rw [hss0.2.2.2.1, hui]; simp
    have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
      TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
        htr0.congestion_records hnest
    have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment
      htr0.congestion_records hnest hmatch0.no_pending_obl
    have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat c'.send.una.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at h1
      exact h1
    have hnew : acksNew inc.agreed inc.proto x = true := by
      rw [peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env
        (by rw [hss0.1]; rfl) hseg hack hgo hlift]
      exact decide_eq_true hadv
    have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
      rw [g_lastw]
      change sg.window.val = arv.segment.header.window.toNat
      rw [hseg.window, UInt16.toNat_ofNat']
      have hb : sg.window.val < 65536 := sg.window.hBounds
      exact (Nat.mod_eq_of_lt hb).symm
    rw [hes_eq]
    exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync hmatch0.butKarn hrec.records.1.rto_sync hft
      (by rw [hfw1]; intro h0; cases h0) hcongR.mss_eq hcongR.prev_loss_zero noLoss noCong hui
      (by have := env.flight_le; omega) rfl hack hnew huna_rx
      (by rw [huna_syn hadv]; exact hadv) (Nat.le_trans g_un g_nm) g_max
      (congrArg conn.Agreed.send_mss g_agr)
      (congrArg conn.Agreed.stamps g_agr) g_ends
      (by rw [htk.congestion]; exact hmss2) (by rw [htk.congestion]; exact hdup2)
      (by rw [htk.congestion]; exact hnf2)
      (by rw [htk.send_cold, hprev2, hcongR.prev_loss_zero])
      (fun _ => by rw [htk.congestion]; exact hrecover2) g_has hlastw
  -- an active epoch after the ACK of our SYN means TIME-WAIT: an ACK at most ISS + 1 keeps the
  -- epoch of a row whose SYN is unacknowledged (inactive, `rowCubicSync`), one at ISS + 2
  -- acknowledges our FIN at ISS + 1, which CLOSING excludes (`hcl_nacked`)
  have hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait := by
    intro hui active
    rcases hcl_tw with hcl | htw
    · exfalso
      have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
      by_cases hadv : c.send.una.val < ack.val
      swap
      · -- an ACK of nothing new starts no epoch (`hissQuiet`); our SYN unacknowledged, none ran
        have c2Active : c2.cc.cubic.epoch_active = true := by rwa [htk.cc] at active
        have sync := hmatch0.cubic_sync (by rw [hfw1]; trivial) (by rw [hfw1]; exact nofun)
          ((hissQuiet hui hadv).2.2 c2Active)
        have := sync.2.2.2.1
        omega
      by_cases hai : ack.val ≤ c.send.iss.val + 1
      · obtain ⟨-, -, -, -, -, -, epoch, -⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
        have c2Active : c2.cc.cubic.epoch_active = true := by rwa [htk.cc] at active
        have sync := hmatch0.cubic_sync (by rw [hfw1]; trivial) (by rw [hfw1]; exact nofun)
          (epoch hai c2Active)
        have := sync.2.2.2.1
        omega
      · have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
        have nacked := hcl_nacked hcl ack hlift
        cases hf : c.send.fin with
        | Sent at' =>
          rw [hf] at nacked
          have hat := (hflight at' hf).2
          simp only [hadv, ↓reduceIte] at nacked
          have hgt : ack.val > at'.val := by omega
          simp [hgt] at nacked
        | None =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
        | Queued =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
    · exact htw
  -- The urgent report of the run (any URG): `peerFin_in_order_urgent`.
  exact ⟨hecn', hcong', hsynEpoch⟩

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidual
