import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinFinWait1ProcRowOk.AdvRto
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinFinWait1ProcRowOk.CloseRt
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinFinWait1ProcRowOk.EcnCong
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
import TcpLayer.Lemmas.Data.General.Go.Bare
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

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

/-- **`ProcRowOk` for the in-order `<FIN>` (text or none, `c'.recv.fin = true`) on `FinWait1`**, past our SYN or at SND.UNA = ISS
(a CLOSE in SYN-RECEIVED), where the arrival is the ACK of our SYN (`peerFin_adv_of_syn_unacked`;
its `snd_sync` is `go_snd_sync_syn`, its crossing check reads `RowReads.shift_off`, and the old log
holds no congestion record for `ecn_sync`) (`FinWait1 → Closing`, or `→ TimeWait` when the ACK also
covers our FIN): assembled through
`peerFin_procRowOk_of_match`. Our sent FIN is in flight (`close_fin_flight`); the state, its
TIME-WAIT entry and timer come from `TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync`; `retrans_sync` and
`retrans_timer_ge_lastSend` hold at `TimeWait` through `SND.UNA = SND.MAX`; `AdvReactionOk` and
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync` are proved on a non-advancing ACK and
on an advancing one (from the ACK stage, in CLOSING and in TIME-WAIT; at SND.UNA = ISS as on
CLOSING, `close_go_rto_sync_synack`). `cong_sync` at SND.UNA = ISS is `synRecv_go_cong_sync`
(the old log holds no congestion record; the ACK takes no SACK entry, `peerFin_fw1_iss_ack`).
The rest is `hleaf`: the reaction, `cong_sync` past our SYN and `ecn_sync` on an ACK of nothing new;
the zero-window probe reading (`proc_zwp`), `retrans_sync` and `retrans_timer_ge_lastSend` at
`Closing` come from the ACK stage, which keeps its row while our FIN is unacknowledged. -/
theorem peerFin_finWait1_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw1 : c.state = .FinWait1)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (htaken : c'.recv.fin = true)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hready : (established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf (runsLaw laws) c sg.stamps ack tv))]) ||
      ((peerSyn inc.proto).isSome && (ourFinSeq inc.proto).isSome)) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let samp := sampOf (runsLaw laws) c sg.stamps ack tv
      let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
          x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt)) ∧
      (¬ (c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val) →
        ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed) rs) ∧
      (c.send.iss.val < c.send.una.val →
        Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc')) :
    let samp := sampOf (runsLaw laws) c sg.stamps ack tv
    let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by
      have := env.next_lim; have : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
      omega))
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (Or.inr (Or.inl hfw1))
      (by rw [hcs_nm]; simp) hmatch0
  -- Past our SYN, or at SND.UNA = ISS (a CLOSE in SYN-RECEIVED), where the arrival is the ACK of
  -- our SYN (`peerFin_adv_of_syn_unacked`).
  have hsa : c.send.iss.val < c.send.una.val ∨ c.send.una = c.send.iss := by
    by_cases hui : c.send.una = c.send.iss
    · exact Or.inr hui
    · left
      have := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      omega
  -- The log after the receive is established past our SYN or on the ACK of it
  -- (`peerFin_est_after_of_syn_adv`); at SND.UNA = ISS an ACK of nothing new leaves it
  -- unestablished (`peerFin_synAcked_false_of_syn_nonadv`): FIN-WAIT-1 entered by a CLOSE in
  -- SYN-RECEIVED, where the FIN is taken on the peer's SYN and our FIN (`receiveArrival`).
  have hestAfterOf : ¬ (c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val) →
      established inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process
        (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true := by
    intro hn
    by_cases hui : c.send.una = c.send.iss
    · exact peerFin_est_after_of_syn_adv hmatch0 env hft hiss_max hui hseg hsyn hack hgo hlift
        (Classical.byContradiction fun h => hn ⟨hui, h⟩)
    · exact peerFin_est_after_of_una_ne hmatch0 env hft hsyn hui
  -- At SND.UNA = ISS on an ACK of nothing new the ACK check runs `accept_ack` alone
  -- (`fw1_iss_quiet_ack`): it keeps the recovery state and starts no CUBIC epoch.
  have hissQuiet : c.send.una = c.send.iss → ¬ c.send.una.val < ack.val →
      c2.congestion.recovery = c.congestion.recovery ∧ c.congestion.recovery ≠ .Fast ∧
      (c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) := fun hui hadv => by
    obtain ⟨-, -, -, hnf, hkept, hep⟩ := TcpLayerTopDataArriveQuietResidual.fw1_iss_quiet_ack hR
      hRows hslot hcs_nm hmatch0 hrec env (Or.inr (Or.inl hfw1)) hui hseg
      (peerFin_noadv_of_le env hseg hlift (Nat.le_of_not_lt hadv)) hgo
    exact ⟨hkept, hnf, hep⟩
  obtain ⟨hreact_or, hstep, hcongPast⟩ := hleaf
  obtain ⟨hrs_all, hpin, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ¬ c.send.una.val < ack.val →
      ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false := fun _ e he => (hrs_all e he).2
  have hpinE := fun (hA : c.send.una.val < ack.val) (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hA) (hpinE0 hE).2
  clear hrs_all hpinE0
  generalize hrsDef : pinReaction c c2 c' ack sg c.now.val = rs at hstep hcongPast hrs hrs_nortt hpin hpinE
  generalize hcrDef : pinCwndRed c c2 ack sg = emitCwndRed at hreact_or hstep hcongPast hpin hpinE
  generalize hocDef : pinCong c c2 c' ack = optCong at hreact_or hstep hcongPast hpin hpinE
  let samp := sampOf (runsLaw laws) c sg.stamps ack tv
  let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log) x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) := by
    rcases hreact_or with ⟨hnadv, rfl, rfl⟩ | hr
    · have hs0 : samp = none := by unfold samp sampOf; simp [hnadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hnadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      rw [hx0, hr0]
      exact peerFin_nonAdv_advReactionOk_urg hmatch0 env hft hiss_max hseg hack hgo hlift hnadv _
    · exact hr
  refine ⟨optCong, emitCwndRed, rs, hreact_full, hrs, ?_⟩
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  -- our sent FIN is the last octet and not yet acknowledged
  have hflight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
    (Or.inr (Or.inr hfw1))
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', _, hearly0, hrep', hgen, _, _, _, hnow', _, _, hbuf_k⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
  have hrfin' : c'.recv.fin = true := htaken
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrq, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
      samp hready
  obtain ⟨hring_in, hearly_cap_in, hearly_runs_in, -, hirs_in, hedge_in, hnext_ge_in,
      hnext_le_in⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_ring hRows hslot hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  obtain ⟨hcl_tw, hst_sync, hTW, hcl_fin, hcl_nacked⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_finWait1_in_order_state_sync hRows hslot
      hmatch0 env hfw1 hiss_max hflight hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes
      hchecks hgo hrun htaken samp hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack_le, hack_arm, htw_kao', hon_pr, hpa_eq⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inl hfw1))
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
      htaken (fun h2 => by rw [hfw1] at h2; cases h2)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hnss' : c'.state ≠ .SynSent := by
    rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- SND.UNA after the ACK check
  obtain ⟨ack1, hlift1, hlo1, hhi1⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift1
  have hack1 : ack1 = ack := (TcpLayerArrive.ok_inj hlift1).symm
  rw [hack1] at hlo1 hhi1
  have hun2' := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift hgo).una_after
  have huna_syn : c.send.una.val < ack.val → c'.send.una = ack := fun hadv => by
    rw [htk.send, hun2']; simp [hadv]
  have k_una0 : ¬ c.send.una.val < ack.val → c'.send.una = c.send.una := fun hadv => by
    rw [htk.send, hun2']; simp [hadv]
  -- The reaction of an ACK of nothing new at SND.UNA = ISS is empty: no SACK entry and no
  -- ECN-Echo cut (`not_eceCut_of_una_iss`), the recovery state kept, no cwnd change
  -- (`same_ack_no_eceCut_not_fast_quietReaction_nil_tail`).
  have hntw_iss : c.send.una = c.send.iss → ¬ c.send.una.val < ack.val → c'.state ≠ .TimeWait := by
    intro hui hadv htw
    have hum := (hTW htw).2.2
    have h1 := congrArg UScalar.val hum
    rw [k_una0 hadv, g_max] at h1
    have := congrArg UScalar.val hui
    omega
  have hstep' : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt
        (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed) rs := by
    by_cases hq : c.send.una = c.send.iss ∧ ¬ c.send.una.val < ack.val
    · obtain ⟨hui, hadv⟩ := hq
      have huiv := congrArg UScalar.val hui
      obtain ⟨hkept, hnf, -⟩ := hissQuiet hui hadv
      have hnE : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun hE =>
        hnf (hkept ▸ hE.1)
      have hnoadv := peerFin_noadv_of_le env hseg hlift (Nat.le_of_not_lt hadv)
      obtain ⟨_, posLift, posUnadv, -⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := Or.inr (Or.inl hfw1)
      have hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg :=
        TcpLayerTopDataGeneralGoTakesText.textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0
          (fun a ha => by
            rw [hlift] at ha
            obtain rfl := TcpLayerArrive.ok_inj ha
            exact hadv)
      have est2 : c2.state = c.state :=
        (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env ht hgo
          posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
      have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
      have tecn := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
        (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
      have hnil : pinReaction c c2 c' ack sg c.now.val = [] := by
        unfold pinReaction
        rw [ite_eq_right hnE, ite_eq_right hadv]
        exact TcpLayerTopDataArriveQuietResidual.same_ack_no_eceCut_not_fast_quietReaction_nil_tail
          (x := x) (bufLaw laws) (runsLaw laws) c.now.val env hseg hgo ht hkf1 hnoadv htk.send
          htk.congestion htk.agreed tecn (hntw_t (hntw_iss hui hadv)).1 est2
          (TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss huiv)
          (fun _ h => by have := h.2.2.2.1; omega) hkept hnf
      rw [← hrsDef, hnil]
      exact TcpLayerTopDataGeneralGoReact.reactionStep_nil _ _ _ _ _ _
    · exact hstep hq
  refine ⟨hstep', ?_⟩
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    rcases hsa with hiu | hui
    · have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
        (Or.inr (Or.inl hfw1)) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
      rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
      exact h0
    · -- the ACK of our SYN (`go_snd_sync_syn`), with the send shift in force read off the log
      -- (`snd_shift_now`, `RowReads.shift_off`)
      have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
      obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
        (List.mem_of_getLast? hlast)
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
      have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
        TcpLayerTopSndShift.snd_shift_now hR hlast hmatch0 hft
          (by rw [hfw1]; intro h0; cases h0)
          (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized het0.2.2.2.2.1
            hmatch0.not_ended hph)
          (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph) hrec.records.2.1.shift_off
      by_cases hadv : c.send.una.val < ack.val
      · exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (es := es)
          env hmatch0 hft hui hiss_max hshift hseg hsyn hack rfl rfl hgo htk.send hes
          (by rw [huna_syn hadv]; exact hadv) hft' hlt
      · -- an ACK of nothing new: SND.UNA and IRS stay (`go_snd_sync_open`)
        have h0 := go_snd_sync_open (bufLaw laws) (runsLaw laws) (c' := c') (x := x) (m := m)
          env hmatch0 hft (by rw [hfw1]; intro h1; cases h1)
          (Or.inr ⟨k_una0 hadv, hirs_in⟩) hshift hseg hsyn hack rfl rfl hgo htk.send hft' hlt
        rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
          TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
        exact h0
  -- The advancing ACK past our SYN: `rto_sync` from the run's own sample, `last_send_rto`,
  -- `karn_sync` and `urgent_sync` from the ACK stage, as on CLOSE-WAIT
  -- (`peerFin_closeWait_dup_procRowOk`). The ACK stage leaves its row (CLOSING) or, when this
  -- ACK covers our FIN, moves it to FIN-WAIT-2 keeping its send state, RTT state and Karn
  -- marker (`peerFin_est_adv_ack_stage`); the acknowledged offset of the old log is
  -- SND.UNA - ISS - 1 with our FIN queued, unsent or sent and unacknowledged.
  have hadv_rto := peerFin_fw1_adv_rto hrel hR hRows hNB hslot hfw1 hfresh hnoKept hcs_nm hmatch0 hrec env hnow hseg hnet hverd hrst hsyn hack hfin hbytes htaken hchecks hgo hrun hlift htv hready optCong emitCwndRed rs hrsDef hcrDef hocDef hsnd
  have hrlku :
      Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · exact hadv_rto hadv
    · -- an ACK that moves nothing: past our SYN the log is established before and after; at
      -- SND.UNA = ISS it stays unestablished (`peerFin_synAcked_false_of_syn_nonadv`)
      have hs0 : samp = none := by unfold samp sampOf; simp [hadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hestC : (established inc.agreed inc.proto = true ∧ established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true) ∨
          (sndState inc.agreed
            (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)])).synAcked = false := by
        rcases hsa with hiu | hui
        · left
          have hss0 := hmatch0.snd_sync hft hiss_max
          refine ⟨by unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl, ?_⟩
          exact peerFin_est_after_of_una_ne hmatch0 env hft hsyn
            (fun h => by have := congrArg UScalar.val h; omega)
        · exact Or.inr (peerFin_synAcked_false_of_syn_nonadv hmatch0 env hft hiss_max hui hseg hack
            hgo hlift hadv)
      rw [hx0]
      exact peerFin_nonAdv_rto_last_karn_urgent_gen (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
        (m := m) (bts := bts) hRows hslot hopen hmatch0 env hseg hack (Or.inl hfin) hgo htk hlift hadv
        hiss_max hestC hes hes_nortt hrec.records.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn
    hack hfin hverd hbytes hchecks hgo hrun htaken hst'3
    (arv.ce && ecnOn c) [] samp hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have hclosing_of : c'.state ≠ .TimeWait → c'.state = .Closing := fun hntw =>
    hcl_tw.resolve_right hntw
  -- The zero-window probe answer out of TIME-WAIT (RFC 9293 section 3.8.6.1), as on CLOSE-WAIT
  -- (`proc_zwp`).
  -- At SND.UNA = ISS no zero-window probe was seen (`RowReads.syn_unseen`), so no effective probe
  -- was sent (`ProbeSync`) and the ACK answers none (`arrive_ack_with_probe_answer_spec`).
  have hunseen_iss : c.send.una = c.send.iss → c.retrans.probe_seen = false := fun hui =>
    hrec.records.2.1.syn_unseen (by rw [hfw1]; intro h0; cases h0) hft hui
  have hprobe_iss : c.send.una = c.send.iss → c'.probe_answered = .No := by
    intro hui
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨hans2, -, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl hgo
    rw [hpa_eq]
    rcases hans2 with h0 | ⟨-, h0⟩
    · rw [h0]; exact hmatch0.syn_probe_unanswered hft hui
    · rw [hunseen_iss hui] at h0; cases h0
  have hzwp_open : c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true) := by
    intro hntw
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by
      rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    by_cases hiu' : c'.send.iss.val < c'.send.una.val
    swap
    · -- SND.UNA = ISS: no probe was sent before our SYN is acknowledged
      have hui : c.send.una = c.send.iss := by
        have := congrArg UScalar.val g_iss
        have := g_uge
        have := env.iss_le_una
        exact UScalar.eq_of_val_eq (by omega)
      have hnone : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto = false := by
        cases he : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto
        · rfl
        · have := (hrec.records.2.1.probe_sync hft).1.mpr he
          rw [hunseen_iss hui] at this; cases this
      rw [hnone, Bool.and_false]
      constructor
      · rintro ⟨-, hy⟩
        rw [hprobe_iss hui] at hy; cases hy
      · intro h; cases h
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.records.2.1.probe_sync hft hwnd hntw
  have halive' : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩)
      (TcpLayerTopDataGeneralGo.go_forgets_keep_alive hseg hrst hsyn hack hchecks hgo hrun)
      hzwp_open
  have hmono_rn : c.recv.next.val ≤ c'.recv.next.val := hnext_ge_in
  have hcap_rn : c'.recv.next.val ≤ c.recv.edge.val := hnext_le_in
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact peerFin_bare_owed_sync hmatch0 env hft hgo htk
        (fun h => by
          have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
          have := congrArg UScalar.val h; omega)
        rfl hverd hes hack_owed' hmono_rn hcap_rn hedge'
    · -- At SND.UNA = ISS the old log is synchronized (`phase_eq`) but not established, so it holds
      -- our FIN (`phase`), and a log with our FIN owes no <SYN,ACK> (`RowReads.synack_head`).
      have hnoSynAck : Reply.synAck ∉ owedReplies inc.agreed inc.proto := by
        intro hown
        have hnone := TcpLayerTopRowSynUnacked.SynAckHeadLog.before_fin
          (hrec.records.2.1.synack_head hft (by rw [hfw1]; intro h0; cases h0)) hown
        have hph : phase inc.agreed inc.proto = .synchronized := by
          rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
        have hnest : established inc.agreed inc.proto = false := by
          have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
          unfold established; rw [hsa0, hui]; simp
        unfold phase at hph
        rw [hnest, hnone] at hph
        simp only [Bool.false_or, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at hph
        split_ifs at hph
      intro _ r hr
      obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x rfl hverd env.phase hmatch0.not_ended
      change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
      rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ (cwndOnly_proj hes),
        howed] at hr
      rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _, hsendA⟩ | ⟨rfl, -⟩
      · refine Or.inl ⟨n, rfl, hack_owed',
          (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).1, ?_⟩
        rw [hedge']
        exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).2
      · exact Or.inr (Or.inl ⟨rfl, hack_owed',
          TcpLayerTopCloseArrivePeerFinAckDataKept.peerFin_ackData_kept (bufLaw laws) (runsLaw laws)
            env hgo htk hsendA⟩)
      · exact absurd hr hnoSynAck
  -- At CLOSING (our FIN unacknowledged, so the ACK stage keeps its row): `retrans_sync` and
  -- `retrans_timer_ge_lastSend` as on CLOSE-WAIT (`peerFin_closeWait_dup_procRowOk`): on an ACK
  -- of new data from the ACK stage (`advancing_ack_retrans_sync`, `advancing_ack_retrans_timer`);
  -- on an ACK of nothing new the same-ACK walk and the stage's kept-or-armed timer.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hclose_rt := peerFin_fw1_close_rt hR hRows hNB hslot hfw1 hfresh hnoKept hcs_nm hmatch0 env hseg hverd hrst hsyn hack hfin hbytes htaken hchecks hgo hrun hlift hready (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) optCong emitCwndRed rs hrsDef hcrDef hocDef hsnd hadv_rto htime
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).1
    · have hum' := (hTW htw).2.2
      exact fun _ hlt => by rw [hum'] at hlt; omega
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).2
    · have hum' := (hTW htw).2.2
      exact fun _ _ hlt => by rw [hum'] at hlt; omega
  have hrecv' := TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg
    hrst hsyn hack hfin hverd hbytes hdata hgo hrun htaken samp hready hes
  have hsamp_ok := TcpLayerTopDataGeneralGoRttInputs.open_ts_sample hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv bts (arv.ce && ecnOn c) []
  -- At SND.UNA = ISS the old log is not established and holds no congestion record
  -- (`congestionNow_none_of_not_established`).
  have hcongNone : c.send.una = c.send.iss → congestionNow (entries inc.log) = none := by
    intro hui
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
      unfold established; rw [hsa0, hui]; simp
    have h0 := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr0.congestion_records hnest (entries inc.log).length
    rwa [List.take_length] at h0
  -- `ecn_sync` (S3): read from the run on an advancing ACK, in and outside a SACK entry into recovery.
  obtain ⟨hecn', hcong', hsynEpoch⟩ := peerFin_fw1_ecn_cong_epoch (now := now) hrel hR hRows hNB hslot hfw1 hfresh hnoKept hcs_nm hmatch0 hrec env hseg hnet hverd hrst hsyn hack hfin hbytes htaken hchecks hgo hrun hlift hready optCong emitCwndRed rs hrsDef hcrDef hocDef hsnd hcongPast hadv_rto hcongNone
  obtain ⟨hurgOk, hurgNew, -, -⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent
    (bts := bts) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hseg hrst hsyn hack hfin hverd
    hbytes hchecks hgo hrun htaken (arv.ce && ecnOn c) [] samp
  have hmatch' := peerFin_rowMatchesInc_arm (shiftOff := hrec.records.2.1.shift_off) (hbare := TcpLayerGoReply.emptyOutside_fin hfin)
      (hsc := by
      -- `stream_closed`: the pinned reaction (`sc_pin`) past our SYN; at SND.UNA = ISS the log
      -- has no congestion state (`sc_noCong_kept`)
      dsimp only
      rw [← hrsDef, ← hcrDef, ← hocDef]
      have hntwK : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
      have hnsrK : c.state ≠ .SynReceived := by rw [hfw1]; intro h0; cases h0
      have hnclK : c.state ≠ .Closing := by rw [hfw1]; intro h0; cases h0
      have hnssK : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
      have hss0K := hmatch0.snd_sync hft hiss_max
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      rcases hsa with hiuK | huiK
      · have hestK : established inc.agreed inc.proto = true := by
          unfold established; rw [env.peer_syn, hss0K.2.2.2.1, decide_eq_true hiuK]; rfl
        have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
        exact TcpLayerTopStreamClosedPeerFin.sc_pin
          (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))
          env hmatch0 hrec.records.2.1 hft hntwK hnsrK hnclK hnssK hestK hiuK hseg
          (Or.inr (TcpLayerTopStreamClosedPeerFin.fin_u8_of hseg hfin)) hgo hlift hhi0
          (fun hadv => by
            rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0K.1]; rfl) hseg
              hack hgo hlift]
            exact decide_eq_true hadv)
          htk.congestion
          (TcpLayerTopStreamClosedPeerFin.ru_of_tail (peerFin_tail_ecn env hseg hrst hsyn hack
            hverd hchecks hgo hrun (by rw [hrecv2]; exact env.next_lim)
            (by rw [← htk.reopen]; exact hftw)))
          (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0
            hft hestK hF) _ _ _
          (fun hadv => by unfold optRtt rttOf; simp [hadv])
      · have hnestK : established inc.agreed inc.proto = false := by
          unfold established; rw [hss0K.2.2.2.1, huiK]; simp
        have hmemK : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
        obtain ⟨_, -, -, htrK⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmemK
        by_cases hadv : c.send.una.val < ack.val
        · -- the ACK of our SYN: no SACK entry (`peerFin_fw1_iss_ack`), no ECN-Echo cut at
          -- SND.UNA = ISS, so the burst's one record (`sc_burst_noCong`)
          have hnEn : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack := fun hE =>
            (peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 huiK hgo hlift hpos hlo0 hhi0
              hadv).2.2.2.1 hE.1
          have hnc : ¬ TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg :=
            TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val huiK)
          obtain ⟨hcg, hcr, hpr⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack)
            (sg := sg) (t := c.now.val)).2.1 hadv hnEn
          rw [hcg, hcr, hpr, decide_eq_false hnc]
          exact TcpLayerTopStreamClosedRxCut.sc_burst_noCong
            (TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
              htrK.congestion_records hnestK)
            (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hntwK) hnestK
        · obtain ⟨hoc, hoe⟩ := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
            (t := c.now.val)).2.2.2 hadv
          rw [hoc, hoe, show optRtt = none by unfold optRtt rttOf; simp [hadv]]
          refine TcpLayerTopStreamClosedPeerFin.sc_noCong_kept (c := c) (c' := c')
            (TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
              htrK.congestion_records hnestK)
            (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hntwK) hnestK ?_
          unfold pinReaction
          split
          · exact Or.inr (Or.inr ⟨_, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, rfl⟩)) (r := r_evs) (hrecv_move := ⟨hnext_ge_in, hedge_in⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible (mem := mem) (laws := laws) hRows hslot hopen hmatch0 env offers
      (fun hfw1' hu =>
        TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.records.2.1 hfw1' hu))
    hurgOk hurgNew
    hreact_full hrs hstep' hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' hunack_le
    (peerFin_ackArm_of_tw (fun htw => (hTW htw).1.ack) hack_arm) (fun htw => (hTW htw).1.retransmit)
    htw_kao' (fun htw => (hTW htw).2.2) hcl_fin
    (fun hui' => hprobe_iss (by
      have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; have := g_uge
      have := env.iss_le_una
      exact UScalar.eq_of_val_eq (by omega)))
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hrlku.2.2.2.1, halive', hretrans', hrlku.1, hrt_ge', hrlku.2.1, hrlku.2.2.1⟩
    (by
      intro hiu' hact _
      rw [← hrsDef, ← hocDef]
      exact pin_single (fun hA hE => by
        have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env (open_data_state6 hopen) hiu' hgo hlift hA hE
        rw [← htk.cc, hact] at h0
        cases h0))
    hsynEpoch
  have hearly_rows := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_rows hRows hslot hmatch0 env (Or.inr (Or.inl hfw1))
    hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  have htw_ex : c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    intro htw
    have htw_cw : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoTimers.twAnchor_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) (cwndOnly_proj hes)
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw]
    exact (hTW htw).2.1
  refine ⟨?_, hrlku.2.2.2.2,
    (fun t y h => pinReaction_loss_una c c2 c' ack sg c.now.val t y (by rwa [hrsDef]))⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' hrep' hring_in
    hearly_cap_in hearly_runs_in hirs_in hedge_in hnext_ge_in
    hnext_le_in
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h0 => by rcases h0 with h0 | h0 <;> rcases hcl_tw with h1 | h1 <;>
        rw [h1] at h0 <;> cases h0),
      (fun hui' => by
        rcases hcl_tw with h1 | h1
        · exact Or.inr (Or.inr (Or.inr h1))
        · exfalso
          have hum := (hTW h1).2.2
          have h2 := congrArg UScalar.val hum
          have h3 := congrArg UScalar.val hui'
          have h4 := congrArg UScalar.val g_iss
          have h5 := congrArg UScalar.val g_max
          omega)⟩)
    hrto_fl hpers_fl htw_ex
    (fun hntw => ⟨(hntw_t hntw).2.2.2.1, (hntw_t hntw).2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk (by rcases hcl_tw with h | h <;> rw [h] <;> nofun)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi hrlo
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end c2 sg _)
      (fun hntw => (hntw_t hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))

end PerSlice

#print axioms peerFin_finWait1_procRowOk

end TcpLayerTopCloseArrivePeerFinResidual
