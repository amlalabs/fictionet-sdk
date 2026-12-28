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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Fin.Log
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.Kept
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
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AdvancingAckUrgentSync
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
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
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Go.Bare
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

/-! # TcpLayerTopCloseArrivePeerFinResidual: ESTABLISHED bare in-order FIN on an advancing ACK: ProcRowOk -/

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

/-- **Discharged `Established → CloseWait` advancing-ACK in-order `<FIN>` (text or none, `c'.recv.fin = true`) `ProcRowOk`**:
discharges ALL 34 outer `ProcRowOk` fields + **55/59 `RowMatchesInc` fields** (`urgent_sync`,
`retrans_sync`, `last_send_rto`, `retrans_timer_ge_lastSend` from `rto_sync`, `alive_sync` from
`hpr_off` + `hzwp`, `owed_sync` from the owed ACK's serial window, `ts_sync`, all 5 receive
fields, `snd_sync`, `state_sync`, `no_pending_obl`), and `ecn_sync` in and outside a SACK entry into
recovery (`peerFin_adv_ecn_sync`, `peerFin_entry_ecn_sync`, with the leaf's witnesses fixed there),
`rto_sync` from the run's own sample (`advancing_ack_rto_sync`) and `karn_sync` from the ACK
stage's marker (`advancing_ack_karn_received`, or cleared by the sample), leaving only
`AdvReactionOk`, `ReactionStep`, `cong_sync`, and `hpr_off` (`hzwp` from `proc_zwp`). -/
theorem peerFin_est_bare_adv_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established) (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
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
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf (runsLaw laws) c sg.stamps ack tv))]) = true)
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
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        x m optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed) rs ∧
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc') :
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
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  obtain ⟨hreact, hstep, hcong'⟩ := hleaf
  obtain ⟨hrs_all, hpin0, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hpin := hpin0 hadv
  have hpinE := fun (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hadv) (hpinE0 hE).2
  clear hpin0 hpinE0
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false :=
    fun e he => (hrs_all e he).2
  clear hrs_all
  have hsingle0 : c'.cc = c2.cc → c.send.iss.val < c.send.una.val →
      c'.cc.cubic.epoch_active = true → ∀ (t : Nat) (o u : Option Nat),
      ((burstEs t o u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
        pinReaction c c2 c' ack sg c.now.val).filter Entry.isCongestion).length ≤ 1 :=
    fun hcc hiu' hact _ _ _ => pin_single (fun hA hE => by
      have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env (open_data_state6 hopen) hiu' hgo hlift hA hE
      rw [← hcc, hact] at h0
      cases h0)
  generalize lossReactions : pinReaction c c2 c' ack sg c.now.val = rs at hstep hcong' hrs hrs_nortt hpin hpinE hsingle0
  generalize pinCwndRed c c2 ack sg = emitCwndRed at hreact hstep hcong' hpin hpinE hsingle0
  generalize pinCong c c2 c' ack = optCong at hreact hstep hcong' hpin hpinE hsingle0
  refine ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, ?_⟩
  let samp := sampOf (runsLaw laws) c sg.stamps ack tv
  let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  let es2 : List (Entry Msg) :=
    TcpLayerTopDataProcBurst.optEntry (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
      (fun n => Entry.report x.t (.urgent n)) ++
    TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
    TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
  let es := burstEs x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
    simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
  have hes2_eq : es2 = burstEs x.t none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) optCong emitCwndRed ++ rs := by
    simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
  have hes2_react : ∀ e ∈ es2, ReactEntry e := by
    rw [hes2_eq]; exact burstEs_react hrs
  have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
    rw [hes2_eq]; exact burstEs_nortt hrs_nortt
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', _, hearly0, hrep', hgen, hends', _, _, hnow', _, _, hbuf_k⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
  have hrfin' : c'.recv.fin = true := htaken
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrq, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_log hRows hslot hmatch0 env (Or.inl hest)
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun htaken
      samp (Bool.or_eq_true_iff.mpr (Or.inl hready))
  obtain ⟨hring_in, hearly_cap_in, hearly_runs_in, -, hirs_in, hedge_in, hnext_ge_in,
      hnext_le_in⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_ring hRows hslot hmatch0 env (Or.inl hest)
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  obtain ⟨hcw_st, _, _, _, hst_sync, _, _⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_est_in_order_state_sync hrel hR hRows hslot
      hcs_nm hmatch0 env hest hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks
      hgo hrun htaken samp hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack_le, hack_arm, htw_kao', hon_pr, hpa_eq⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inl hest)
      hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hchecks hgo hrun
      htaken (fun h => by rw [hest] at h; cases h)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun _ hs => by rw [hfin_none] at hs; cases hs
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  -- Extract ACK-stage `AdvanceUnaTimers` facts via `peerFin_est_adv_ack_stage`!
  obtain ⟨huna2, hurg2, r_rt, r_lt, r_uact, r_probe, -⟩ :=
    peerFin_est_adv_ack_stage env (Or.inl (by simp [hfin_none])) hlift hadv hack_le hgo
  have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
  -- The ACK stage's sample and Karn marker, kept by the `<FIN>` tail (`FinTailKeep`).
  obtain ⟨-, -, -, -, -, -, -, -, hagr2, -, hobs⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback (row := c2)
      (bufLaw laws) (runsLaw laws) env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hgo hlift hadv rfl
  -- `rto_sync`: the run's own sample (`rttOf`), then reactions without a sample
  -- (`advancing_ack_rto_sync`); the containment is the old row's `RowRecovery.rto_est_sync`.
  obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) ∧
        TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg.stamps c.incarnation.send.una ack c'.rtt env.rtt_valid := by
      rw [htk.rtt]; exact (hobs hiu).2
    rw [hes_split]
    refine And.imp id (fun h _ => h) ?_
    exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
      (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
      hmatch0 hft hestL hready hes2_react hes2_nortt observed env.clock_far htv
      (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
      (hNB.rtt_min_floor at_ c hslot).2 (hrec.records.1.rto_est_sync hft))
  -- `karn_sync` (RFC 6298 section 3): a marker the run clears with Timestamps off is covered by
  -- this ACK, so the run takes its sample, the first reaction entry; otherwise the marker and its
  -- history are the old row's (`advancing_ack_karn_received`), as `close_go_karn_sync_adv`.
  have hkarn' : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · have hoffc : c.agreed.stamps = .Off := by rw [← hagr2, ← htk.agreed]; exact hcl.1
      have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) ack env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 (Or.inl hest) hiu hadv hack_le hlift hgo
      have hcov : c.karn.seq.val ≤ ack.val := by
        by_contra hlt
        have h1 : c'.karn.active = true := by
          rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
        rw [hcl.2.1] at h1; cases h1
      have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
        intro ev hev te hte
        have h1 := hrel.clock_inv.host_time_le ev hev te hte
        have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
          rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
        rw [hnow]; omega
      have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
        TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
          (by rw [hcs_nm]; simp)
      obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
      have hsent : c.karn.sent_at.val ≤ c.now.val := by
        rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
      have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (lwE := runsLaw laws)
        (stamps := sg.stamps) hadv htv tv htv
      rw [TcpLayerTopCloseArriveAckSpec.ackRttSample_of_karn _ _ hcl.2.2 hcov hsent, Option.map_some] at hsome
      obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
      exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
        hcl.2.1 hes (j := 0) (t := x.t) (delay := d) (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
    · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
        (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
        (Nat.le_of_lt hadv) g_max (by rw [htk.agreed, hagr2])
        (fun h1 h2 => by
          cases h3 : c.karn.active
          · rfl
          · exact absurd ⟨h1, h2, h3⟩ hcl)
        hes
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inl hest) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd (by rw [hcw_st]; trivial) (by rw [g_iss, g_max]; exact hiss_max)).2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
      huna_eq] at h1
    exact h1
  -- `urgent_sync` (unconditional via `advancing_ack_urgent_sync`)
  have hurg' : Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync htr0 hmatch0 hft (Or.inl hfin_none)
      env.iss_le_una env.una_le_max env.flight_le (hRows.send_max_le_buf at_ c hslot hft) hiu hadv
      hack_le huna_rx hes g_iss (by rw [htk.send_cold]; exact hurg2)
      (by rw [htk.send_cold]; exact r_uact)
  have hearly_rows := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_early_rows hRows hslot hmatch0 env (Or.inl hest)
    hfresh hnoKept hseg hrst hsyn hack hfin hverd hbytes hgo hrun htaken
  -- `retrans_sync` (unconditional via `advancing_ack_retrans_sync` when `ack < max`, vacuous when `ack = max`)
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hlt_m : ack.val < c.send.max.val
    · obtain ⟨hru, hrr1⟩ := r_lt hlt_m
      have hmoved : ((sndState inc.agreed inc.proto).una !=
          (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
        have h1 : acksNew inc.agreed inc.proto x = true := by
          rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg hack hgo hlift]
          exact decide_eq_true hadv
        unfold acksNew at h1
        rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
        simp only [bne_iff_ne, ne_eq]
        intro heq; rw [heq] at h1; omega
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
        (by rw [g_iss, huna_eq]; omega)
        (by rw [g_max, huna_eq]; have := env.flight_le; omega)
        hntw' hack rfl
        (by rw [htk.retrans, hru]; rfl)
        (by rw [htk.retrans]; exact hrr1)
        (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
    · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
  -- `last_send_rto` (unconditional via `advancing_ack_last_send_rto`)
  have hstill : ∀ z, outstanding (sndState inc.agreed
      (procInc inc (Entry.received x m :: (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
      outstanding (sndState inc.agreed inc.proto) z = true := by
    intro z hz
    rw [proto_procInc] at hz
    have hws' : CwndOnly (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
      rw [← hes_split]; exact cwndOnly_proj hes
    rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
    have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss ∧
        (sndState inc.agreed (inc.proto ++ [.received x])).nxt = (sndState inc.agreed inc.proto).nxt :=
      ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack (by rw [hss0.1]; rfl)).2.1,
       (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack (by rw [hss0.1]; rfl)).2.2⟩
    unfold outstanding at hz ⊢
    obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
    rw [hss_r.1] at his
    rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
    rw [hss0.2.1, hss0.2.2.1]
    exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hack_le env.flight_le hin⟩
  have hlast' : Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rw [hes_split]
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hready hes2_react
      hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
  -- `retrans_timer_ge_lastSend` (unconditional from `hrto'` via `advancing_ack_retrans_timer`)
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    have hrto_le : (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
        (entries (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
      rw [← hes_split]; exact (hrto' (by rw [hcw_st]; trivial)).1
    have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
        lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) (UInt32.ofNat c'.send.una.val) =
          some (t0, r0) →
        r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
      intro _ hlt t0 r0 hls
      have hout0 : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c'.send.una.val) = true := by
        unfold outstanding
        rw [hss0.2.1, hss0.2.2.1, huna_eq]
        rw [huna_eq, g_max] at hlt
        exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
          inRange32_of_lt_of_le hadv hlt env.flight_le⟩
      exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
    have htimer_disj : c'.timers.retransmit = seq.FAR ∨
        (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c')).val ≤
          c'.timers.retransmit.val ∨
        c'.send.una = c'.send.max := by
      have hrt_eq : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
      have hrtt_eq : c'.rtt = c2.rtt := htk.rtt
      rcases r_rt with h1 | h2 | hfull
      · exact Or.inl (hrt_eq.trans h1)
      · exact Or.inr (Or.inl (by rw [hrt_eq]; simpa [TcpEffect.rtoMs, hrtt_eq] using h2))
      · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
    rw [hes_split]
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hready hes2_react
      hes2_nortt htime hrto_le hlastRto htimer_disj
  obtain ⟨hts', hpr_off_eq⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hseg hrst hsyn
    hack hfin hverd hbytes hchecks hgo hrun htaken hst'3
    (arv.ce && ecnOn c) [] samp hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  -- The zero-window probe answer (RFC 9293 section 3.8.6.1): from the old row's probe record
  -- (`RowReads.probe_sync`), the ACK stage's answer and the new row's window read against the
  -- log with the receive appended (`proc_zwp`); the receive tail keeps the answer and the window.
  have hzwp : (c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true := by
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw' hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.records.2.1.probe_sync hft hwnd hntw'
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
      (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft hgo htk
      (fun h => by
        have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      hnext_ge_in hnext_le_in
      hedge'
  have hrecv' := TcpLayerTopCloseArrivePeerFinInOrderRecv.peerFin_in_order_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hseg
    hrst hsyn hack hfin hverd hbytes hdata hgo hrun htaken samp (Bool.or_eq_true_iff.mpr (Or.inl hready)) hes
  have hsamp_ok := TcpLayerTopDataGeneralGoRttInputs.open_ts_sample hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv bts (arv.ce && ecnOn c) []
  -- `ecn_sync` (S3): read from the run, in and outside a SACK entry into recovery.
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
      (hrto' (by rw [hcw_st]; trivial)).1
    rw [procInc_entries] at hrto0
    have hlo : c.send.una.val - c.send.max_window.val ≤ ack.val := by omega
    have ackStage :=
      open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
        (hRows.cold_mask_sound _ _ hslot) hlift hgo
    have hst2 := ackStage.state_after
    have hrecv2 := ackStage.recv_kept
    have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
    have hc2tw : c2.state ≠ .TimeWait := by rw [hc2est]; intro h0; cases h0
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
    · obtain ⟨hoc, hoe, hor⟩ := hpinE hent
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
        env hmatch0 (Or.inl hest) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (Or.inl hiu) rfl hcex rfl hlift hadv huna_rx hrb.ecn_off_quiet
        hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
        (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL hF)
    · obtain ⟨hoc, hoe, hor⟩ := hpin hent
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
        env hmatch0 (Or.inl hest) hseg hsyn hgo (fun _ => hc2tw)
        htk.agreed htk.send htk.rtt
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (Or.inl hiu) rfl hcex rfl hlift hadv huna_rx hrb.ecn_off_quiet
        hrb.ecn_may_mark hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
  -- The urgent report of the run (any URG): `peerFin_in_order_urgent`.
  obtain ⟨hurgOk, hurgNew, -, -⟩ := TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_urgent
    (bts := bts) hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hseg hrst hsyn hack hfin hverd
    hbytes hchecks hgo hrun htaken (arv.ce && ecnOn c) [] samp
  have hmatch' := peerFin_rowMatchesInc_arm (shiftOff := hrec.records.2.1.shift_off) (hbare := TcpLayerGoReply.emptyOutside_fin hfin)
      (hsc := by
      -- `stream_closed`: the pinned reaction, with or without the SACK entry
      dsimp only
      have hnsr : c.state ≠ .SynReceived := by rw [hest]; intro h0; cases h0
      have hntw : c.state ≠ .TimeWait := by rw [hest]; intro h0; cases h0
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨hoc, hoe, hor⟩ := hpinE hent
        rw [hoc, hoe, hor]
        exact TcpLayerTopStreamClosedPeerFin.sc_adv_entry
          (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp) env hmatch0
          hrec.records.2.1 hft hntw hnsr hestL hiu hseg hgo hlift hadv hack_le hent htk.congestion
          (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0
            hft hestL hF) _ _ _
      · obtain ⟨hoc, hoe, hor⟩ := hpin hent
        rw [hoc, hoe, hor, List.append_nil]
        exact TcpLayerTopStreamClosedPeerFin.sc_adv_noEntry
          (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp) env hmatch0
          hrec.records.2.1 hft hntw hnsr hestL hiu hseg
          (by
            rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg
              hack hgo hlift]
            exact decide_eq_true hadv)
          hgo hlift hadv hack_le hent htk.congestion _ _ _) (r := r_evs) (hrecv_move := ⟨hnext_ge_in, hedge_in⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hest]; intro h; cases h) hmatch0 env offers)
    hurgOk hurgNew
    hreact hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' hunack_le
    (peerFin_ackArm_of_tw (fun htw => absurd htw hntw') hack_arm) (fun htw => absurd htw hntw')
    htw_kao' (fun htw => absurd htw hntw') (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun hiu' hact => hsingle0 htk.cc hiu' hact _ _ _)
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hest]; trivial)).2 hui with s | s | s | s <;>
        rw [hest] at s <;> cases s)
  refine ⟨?_, hrtoEst',
    (fun t y h => pinReaction_loss_una c c2 c' ack sg c.now.val t y (by rwa [lossReactions]))⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' hrep' hring_in
    hearly_cap_in hearly_runs_in hirs_in hedge_in hnext_ge_in
    hnext_le_in
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl (fun htw => absurd htw hntw')
    (fun _ => ⟨(hntw_t hntw').2.2.2.1, (hntw_t hntw').2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk (by rw [hcw_st]; nofun)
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

#print axioms peerFin_est_bare_adv_procRowOk

end TcpLayerTopCloseArrivePeerFinResidual
