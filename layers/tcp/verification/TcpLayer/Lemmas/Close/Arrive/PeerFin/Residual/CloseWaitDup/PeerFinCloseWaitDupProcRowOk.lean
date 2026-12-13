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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CloseWaitDup.PeerFinCloseWaitDupTsAndProbes
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RecvFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Timers
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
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
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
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
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPin
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.NoRebuilt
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
open TcpLayerTopRowsInvPlus (RowRecords deviceMtu TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Discharged `CloseWait → CloseWait` duplicate `<FIN>` `ProcRowOk`** (`c.recv.fin = true`,
`rxVerd = .accept`): discharges ALL 34 outer `ProcRowOk` fields + **51/59 `RowMatchesInc` fields**
including **100% unconditional `owed_sync`** (not even `hnxt` needed!), `alive_sync` from
`hpr_off` + `hzwp`, `ts_sync`, all 5 receive fields, `snd_sync`, `state_sync`, and
`no_pending_obl` (and on non-advancing ACK, `peerFin_nonAdv_advReactionOk` +
`peerFin_nonAdv_rto_last_karn_urgent` also discharge `AdvReactionOk` on `optCong = none` +
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync` → **55/59**!). -/
theorem peerFin_closeWait_dup_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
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
    (hverd : rxVerd c arv.segment = .accept ∨ rxVerd c arv.segment = .outsideWindow)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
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
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed (inc.own.any Ev.isRebuilt)) ∧
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs ∧
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc') :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
    (open_data_state6 hopen) (by rw [hcs_nm]; simp) hmatch0
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hcw]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hreact_or, hstep, hcong'⟩ := hleaf
  obtain ⟨hrs_all, hpin, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ¬ c.send.una.val < ack.val →
      ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false := fun _ e he => (hrs_all e he).2
  have hpinE := fun (hA : c.send.una.val < ack.val) (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hA) (hpinE0 hE).2
  clear hrs_all hpinE0
  generalize hrsDef : pinReaction c c2 c' ack sg c.now.val = rs at hstep hcong' hrs hrs_nortt hpin hpinE
  generalize hcrDef : pinCwndRed c c2 ack sg = emitCwndRed at hreact_or hstep hcong' hpin hpinE
  generalize hocDef : pinCong c c2 c' ack = optCong at hreact_or hstep hcong' hpin hpinE
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
  let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log) x m optRtt none optCong emitCwndRed (inc.own.any Ev.isRebuilt) := by
    rcases hreact_or with ⟨hnadv, rfl, rfl⟩ | hr
    · have hs0 : samp = none := by unfold samp sampOf; simp [hnadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hnadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] none := by
        simp only [x, hs0]
      rw [hx0, hr0]
      exact peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
    · exact hr
  refine ⟨optCong, emitCwndRed, rs, hreact_full, hrs, hstep, ?_⟩
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  obtain ⟨hcw_st, hrecv', hrep', hbuf_cw, hearly_eq, htk, hgen, _, _, _, hnow', _, _, hrq, _, _, _,
    howes_acc⟩ :=
    peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0 env offers hcw hrfin hseg hrst hsyn
      hack hfin hchecks hgo hrun samp
  have hack_owed' : c'.ack_owed = true := howes_acc.1
  have howes' : c'.owes = true := howes_acc.2
  obtain ⟨hcms', hrt_c2, hrt_ack, _, htw_far, htwf_false, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos,
      hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm', hon_pr,
      hos_eq, hpa_eq⟩ :=
    peerFin_closeWait_dup_timers hRows hNB hslot hcs_nm hmatch0 env hcw hrfin hseg hrst hsyn hack
      hfin hchecks hgo hrun hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hcw_no_fin : activeClose inc.agreed inc.proto = false ∧ ourFinSeq inc.proto = none := by
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h)
    have hpf1 : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    obtain ⟨htw0, hcl0, hla0, hofa0⟩ := hmatch0.state_sync hft
    rw [hcw] at htw0 hcl0 hla0 hofa0
    have hna : activeClose inc.agreed inc.proto = false := by
      cases hac : activeClose inc.agreed inc.proto with
      | false => rfl
      | true => unfold closing at hcl0; simp [hac, hpf1, hofa0] at hcl0
    have hof0 : ourFinSeq inc.proto = none := by
      cases h0 : ourFinSeq inc.proto with
      | none => rfl
      | some fs => unfold lastAck at hla0; simp [hna, h0, hpf1] at hla0
    exact ⟨hna, hof0⟩
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs => by
    have h3 := (hmatch0.fin_sent_iff hft).1 at' hs
    rw [hcw_no_fin.2] at h3; cases h3
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_closeWait_dup_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hRows hslot
      hcs_nm hmatch0 env hcw hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  have hst_sync : StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state := by
    rw [hcw_st]
    have hof : ourFinSeq (inc.proto ++ [.received x]) = none := by
      rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).2.2.2.2.1]
      exact hcw_no_fin.2
    have hna : activeClose inc.agreed (inc.proto ++ [.received x]) = false := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.activeClose_snoc_received_open]; exact hcw_no_fin.1
    have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
      unfold ourFinAcked; rw [hof]
    exact ⟨by unfold timeWait; simp [hna], by unfold closing; simp [hna],
      by unfold lastAck; simp [hof], hofa⟩
  -- The advancing ACK: `rto_sync` from the run's own sample, `last_send_rto` and
  -- `urgent_sync` from the ACK stage, as on ESTABLISHED (`peerFin_est_bare_adv_procRowOk`);
  -- our FIN is not sent in CLOSE-WAIT, so the stage keeps its row (`peerFin_est_adv_ack_stage`).
  have hfin_nq : c.send.fin = .None ∨ c.send.fin = .Queued := by
    cases hf : c.send.fin with
    | None => exact Or.inl rfl
    | Queued => exact Or.inr rfl
    | Sent at' =>
      have h3 := (hmatch0.fin_sent_iff hft).1 at' hf
      rw [hcw_no_fin.2] at h3; cases h3
  -- Every entry of the old log is at or before now (the host clock).
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hadv_rto : c.send.una.val < ack.val →
      Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    intro hadv
    obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift0
    have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
    rw [hack_eq] at hlo0 hhi0
    obtain ⟨huna2, hurg2, r_rt, -, r_uact, -, hobs⟩ :=
      peerFin_est_adv_ack_stage env (Or.inl (by rcases hfin_nq with hf | hf <;> simp [hf])) hlift hadv
        hhi0 hgo
    have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
    have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
        huna_eq] at h1
      exact h1
    have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
      unfold established
      rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1,
        env.peer_syn]
      have hsynA := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.2.2.1
      rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
        proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at hsynA
      rw [hsynA, decide_eq_true (by have := congrArg UScalar.val g_iss; omega)]; rfl
    -- The reaction of an advancing ACK takes no sample: none, or the SACK entry's loss record.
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
    let es2 : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
    have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
      simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
    have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
      simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
    have hes2_react : ∀ e ∈ es2, ReactEntry e := by
      rw [hes2_eq]; exact burstEs_react hrs
    have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
      rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
    obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c)
        c' (procInc inc (Entry.received x m :: es)) ∧
          TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
      have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c sg.stamps ack c'.rtt env.rtt_valid := by
        rw [htk.rtt]; exact (hobs hiu).2
      rw [hes_split]
      refine And.imp id (fun h _ => h) ?_
      exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
        (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hestL hestAfter hes2_react hes2_nortt observed htv
        (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
    have hstill : ∀ z, outstanding (sndState inc.agreed
        (procInc inc (Entry.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
        outstanding (sndState inc.agreed inc.proto) z = true := by
      intro z hz
      rw [proto_procInc] at hz
      have hws' : CwndOnly
          (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
        rw [← hes_split]; exact cwndOnly_proj hes
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
      have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
            (sndState inc.agreed inc.proto).iss ∧
          (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
            (sndState inc.agreed inc.proto).nxt :=
        ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.1,
         (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.2⟩
      unfold outstanding at hz ⊢
      obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
      rw [hss_r.1] at his
      rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
      rw [hss0.2.1, hss0.2.2.1]
      exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hhi0 env.flight_le hin⟩
    have hlast' : Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hestAfter hes2_react
        hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
    have hurg' : Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
      exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync htr0 hmatch0 hft hfin_nq
        env.iss_le_una env.una_le_max env.flight_le (hRows.send_max_le_buf at_ c hslot hft) hiu
        hadv hhi0 huna_rx hes g_iss (by rw [htk.send_cold]; exact hurg2)
        (by rw [htk.send_cold]; exact r_uact)
    -- `karn_sync` (RFC 6298 section 3), as on ESTABLISHED: a marker the run clears with
    -- Timestamps off is covered by this ACK (`arrive_ack_with_karn_kept` on CLOSE-WAIT), so the
    -- run takes its sample, the first reaction entry; otherwise the marker and its history are
    -- the old row's (`advancing_ack_karn_received`).
    have hkarn' : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
      · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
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
          env.cong env.rtt_valid env.rtt_bounded hflight c2 (Or.inr (Or.inr (Or.inr (Or.inl hcw))))
          hiu hadv hhi0 hlift hgo
        have hcov : c.karn.seq.val ≤ ack.val := by
          by_contra hlt
          have h1 : c'.karn.active = true := by
            rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
          rw [hcl.2.1] at h1; cases h1
        obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
        have hsent : c.karn.sent_at.val ≤ c.now.val := by
          rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
        have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv htv tv htv
        simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hcl.2.2, hcov, hsent,
          and_self, ↓reduceIte, Option.map_some] at hsome
        obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
        exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
          hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
          (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
      · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
          (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
          (Nat.le_of_lt hadv) g_max (by rw [g_agr])
          (fun h1 h2 => by
            cases h3 : c.karn.active
            · rfl
            · exact absurd ⟨h1, h2, h3⟩ hcl)
          hes
    -- `retrans_timer_ge_lastSend` (RFC 6298 section 5.3): the timer is off, restarted at now
    -- plus the RTO, or the data is all acknowledged (`advancing_ack_retrans_timer`).
    have hrtge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      have hrto_le : (rtoAfter tcpEndpointConfig.rto
          (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
          (entries (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
          ≤ (c'.rtt.rto.val : Rat) := by
        rw [← hes_split]; exact (hrto' (by rw [hcw_st]; trivial)).1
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
      have htimer_disj : c'.timers.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c')).val ≤
            c'.timers.retransmit.val ∨
          c'.send.una = c'.send.max := by
        rcases r_rt with h1 | h2 | hfull
        · exact Or.inl (hrt_c2.trans h1)
        · exact Or.inr (Or.inl (by
            rw [hrt_c2]; simpa [TcpEffect.rtoMs, htk.rtt] using h2))
        · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hestAfter
        hes2_react hes2_nortt htime hrto_le hlastRto htimer_disj
    exact ⟨hrto', hlast', hkarn', hurg', hrtge', hrtoEst'⟩
  -- The ACK, in range, and SND.UNA kept by an ACK of nothing new.
  obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift0
  have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
  rw [hack_eq0] at hlo0 hhi0
  have hstay_una : ¬ c.send.una.val < ack.val → c'.send.una = c.send.una := by
    intro hadv
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      ⟨hlo0, hhi0⟩
    obtain ⟨ack', step', c2', hstep', hlift', hout, hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
        (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
    have hrangeInside : TcpEffect.AckInside c ack :=
      TcpEffect.AckInside.of_out hout (by intro h; cases h)
    have huna2 := (hin2' hrangeInside).una_after
    rw [htk.send, huna2]; simp [hadv]
  -- `retrans_sync`: on an ACK of new data as on ESTABLISHED (`advancing_ack_retrans_sync` from
  -- the ACK stage's restarted stall); on an ACK of nothing new the shared same-ACK walk
  -- (`same_ack_retrans_walk`, every open state) and `same_ack_retrans_sync_row`, as on CLOSING
  -- (`close_go_retrans_sync_stay`). The receive tail keeps the retransmission state, the send
  -- record (`FinTailKeep`) and the outstanding time.
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨huna2, -, -, r_lt, -, r_probe, -⟩ :=
        peerFin_est_adv_ack_stage env (Or.inl (by rcases hfin_nq with hf | hf <;> simp [hf])) hlift hadv
        hhi0 hgo
      have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
      by_cases hlt_m : ack.val < c.send.max.val
      · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
        have hmoved : ((sndState inc.agreed inc.proto).una !=
            (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
          have h1 : acksNew inc.agreed inc.proto x = true := by
            rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg hack
              hgo hlift]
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
          (fun hon => by
            have hon0 : c.idle = .On := by rw [← hidle']; exact hon
            rw [hos_eq, htk.retrans, hru]; exact hros hon0)
          (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
      · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
    · have k_una : c'.send.una = c.send.una := hstay_una hadv
      have hopen6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
          c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck :=
        Or.inr (Or.inr (Or.inr (Or.inl hcw)))
      obtain ⟨w_zero, w_nz⟩ :=
        TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
          (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) hopen6 hgo hlift (Nat.le_of_not_lt hadv)
      have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
      have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
        dsimp only [Fld.holds] at hsnd ⊢
        intro h1 h2
        have h := hsnd h1 h2
        rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
          TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
      have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
      have hum' : c'.send.una.val ≤ c'.send.max.val := by rw [k_una, g_max]; exact env.una_le_max
      have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
      have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
        rw [proto_procInc inc x m []]; exact List.append_nil _
      have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
      rw [hp1, ha1] at hss1
      have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
        rw [hss1.2.2.2.1]; exact decide_eq_true hiu'
      have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat c.send.una.val := by
        rw [hss1.2.1, k_una]
      have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
          decide (c'.send.window = 0#u64) := by
        have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
          hiu' hum'
        unfold zeroWindowRegime
        rw [hsa1, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq]
        exact hadz
      exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
        (by rw [hcw]; intro h; cases h) (Nat.le_of_lt hiu) env.una_le_max env.flight_le k_una g_max hidle'
        (by simpa only [decide_eq_true hiu] using hsa1) huna1
        (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
        (fun _ hz => by
          rw [htk.retrans, hos_eq]
          exact w_zero hiu (by rwa [htk.send] at hz))
        (fun h0 h1 => by
          rw [htk.retrans, hos_eq]
          exact w_nz.1 h0 (by rwa [htk.send] at h1))
        (fun before => (Nat.not_le_of_lt hiu before).elim)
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
    · obtain ⟨h1, h2, h3, h4, -, h6⟩ := hadv_rto hadv
      exact ⟨h1, h2, h3, h4, h6⟩
    · have hs0 : samp = none := by unfold samp sampOf; simp [hadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] none := by
        simp only [x, hs0]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        unfold established
        rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1, env.peer_syn]
        have hsynA := (hsnd (by rw [hcw_st]; trivial) (by rw [g_iss, g_max]; exact hiss_max)).2.2.2.1
        rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
          proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)] at hsynA
        rw [hsynA, decide_eq_true (by have := congrArg UScalar.val g_iss; omega)]; rfl
      rw [hx0] at hestAfter ⊢
      exact peerFin_nonAdv_rto_last_karn_urgent (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
        (m := m) (bts := bts) hRows hslot hopen hmatch0 env hseg hack (Or.inl hfin) hgo htk hlift hadv
        hiss_max hestL hestAfter hes hes_nortt hrec.1.rto_est_sync
  -- `retrans_timer_ge_lastSend`: on an ACK of new data from `hadv_rto`; on an ACK of nothing
  -- new SND.UNA, its last send and the RTO are the old row's, and the timer is the old one or
  -- armed at now plus the old RTO by `handle_ece`, past the last send plus its RTO, as on
  -- CLOSING (`close_go_retrans_timer`); the ACK stage keeps its row (our FIN unsent).
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · exact (hadv_rto hadv).2.2.2.2.1
    · have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hrange : TcpEffect.AckInside c ack :=
        TcpEffect.inside_of_go _ _ _ _ hgo hlift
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
      have hc2r : c2 = r := (r_after.1 (by rcases hfin_nq with hf | hf <;> simp [hf])).2
      obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
      have k_una : c'.send.una = c.send.una := hstay_una hadv
      dsimp only [Fld.holds]
      intro _ running houts t0 r0 last
      have hlog : entries (procInc inc (.received x m :: es)).log =
          (entries inc.log ++ [Entry.received x m]) ++ es := by
        rw [procInc_entries]; simp
      have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
      rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
        TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
          (entries inc.log) (Entry.received x m) _ trivial
          (synRtoReinit_false_of_established _ hestL), k_una] at last
      rw [k_una] at houts
      have hk_max := congrArg UScalar.val g_max
      have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
          true :=
        TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
          c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
          (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
      have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
        hmatch0.last_send_rto hft hestL _ t0 r0 hout_old last
      have hrto_old := ((hmatch0.rto_sync hft).1)
      have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
      rcases hrt with kept | armed
      · -- the old timer
        have hold : c.timers.retransmit ≠ seq.FAR := by
          rw [← kept, ← hrt']; exact running
        have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
        rw [hrt', kept]
        exact h0
      · -- armed at now plus the old RTO, or saturated at FAR
        obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        have deadline : (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val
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
          omega
        have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
          Nat.cast_le.mpr restart
        push_cast at cast
        rw [hrt']
        linarith [hr0', hrto_old]
  obtain ⟨hts', hpr_off_eq⟩ := peerFin_closeWait_dup_ts_and_probes (l' := l ++ r_evs)
    (nm' := slotRecordId at_ c) (m := m) (es := es) hRows hslot hmatch0 env hcw hrfin hseg hrst hsyn
    hack hfin hverd hchecks hgo hrun htk hnow' (by rw [hrecv']) (by rw [hrecv'])
    (by rw [hcw_st]; intro h; cases h) (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp hes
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
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw'
  have halive' : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).connected hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩) (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_closeWait_dup_owed_sync hmatch0 env hft hgo htk hiu
      (by obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).connected hft; exact o_un)
      rfl hverd rfl
      ((hRows.slot_wf at_ c hslot).connected hft).window_limit
      hes hack_owed' (by rw [hrecv']) (by rw [hrecv'])
  have hrecv_f := peerFin_closeWait_dup_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (bts := bts) (m := m) (es := es) hR hRows hslot hcs_nm hmatch0 env offers hcw hrfin hseg hrst hsyn hack hfin
    hchecks hgo hrun samp hes
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 bts (arv.ce && rxInWin c arv.segment && ecnOn c) []
  have hpf_some : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    have h0 := (hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h))
    obtain ⟨_, _, _, _, _, hpf, -⟩ := h0
    exact hpf.trans hrfin
  -- `ecn_sync` (S3): read from the run on an advancing ACK, in and outside a SACK entry, accepted or let
  -- through by the zero-window allowance (no CE step there, RFC 3168 section 6.1.5).
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · have hft' : HasFourTuple c'.state := by rw [hcw_st]; trivial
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
      have hc2cw : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
      have hc2tw : c2.state ≠ .TimeWait := by rw [hc2cw]; intro h1; cases h1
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
      -- The CE bit the tail takes: the run's on an accepted segment, none through the allowance.
      obtain ⟨ce0, hecn0, hcex0⟩ : ∃ ce0 : Bool,
          c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce0 ∧
          x.d.ceHonored = (ce0 && ecnOn c) := by
        rcases hverd with hv | hv
        · refine ⟨(if sackUsed c decoded sg arv.ce then arv.ce else false),
            peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks hgo hrun
              (by rw [hrecv2]; exact env.next_lim) hfromtw2, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
          rw [rxInWin_of_accept hv, Bool.and_true]
          exact (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
            (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
            (fun hc hecn =>
              TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
        · refine ⟨false,
            peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack hfin hv
              hchecks hgo hrun, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = (false && ecnOn c)
          simp only [rxInWin_of_outside hv, Bool.and_false, Bool.false_and]
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨hoc, hoe, hor⟩ := hpinE hadv hent
        have hes_eq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
            (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              TcpLayerTopDataProcBurst.optCwnd
                (pinEntryRed c c2 sg) x.t) := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor]
          exact burstEs_exit_eq _ _ _ _ _
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inr (Or.inr (Or.inl hcw)))) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
          hecn0 (fun _ => hrt_c2) (Or.inl hiu) rfl hcex0 rfl hlift hadv huna_rx hrb.ecn_off_quiet
          hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
          (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL hF)
      · obtain ⟨hoc, hoe, hor⟩ := hpin hadv hent
        have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩] ++
            TcpLayerTopDataProcBurst.optCwnd
              (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor, burstEs_some_eq]
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inr (Or.inr (Or.inl hcw)))) hseg hsyn hgo (fun _ => hc2tw)
          htk.agreed htk.send htk.rtt
          hecn0 (fun _ => hrt_c2) (Or.inl hiu) rfl hcex0 rfl hlift hadv huna_rx hrb.ecn_off_quiet
          hrb.ecn_may_mark hrto0 hent (by rw [hcw_st]; intro h0; cases h0)
    · -- an ACK of nothing new: the same-ACK walk, in and outside a SACK entry
      -- (`peerFin_nonAdv_ecn_sync`); accepted, or let through by the zero-window allowance
      obtain ⟨hoc, hoe⟩ :=
        (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_eq : es = pinReaction c c2 c' ack sg c.now.val := by
        show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
        rw [hr0, ← hocDef, ← hcrDef, hoc, hoe, ← hrsDef]
        simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
      rw [hes_eq]
      have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      obtain ⟨ce0, hecn0, hcex0⟩ : ∃ ce0 : Bool,
          c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce0 ∧
          x.d.ceHonored = (ce0 && ecnOn c) := by
        rcases hverd with hv | hv
        · refine ⟨(if sackUsed c decoded sg arv.ce then arv.ce else false),
            peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks hgo hrun
              (by rw [hrecv2]; exact env.next_lim) hfromtw2, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
          rw [rxInWin_of_accept hv, Bool.and_true]
          exact (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
            (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
            (fun hc hecn =>
              TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
        · refine ⟨false,
            peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack hfin hv
              hchecks hgo hrun, ?_⟩
          show (arv.ce && rxInWin c arv.segment && ecnOn c) = (false && ecnOn c)
          simp only [rxInWin_of_outside hv, Bool.and_false, Bool.false_and]
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
        unfold established
        rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1, env.peer_syn]
        have hsynA := (hsnd (by rw [hcw_st]; trivial) (by rw [g_iss, g_max]; exact hiss_max)).2.2.2.1
        rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl,
          proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)] at hsynA
        rw [hsynA, decide_eq_true (by have := congrArg UScalar.val g_iss; omega)]; rfl
      exact peerFin_nonAdv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        env hmatch0 (Or.inr (Or.inr hcw)) hseg hsyn hfin hgo hlift hadv g_agr
        (hstay_una hadv) g_max hfin'
        (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
          (Or.inl hfin) hgo hlift hadv).1)
        hecn0 (fun _ => hrt_c2) (fun htw => absurd htw hntw') hiss_max hestL hestAfter rfl hcex0 rfl
        (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
          hlift hadv _ _ _)
        hrb.ecn_off_quiet hrb.ecn_may_mark
        g_iss (by rw [hcw_st]; intro h0; cases h0) hrec.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
        hrec.2.1.fast_una_le htk.congestion none
  have hmatch' := peerFin_rowMatchesInc (hsc := by
      -- `stream_closed`: the pinned reaction (`sc_pin`)
      dsimp only
      rw [← hrsDef, ← hcrDef, ← hocDef]
      have hntw : c.state ≠ .TimeWait := by rw [hcw]; intro h0; cases h0
      have hnsr : c.state ≠ .SynReceived := by rw [hcw]; intro h0; cases h0
      have hncl : c.state ≠ .Closing := by rw [hcw]; intro h0; cases h0
      have hnss : c.state ≠ .SynSent := by rw [hcw]; intro h0; cases h0
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift hgo).recv_kept
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hru : c'.ecn.reduced_until = c2.ecn.reduced_until := by
        rcases hverd with hv | hv
        · exact TcpLayerTopStreamClosedPeerFin.ru_of_tail
            (peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks hgo hrun
              (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        · exact TcpLayerTopStreamClosedPeerFin.ru_of_tail
            (peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack hfin hv
              hchecks hgo hrun)
      exact TcpLayerTopStreamClosedPeerFin.sc_pin
        (x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
          (sampOf c sg.stamps ack tv)) env hmatch0 hrec.2.1 hft hntw hnsr hncl hnss hestL hiu hseg
        (Or.inr (TcpLayerTopStreamClosedPeerFin.fin_u8_of hseg hfin)) hgo hlift hhi0
        (fun hadv => by
          rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg hack
            hgo hlift]
          exact decide_eq_true hadv)
        htk.congestion hru
        (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0
          hft hestL hF) _ _ _
        (fun hadv => by unfold optRtt rttOf; simp [hadv])) (r := r_evs) (hrecv_move := ⟨Nat.le_of_eq (by rw [hrecv']), by rw [hrecv']⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack hverd hactOk hgo htk
    (arv.ce && rxInWin c arv.segment)
    (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
    (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc]) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hcw]; intro h; cases h) hmatch0 env offers)
    (fun _ h => by cases h)
    (fun _ hnone => by
      cases h0 : peerFinSeq inc.agreed inc.proto with
      | none => rw [h0] at hpf_some; cases hpf_some
      | some _ => rw [h0] at hnone; cases hnone)
    hreact_full hrs hstep (Or.inl hcw_st) (by rw [hrecv']; exact hrfin) hnow' hfin' g_iss g_max
    g_uge g_agr g_ends g_set g_has g_lastw hnag' hop' htos' hhop' hkam' hutm'
    (by rw [hrecv']; exact ⟨Nat.le_refl _, Nat.le_succ _⟩)
    (fun _ => Or.inl hrt_ack) (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv_f hts'
    ⟨hcong', hecn', howed', hrlku.2.2.2.1, halive', hretrans', hrlku.1, hrt_ge', hrlku.2.1, hrlku.2.2.1⟩
    (by
      intro hiu' hact _
      rw [← hrsDef, ← hocDef]
      exact pin_single (fun hA hE => by
        have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env (open_data_state6 hopen) hiu' hgo hlift hA hE
        rw [← htk.cc, hact] at h0
        cases h0))
    (fun hui _ => by
      rcases (hRows.syn_una_iss_sync at_ c hslot (by rw [hcw]; trivial)).2 hui with s | s | s | s <;>
        rw [hcw] at s <;> cases s)
  have w_ecap := (hRows.slot_wf at_ c hslot).early_rows
  have w_eruns := (hRows.slot_wf at_ c hslot).early_runs
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, o_ne, -⟩ := w_four hft
  refine ⟨?_, hrlku.2.2.2.2,
    (fun t y h => pinReaction_loss_una c c2 c' ack sg c.now.val t y (by rwa [hrsDef]))⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    (Or.inl hcw_st) hack_owed' howes' hcms' (by rw [hrep'])
    (peerFin_ring_of_eq hRows hslot hopen hbuf_cw (by rw [hrecv']) (by rw [hrecv']))
    (by rw [hearly_eq]; exact w_ecap)
    (by rw [hearly_eq, hrecv', hbuf_cw]; exact w_eruns)
    (by rw [hrecv']) (by rw [hrecv']) (by rw [hrecv']) (by rw [hrecv']; exact o_ne)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w (fun htw => absurd htw hntw')
    (fun _ => ⟨htw_far, htwf_false⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi
      (fun _ => by
        rcases hverd with hv | hv
        · obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
          have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
              (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
          have htail := peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks hgo hrun
            (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1
        · have htail := peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack
            hfin hv hchecks hgo hrun
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_c2))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        rcases hverd with hv | hv
        · obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
          have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
              (hRows.cold_mask_sound _ _ hslot) hlift0 hgo).recv_kept
          have htail := peerFin_tail_ecn env hseg hrst hsyn hack hv hchecks hgo hrun
            (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1
        · have htail := peerFin_closeWait_dup_outside_ecn hRows hslot env hcw hrfin hseg hrst hsyn hack
            hfin hv hchecks hgo hrun
          rw [htail]
          exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_c2))

end PerSlice

#print axioms peerFin_closeWait_dup_procRowOk

end TcpLayerTopCloseArrivePeerFinResidual
