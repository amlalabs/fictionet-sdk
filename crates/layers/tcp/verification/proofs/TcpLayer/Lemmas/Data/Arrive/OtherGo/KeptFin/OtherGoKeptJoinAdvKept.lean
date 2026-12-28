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
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BareFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinCongSyncPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.LeafFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.EstAdvKeptJoinReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.KeptJoinTimers
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncSliceCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvCongSyncSliceFast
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
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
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
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Go.Bare
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietResidual (KeptJoinSlice OtherGoKeptStepOf KeptFinStepOk)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_una_ne_iss_of_not_finWait1
  peerFin_bare_snd_sync peerFin_go_acks_new peerFin_crossingAckCompatible_of_not_finWait1
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`ProcRowOk` of the CLOSE-WAIT row after a `KeptJoinSlice` receive**: the
processed decision with no queued position, its burst the RTT sample (if
any) and the congestion record, no further reaction. Modelled on
`TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_adv_procRowOk`; the
peer's FIN comes from the retained FIN (`TcpLayerTopInv.kept_fin_backed`),
not from the segment, and the text before it is written to the ring. Also
returns the new state and the kept reports, which the `ProcOut` wrapper
reads. -/
theorem peerFin_est_kept_adv_procRowOk
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinText laws c arv sg)
    (hcls : c.send.una.val < ack.val)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hurg_ok : ∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv))
      m (rttOf (runsLaw laws) c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
      (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt))
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
        burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
          (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val)) :
    let samp := sampOf (runsLaw laws) c sg.stamps ack tv
    let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val
    let rest := advRest (slotRecordId at_ c) x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg)
      (pinReaction c c2 c' ack sg c.now.val)
    c'.state = .CloseWait ∧
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  intro samp optRtt x u es rest
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hest : c.state = .Established := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hadv : c.send.una.val < ack.val := hcls
  have hpins := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val))
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
    rw [hrr] at h; cases h
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ackL, hliftL, -, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hliftL
    rw [TcpLayerArrive.ok_inj hliftL]; exact hhi
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨htk, hcw_st, hack_owed', hrfin', hnext', hearly0, hedge', hirs', hrepU, hnow',
    hun_lo, hun_hi, -, -, -, -, -, -, -, hrows'⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
  have hclose : c'.reports.close = c.reports.close := by
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hrepU.2 hn]
    · rw [(hrepU.1 hn).1]
  obtain ⟨hcms', howes', hgen, hrt_k, hackt_k, -, htw_k, htwf_k, hrto_fl, hpers_fl,
    hut_v, hidle_pos, hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi,
    hkaf, hus, hos, hlh, hps, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos',
    hhop', hkam', hutm', hon_pr, hpa_eq, hpr_off_eq, -⟩ := kept_join_timers hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice
  have hst_sync := kept_join_state_sync hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hesE : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) (rs := pinReaction c c2 c' ack sg c.now.val)
      (fun e he => (hpins.1 e he).1.1)
  obtain ⟨hrq, hrecv'⟩ := kept_join_recv hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv samp es rest hesE hslice hclk
  have hts' := kept_join_ts_sync hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv samp es rest hesE hslice hclk
  have hring' := kept_join_ring hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hpr_off := peerFin_hpr_off hRows hslot hft hrec
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hpins.1 e he).1
  let es2 : List (Entry Msg) :=
    TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
    TcpLayerTopDataProcBurst.optEntry (pinCong c c2 c' ack) (Entry.congestion x.t) ++
    TcpLayerTopDataProcBurst.optCwnd (pinCwndRed c c2 ack sg) x.t ++ pinReaction c c2 c' ack sg c.now.val
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
    simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
  have hes2_eq : es2 = burstEs x.t none u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val := by
    simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
  have hes2_react : ∀ e ∈ es2, ReactEntry e := by
    rw [hes2_eq]; exact TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t none u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (fun e he => (hrs e he).1)
  have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
    rw [hes2_eq]; exact burstEs_nortt (fun e he => (hpins.1 e he).2)
  have hes : ∀ e ∈ es, ReactEntry e := hesE
  have hntw' : c'.state ≠ .TimeWait := by rw [hcw_st]; intro h; cases h
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun _ hs => by
    rw [hfin_none] at hs; cases hs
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
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
  obtain ⟨huna2, hurg2, r_rt, r_lt, r_uact, r_probe, -⟩ :=
    peerFin_est_adv_ack_stage env (Or.inl (by simp [hfin_none])) hlift hadv hack_le hgo
  have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
  obtain ⟨-, -, -, -, -, -, -, -, hagr2, -, hobs⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback (row := c2)
      (bufLaw laws) (runsLaw laws) env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hgo hlift hadv rfl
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
  have hkarn' : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · have hoffc : c.agreed.stamps = .Off := by rw [← hagr2, ← htk.agreed]; exact hcl.1
      have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hkeptK := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len ack env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight c2 (Or.inl hest) hiu hadv hack_le hlift hgo
      have hcov : c.karn.seq.val ≤ ack.val := by
        by_contra hlt
        have h1 : c'.karn.active = true := by
          rw [htk.karn]; exact hkeptK hoffc hcl.2.2 (by omega)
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
        (stamps := sg.stamps) hadv
        htv tv htv
      rw [TcpLayerTopCloseArriveAckSpec.ackRttSample_of_karn _ _ hcl.2.2 hcov hsent, Option.map_some] at hsome
      obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
      exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
        hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
        (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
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
  have hurg' : Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
      (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync htr0 hmatch0 hft
      (Or.inl hfin_none) env.iss_le_una env.una_le_max env.flight_le
      (hRows.send_max_le_buf at_ c hslot hft) hiu hadv hack_le huna_rx hes g_iss
      (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hlt_m : ack.val < c.send.max.val
    · obtain ⟨hru, hrr1⟩ := r_lt hlt_m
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
        (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
    · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
  have hstill : ∀ z, outstanding (sndState inc.agreed
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
      outstanding (sndState inc.agreed inc.proto) z = true := by
    intro z hz
    rw [proto_procInc] at hz
    have hws' : CwndOnly (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
      rw [← hes_split]; exact cwndOnly_proj hes
    rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
    have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
          (sndState inc.agreed inc.proto).iss ∧
        (sndState inc.agreed (inc.proto ++ [.received x])).nxt = (sndState inc.agreed inc.proto).nxt :=
      ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
          (by rw [hss0.1]; rfl)).2.1,
       (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
          (by rw [hss0.1]; rfl)).2.2⟩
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
        (procInc inc (.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
        (entries (procInc inc (.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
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
      have hrtt_eq : c'.rtt = c2.rtt := htk.rtt
      rcases r_rt with h1 | h2 | hfull
      · exact Or.inl (hrt_k.trans h1)
      · exact Or.inr (Or.inl (by
          rw [hrt_k]; simpa [TcpEffect.rtoMs, hrtt_eq] using h2))
      · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
    rw [hes_split]
    exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hready hes2_react
      hes2_nortt htime hrto_le hlastRto htimer_disj
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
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
      (TcpLayerTopDataGeneralGo.go_forgets_keep_alive hseg hrst hsyn hack hpass hgo hrun)
      (fun _ => hzwp)
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    peerFin_bare_owed_sync hmatch0 env hft hgo htk
      (fun h => by
        have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
      (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
      hedge'
  have hsamp_ok := TcpLayerTopDataGeneralGoRttInputs.open_ts_sample hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv bts (ce && ecnOn c) []
  have ackStage :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
  have hc2tw : c2.state ≠ .TimeWait := by rw [hc2est]; intro h0; cases h0
  have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
  have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hpass hgo hrun
    (by rw [hrecv2]; exact env.next_lim) hfromtw2
  have hes_eq : ¬ advEntered c c2 ack → es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
      [Entry.congestion x.t cv] ++
      TcpLayerTopDataProcBurst.optCwnd
        (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
    intro hno_ent
    obtain ⟨hcg, hcr, hpr⟩ := hpins.2.1 hadv hno_ent
    show burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val = _
    rw [hcg, hcr, hpr]
    exact burstEs_some_eq _ _ _ _ _
  have hsaved := TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft
    hestL
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
      (hrto' (by rw [hcw_st]; trivial)).1
    rw [procInc_entries] at hrto0
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
      (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
    by_cases hent : advEntered c c2 ack
    · obtain ⟨hcg, hcr, hpr⟩ := hpins.2.2.1 hent
      have heq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
          (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
            Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩ ::
            TcpLayerTopDataProcBurst.optCwnd (pinEntryRed c c2 sg) x.t) := by
        show burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
          pinReaction c c2 c' ack sg c.now.val = _
        rw [hcg hadv, hcr, hpr, burstEs_exit_eq]
        rfl
      rw [heq] at hrto0
      rw [heq]
      exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        (hfiniss := hrec.records.2.1.fin_past_iss)
        (hfinmax := TcpLayerTopCloseArrivePeerFinResidual.open_fin_lt_max hR hRows hslot hcs_nm hmatch0
          hrec.records.2.1.recv_fin_state env.state)
        env hmatch0 (Or.inl hest) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt htail
        (fun _ => hrt_k) (Or.inl hiu) rfl rfl rfl hlift hadv huna_rx hrb.ecn_off_quiet hrto0 hent
        (by rw [hcw_st]; intro h0; cases h0) hsaved
    have hno_ent := hent
    rw [hes_eq hno_ent] at hrto0
    rw [hes_eq hno_ent]
    exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
      (hfiniss := hrec.records.2.1.fin_past_iss)
      (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
      (hfinmax := TcpLayerTopCloseArrivePeerFinResidual.open_fin_lt_max hR hRows hslot hcs_nm hmatch0
        hrec.records.2.1.recv_fin_state env.state)
      env hmatch0 (Or.inl hest) hseg hsyn hgo (fun _ => hc2tw) htk.agreed htk.send htk.rtt htail
      (fun _ => hrt_k) (Or.inl hiu) rfl rfl rfl hlift hadv huna_rx hrb.ecn_off_quiet
      hrb.ecn_may_mark hrto0 hno_ent (by rw [hcw_st]; intro h0; cases h0)
  have hcong0 : ¬ advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
        [Entry.congestion x.t cv]))) := by
    intro hno_ent
    obtain ⟨tailCong, tailSend, -⟩ :=
      kept_join_tail_keep hRows hslot hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes hslice
    by_cases hf : c.congestion.recovery = .Fast
    · have quietF : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
        intro h2
        by_contra hgt
        exact hno_ent ⟨h2, fun h0 => hgt h0.2⟩
      have hvalid :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
      exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_fast (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) tailSend tailCong
        htk.ends htk.send_cold htk.agreed htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl
        hlift hadv huna_rx hf quietF
        (TcpLayerTopTimersTickRtoOk.saved_flight_from_log hmatch0 hvalid hft hestL hf)
    have hnf : c.congestion.recovery ≠ .Fast := hf
    have quiet : c2.congestion.recovery ≠ .Fast := by
      intro h2
      by_cases hq : c.congestion.recovery = .Fast ∧ ack.val ≤ c.congestion.recover.val
      · exact hnf hq.1
      · exact hno_ent ⟨h2, hq⟩
    by_cases hE : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
    · exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_ece (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) tailSend tailCong
        htk.ends (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq htk.send_cold) htk.agreed
        htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hlift hadv huna_rx hnf hE.1 hE.2
        quiet
    · refine TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_cc (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) tailSend tailCong
        htk.ends (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq htk.send_cold) htk.agreed
        htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hlift hadv huna_rx hnf ?_ quiet
      cases hk : c.agreed.ecn
      · exact Or.inl rfl
      · right
        cases h2 : x.seg.header.flags.ece
        · rfl
        · exact absurd ⟨hk, h2⟩ hE
  have hcong' : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hent : advEntered c c2 ack
    · obtain ⟨hcg, hcr, hpr⟩ := hpins.2.2.1 hent
      show Fld.cong_sync.holds _ _ _ _ _ _ (procInc inc (Entry.received x m ::
        (burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
          pinReaction c c2 c' ack sg c.now.val)))
      rw [hcg hadv, hcr, hpr]
      exact (peerFin_est_bare_adv_cong_sync_any (m := m) (t := x.t) (optRtt := optRtt)
        (reduced := pinEntryRed c c2 sg) (bts := bts) (ceHon := ce && ecnOn c) (samp := samp)
        (q := []) (optUrg := u) hR hcs_nm hmatch0 hrec env (Or.inl hest) hiu hseg hsyn hack hgo
        hlift hadv htk.send htk.congestion htk.send_cold htk.agreed htk.ends htk.has_rx_ack_window
        htk.last_rx_ack_window (by rw [hcw_st]; trivial)).2 hent
    by_cases hcut : TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg
    · rw [hes_eq hent, decide_eq_true hcut,
        show (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
            [Entry.congestion x.t cv] ++ TcpLayerTopDataProcBurst.optCwnd true x.t) :
              List (Entry Msg)) =
          (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
            [Entry.congestion x.t cv])) ++ [Entry.wire (.cwndReduced x.t)] by
          simp [TcpLayerTopDataProcBurst.optCwnd]]
      exact TcpLayerTopCloseArrivePeerFinResidual.cong_sync_snoc_cwndReduced (hcong0 hent)
    · rw [hes_eq hent, decide_eq_false hcut,
        show TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++ [Entry.congestion x.t cv] ++
            TcpLayerTopDataProcBurst.optCwnd false x.t =
          TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++ [Entry.congestion x.t cv] by
          simp [TcpLayerTopDataProcBurst.optCwnd]]
      exact hcong0 hent
  have hmatch' := peerFin_rowMatchesInc (hoff := hrec.records.2.1.shift_off) (hbare := TcpLayerGoReply.emptyOutside_accept hverd)
      (hsc := by
      -- `stream_closed`: the pinned reaction of an advancing ACK (`sc_pin_adv`)
      dsimp only
      have hntwK : c.state ≠ .TimeWait := by rw [hest]; intro h0; cases h0
      have hnsrK : c.state ≠ .SynReceived := by rw [hest]; intro h0; cases h0
      refine TcpLayerTopStreamClosedPeerFin.sc_pin_adv env hmatch0 hrec.records.2.1 hft hntwK hnsrK hestL
        hiu ?_ hgo hlift hadv hack_le ?_ htk.congestion
        (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0
          hft hestL hF) _ _ _
      · exact hseg
      · rw [peerFin_go_acks_new (mem := mem) (laws := laws) env
          (by rw [(hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)).1]; rfl) hseg
          hack hgo hlift]
        exact decide_eq_true hadv) (r := r_evs) (hrecv_move := ⟨by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega, hedge'⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hact hgo htk
    ce hce (fun h _ hon => hce_back h hon) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible_of_not_finWait1 (mem := mem) (laws := laws) hRows hslot hopen
      (by rw [hest]; intro h; cases h) hmatch0 env (hmatch0.crossing_offers hft))
    hurg_ok hurg_new
    hreact hrs hstep (Or.inl hcw_st) hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set
    g_has g_lastw hnag' hop' htos' hhop' hkam' hutm' ⟨hun_lo, hun_hi⟩
    (fun _ => hackt_k) (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun hcl => by rw [hcw_st] at hcl; cases hcl)
    (fun hui' => by
      exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ hon => by
      by_cases hent : advEntered c c2 ack
      · -- the SACK entry ends the CUBIC epoch
        exfalso
        have hep := TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_entry_epoch hR hcs_nm hmatch0
          env (Or.inl hest) hiu hgo hlift hadv hent
        rw [htk.cc, hep] at hon
        cases hon
      · obtain ⟨-, -, hpr⟩ := hpins.2.1 hadv hent
        rw [hpr]
        exact TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (fun hui _ => absurd (congrArg UScalar.val hui) (by omega))
  have hearly_cap : config.early_runs.val ≤ ((runsLaw laws).view c'.early.rows).length := by
    have w_rc := (hRows.slot_wf at_ c hslot).early_rows
    rw [hrows']; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  refine ⟨hcw_st, ?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    (Or.inl hcw_st) hack_owed' howes' hcms' hclose hring' hearly_cap hearly_runs hirs' hedge'
    (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
    (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by
        exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl (fun htw => absurd htw hntw')
    (fun _ => ⟨htw_k, htwf_k⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk (by rw [hcw_st]; nofun)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le hnow' hrhi hrlo
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => by
        rw [htail]
        exact TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end c2 sg _)
      (fun _ => hrt_k))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le howes'
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_k))

/-- **The `KeptJoinSlice` arm of `other_go`**: the `ProcOut` of a `KeptJoinSlice` receive,
from `est_adv_kept_join_reaction_ok`, `peerFin_est_kept_adv_procRowOk` and
`TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk`: no
queued position (`receiveQueueOk_nil`), no urgent report (URG clear), the
reports kept, no further reaction (`no_further_reactions`). -/
theorem otherGoKeptJoinAdv_kept : OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinSlice (fun _ _ => KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsack hclk _ _ _ _ _ _ _ _ _ _ _ _
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hest : c.state = .Established := hslice.1
  have hurg : arv.segment.header.flags.urg = false := hslice.2.2.2.1
  have hreact := est_adv_kept_join_reaction_ok (bts := bts) (m := m) (tv := tv)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack (hfin) hnet hdst hsrc hrr
    hgo hrun hbytes hlift htv hslice
  -- `ReactionStep`: the pinned witnesses (`peerFin_est_bare_adv_reaction_step`)
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  have hfinN : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  obtain ⟨tailCong, tailSend, tailState⟩ :=
    kept_join_tail_keep hRows hslot hmatch0 env hseg hrst hsyn hack (hfin) hgo hrun hbytes
      (keptJoinText_of_slice hslice)
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest]))
    hcs_nm hmatch0 hrec hnet hsyn
  have hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q
            (sampOf (runsLaw laws) c sg.stamps ack tv)) m ::
          burstEs c.now.val (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg (pinCong c c2 c' ack)
            (pinCwndRed c c2 ack sg))
        (pinReaction c c2 c' ack sg c.now.val) := fun q optUrg =>
    peerFin_est_bare_adv_reaction_step (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (q := q)
      (optUrg := optUrg) hR hcs_nm hmatch0 hrec env (Or.inl hest) hiu hseg hsyn hack hgo hlift
      hslice.2.2.2.2.1 hack_le tailSend tailCong (by rw [tailState]; trivial) hrep hsack
      (fun at' h0 => by rw [hfinN] at h0; cases h0) htime
      (by simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf (runsLaw laws) c sg.stamps ack tv) none none q)
  have hu0 : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport
    rw [urgentNotify_of_no_urg hseg hurg]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, hrepU, -⟩ :=
    kept_join_step hRows hslot env hseg hrst hsyn hack (hfin) hgo hrun hbytes (keptJoinText_of_slice hslice)
  have hrep' : c'.reports = c.reports := hrepU.2 (urgentNotify_of_no_urg hseg hurg)
  obtain ⟨hcw', hok, hestR⟩ := peerFin_est_kept_adv_procRowOk (s' := s') hrel hR hRows hNB hDue
    hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
    hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv (keptJoinText_of_slice hslice)
    hslice.2.2.2.2.1 hclk
    (fun n hn => by rw [hu0] at hn; cases hn)
    (fun _ _ uOff hu _ _ => by
      rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu; cases hu)
    (hreact [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
    (hstep [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
  simp only [hu0] at hok hestR
  exact ⟨ce && ecnOn c, [], sampOf (runsLaw laws) c sg.stamps ack tv, _, _, none,
    TcpLayerTopDataArriveQuietResidual.other_go_procOut_of_procRowOk (hloss :=
      TcpLayerTopCloseArrivePeerFinResidual.pinReaction_loss_una c c2 c' ack sg c.now.val) [] none
      (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (pinReaction c c2 c' ack sg c.now.val)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      (fun _ h0 => by cases h0)
      (by
        intro _ _ _ uOff hu
        rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu
        cases hu)
      (hreact [] none)
      (fun e he => ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
        (t := c.now.val)).1 e he).1) (hstep [] none)
      (fun _ => by unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩)
      (fun _ h0 => by cases h0) hok (by rw [hcw']; trivial) hestR⟩

#print axioms otherGoKeptJoinAdv_kept

end TcpLayerTopDataArriveOtherGoKeptFin
