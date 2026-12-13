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
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Entry
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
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
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Adv.Fw1AdvTwUnaMax
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Sync.KeptJoinStateSyncFwOpen
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinRingFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinTimersFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Ts
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Classify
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
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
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
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.ReducedWindowCut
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
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf other_go_procOut_of_procRowOk
  KeptJoinFw1QuietSlice)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep peerFin_bare_snd_sync peerFin_go_acks_new
  rxUrgentOffset_none_of_no_urg)
open TcpLayerTopCloseArrivePeerFinResidual
open TcpLayerTopCloseArriveFinStep (StateSyncAt)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState
  takesText_recv_fin close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitSync (ack_go_fin_una kept_join_recv_fw_open
  kept_join_state_sync_fw_open)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTimers (kept_join_timers_fw kept_join_ring_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTs (kept_join_ts_sync_fw)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitAdv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`ProcRowOk` of the row a FIN-WAIT-1 advancing kept-join receive leaves**: CLOSING (the ACK
short of our FIN) or TIME-WAIT (the ACK covering it), the processed decision with no queued
position (the FIN's run was the last held run), the urgent report `urgentReport c c' sg`, the
ACK stage's sample, congestion record, ECN-Echo `cwndReduced` and SACK-entry reaction
(`pinCong`, `pinCwndRed`, `pinReaction`). -/
theorem fw1_kept_adv_procRowOk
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
    (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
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
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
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
    (hbts : bts = tcpOcts bytes.val)
    (hslice : KeptJoinFw1QuietSlice laws c c2 c' arv sg ack)
    (hadv : c.send.una.val < ack.val)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hurg_ok : ∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv))]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log)
      (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
      m (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
      (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt))
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
          (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val)) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val
    let rest := advRest (slotRecordId at_ c) x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg)
      (pinReaction c c2 c' ack sg c.now.val)
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  subst hbts
  intro samp optRtt x u es rest
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  obtain ⟨hfw1, hiu, htext⟩ := hslice
  have htext' := htext
  obtain ⟨-, hkept, hverd, position, textPosition, -, -, -, newText, -⟩ := htext'
  have hpins := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val))
  have htext0 : sg.text ≠ 0#usize := by
    intro h0
    have : sg.text.val = 0 := by rw [h0]; rfl
    omega
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg := fw1_adv_textAckKept hfw1 hiu hlift hadv
  have hflight := close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inr hfw1))
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
    rw [hrr] at h; cases h
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ackL, hliftL, -, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hliftL
    rw [TcpLayerArrive.ok_inj hliftL]; exact hhi
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨htk, hmove, hack_owed', hrfin', hnext', hearly0, hedge', hirs', hrepU, hnow',
    hun_lo, hun_hi, -, -, -, -, -, -, -, hrows'⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  obtain ⟨fin2, una2, st2⟩ := ack_go_fin_una (laws := laws) env ht hgo hlift
  have hclose : c'.reports.close = c.reports.close := by
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hrepU.2 hn]
    · rw [(hrepU.1 hn).1]
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  obtain ⟨hcms', howes', hgen, hst_or, htw_t, hntw_k, hackt_k, hrto_fl, hpers_fl,
    hpers_w, hut_v, hidle_pos, hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi,
    hkaf, hus, hos, hlh, hps, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos',
    hhop', hkam', hutm', hkao', hon_pr, hpa_eq, hpr_off_eq, hout_since⟩ :=
    kept_join_timers_fw hRows hNB hslot hcs_nm hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes
      hkf1 hrfin htext (fun h0 => by rw [hfw1] at h0; cases h0) hclk_le
  have hst3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait := Or.inr hst_or
  have hft' : HasFourTuple c'.state := by rcases hst_or with h0 | h0 <;> rw [h0] <;> trivial
  have hesE : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t optRtt u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) (rs := pinReaction c c2 c' ack sg c.now.val)
      (fun e he => (hpins.1 e he).1.1)
  obtain ⟨hrq, hrecv'⟩ := kept_join_recv_fw_open (l := l) (bts := tcpOcts bytes.val) (m := m)
    (rest := rest) (es := es) (ceHonored := ce && ecnOn c) (samp := samp)
    (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
    (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
    (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin) (hes := hesE) (hslice := htext)
  have hpeer : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = true := by
    obtain ⟨-, r1, -⟩ := kept_join_recv_fw_open (l := l) (bts := tcpOcts bytes.val) (m := m)
      (rest := rest) (es := []) (ceHonored := ce && ecnOn c) (samp := samp)
      (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
      (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
      (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin) (hes := fun _ h => by cases h)
      (hslice := htext)
    have hnss' : c'.state ≠ .SynSent := by
      rcases hst_or with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
    obtain ⟨_, -, -, -, -, hpf, -⟩ := r1 hft' hnss'
    have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [proto_procInc inc x m []]; exact List.append_nil _
    rw [hp1, hrfin'] at hpf
    exact hpf
  obtain ⟨-, hst_sync, finC'⟩ := kept_join_state_sync_fw_open (bts := tcpOcts bytes.val) (ack := ack)
    (hR := hR) (hRows := hRows) (hslot := hslot) (hcs_nm := hcs_nm) (hmatch0 := hmatch0) (env := env)
    (hseg := hseg) (hbytes := hbytes) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
    (hgo := hgo) (hrun := hrun) (hlift := hlift) (hkf1 := hkf1) (hrfin := hrfin) (hslice := htext)
    (ceHonored := ce && ecnOn c) (samp := samp) (hpeer := hpeer)
  have hts' := kept_join_ts_sync_fw (l' := l ++ (procEv (slotRecordId at_ c) inc.pair x m :: rest))
    (nm' := slotRecordId at_ c) (bts := tcpOcts bytes.val) (m := m) (es := es)
    hRows hslot hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
    (ce && ecnOn c) [] samp hesE
  have hring' := kept_join_ring_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1
    hrfin htext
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
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
  obtain ⟨huna2, hurg2, r_rt, r_lt, r_uact, r_probe, hobs⟩ :=
    peerFin_est_adv_ack_stage env (Or.inr hfw1) hlift hadv hack_le hgo
  have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
  have htw_um : c'.state = .TimeWait → c'.send.una = c'.send.max :=
    fw1_adv_tw_una_max hfw1 hadv hack_le hflight fin2 una2 st2 hmove htk.send
      (by rw [← htk.send]; exact g_max)
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) ∧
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
      hmatch0 hft hestL hready hes2_react hes2_nortt observed htv
      (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
      (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
  have hkarn' : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
      have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hkeptK := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len ack env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hiu hadv hack_le
        hlift hgo
      have hcov : c.karn.seq.val ≤ ack.val := by
        by_contra hlt
        have h1 : c'.karn.active = true := by
          rw [htk.karn]; exact hkeptK hoffc hcl.2.2 (by omega)
        rw [hcl.2.1] at h1; cases h1
      obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
      have hsent : c.karn.sent_at.val ≤ c.now.val := by
        rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
      have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv
        htv tv htv
      simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hcl.2.2, hcov, hsent, and_self,
        ↓reduceIte, Option.map_some] at hsome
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
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft'' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      ht hiu hseg hsyn hack rfl rfl hgo htk.send hft'' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
      huna_eq] at h1
    exact h1
  have hurg' : Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
      (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
    have hsmb := hRows.send_max_le_buf at_ c hslot hft
    have hfinpos := ((hRows.slot_wf at_ c hslot).connected hft).fin_sent
    have hts : textStart c = c.send.una.val := by unfold textStart; omega
    have hold_off : ackedStreamOffset inc.agreed inc.proto =
        c.send.una.val - (c.send.iss.val + 1) := by
      cases hf : c.send.fin with
      | Sent at' =>
        obtain ⟨hua, hmx⟩ := hflight at' hf
        exact TcpLayerTopDataSend.ackedStreamOffset_eq_of_finSent
          (bufLaw laws) (runsLaw laws) htr0 hmatch0 hft hf hiu hua ((hfinpos at' hf).1 hua) hmx
          env.flight_le
      | None =>
        have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
          htr0 hmatch0.butKarn hft (Or.inl hf) env.iss_le_una env.una_le_max env.flight_le
          (by rw [hf] at hsmb; simpa using hsmb)
        rwa [hts] at h
      | Queued =>
        have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
          htr0 hmatch0.butKarn hft (Or.inr hf) env.iss_le_una env.una_le_max env.flight_le
          (by rw [hf] at hsmb; simpa using hsmb)
        rwa [hts] at h
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off
      env.una_le_max env.flight_le (Or.inl hiu) hadv hack_le huna_rx hes g_iss
      (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases htw : c'.state = .TimeWait
    · have hum' := htw_um htw
      exact fun _ hlt => by rw [hum'] at hlt; omega
    have hntw' := htw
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
          rw [hout_since, htk.retrans, hru]; exact hros hon0)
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
    by_cases htw : c'.state = .TimeWait
    · have hum' := htw_um htw
      exact fun _ _ hlt => by rw [hum'] at hlt; omega
    have hrt_k : c'.timers.retransmit = c2.timers.retransmit := (hntw_k htw).1
    have hrto_le : (rtoAfter tcpEndpointConfig.rto
        (procInc inc (.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
        (entries (procInc inc (.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
      ≤ (c'.rtt.rto.val : Rat) := by
      rw [← hes_split]; exact (hrto' hft').1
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
  have hzwp : c'.state ≠ .TimeWait → ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true) := by
    intro hntw'
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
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
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩) hzwp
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
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 (tcpOcts bytes.val) (ce && ecnOn c) []
  have ackStage :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hc2tw : c2.state ≠ .TimeWait := by
    rw [st2]; unfold ackedState; rw [hfw1]
    cases finAckedBy c ack <;> intro h0 <;> cases h0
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
  have hsyn' : c'.state ≠ .SynSent := by
    rcases hst_or with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val :=
    fun at' hs => by have := (hflight at' hs).2; omega
  have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
        (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
      (hrto' hft').1
    rw [procInc_entries] at hrto0
    have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now)
      (bts := tcpOcts bytes.val)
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
        (hfiniss := hrec.2.1.fin_past_iss)
        (hfinmax := hfinmax)
        env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt htail
        (fun hntw => (hntw_k hntw).1) (Or.inl hiu) rfl rfl rfl hlift hadv huna_rx hrb.ecn_off_quiet
        hrto0 hent hsyn' hsaved
    have hno_ent := hent
    rw [hes_eq hno_ent] at hrto0
    rw [hes_eq hno_ent]
    exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
      (hfiniss := hrec.2.1.fin_past_iss)
      (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
      (hfinmax := hfinmax)
      env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo (fun _ => hc2tw) htk.agreed htk.send htk.rtt
      htail (fun hntw => (hntw_k hntw).1) (Or.inl hiu) rfl rfl rfl hlift hadv huna_rx
      hrb.ecn_off_quiet hrb.ecn_may_mark hrto0 hno_ent hsyn'
  have hcong0 : ¬ advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt u ++
        [Entry.congestion x.t cv]))) := by
    intro hno_ent
    have tailCong : c'.congestion = c2.congestion := htk.congestion
    have tailSend : c'.send = c2.send := htk.send
    by_cases hf : c.congestion.recovery = .Fast
    · have quietF : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
        intro h2
        by_contra hgt
        exact hno_ent ⟨h2, fun h0 => hgt h0.2⟩
      have hvalid :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
      exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_fast (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hfw1]; intro h; cases h) (by rw [hfw1]; intro h; cases h) tailSend tailCong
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
        (by rw [hfw1]; intro h; cases h) (by rw [hfw1]; intro h; cases h) tailSend tailCong
        htk.ends (TcpLayerTopDataGeneralGoSameAckCong.ColdKeep.of_eq htk.send_cold) htk.agreed
        htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hlift hadv huna_rx hnf hE.1 hE.2
        quiet
    · refine TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_cc (bufLaw laws)
        (runsLaw laws) (x := x) (m := m) env hmatch0 hseg hack hgo hft
        (by rw [hfw1]; intro h; cases h) (by rw [hfw1]; intro h; cases h) tailSend tailCong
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
        (reduced := pinEntryRed c c2 sg) (bts := tcpOcts bytes.val) (ceHon := ce && ecnOn c)
        (samp := samp) (q := []) (optUrg := u) hR hcs_nm hmatch0 hrec env (Or.inr (Or.inl hfw1)) hiu
        hseg hsyn hack hgo hlift hadv htk.send htk.congestion htk.send_cold htk.agreed htk.ends
        htk.has_rx_ack_window htk.last_rx_ack_window hft').2 hent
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
  have hmatch' := peerFin_rowMatchesInc_of_ackTimer (hsc := by
      -- `stream_closed`: the pinned reaction of an advancing ACK (`sc_pin_adv`)
      dsimp only
      have hntw : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
      have hnsr : c.state ≠ .SynReceived := by rw [hfw1]; intro h0; cases h0
      refine TcpLayerTopStreamClosedPeerFin.sc_pin_adv env hmatch0 hrec.2.1 hft hntw hnsr hestL hiu
        ?_ hgo hlift hadv hack_le ?_ htk.congestion
        (fun hF => TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0
          hft hestL hF) _ _ _
      · exact hseg
      · rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg hack
          hgo hlift]
        exact decide_eq_true hadv) (r := r_evs) (hrecv_move := ⟨by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega, hedge'⟩) hrel hR hRows hslot hopen hcs_nm
    hmatch0 env hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hact hgo
    htk ce hce (fun h _ hon => hce_back h hon) samp hsamp_ok
    hrq (TcpLayerTopCloseArrivePeerFinInputs.peerFin_crossingAckCompatible (mem := mem) (laws := laws)
      hRows hslot hopen hmatch0 env (hmatch0.crossing_offers hft)
      (fun _ hu => absurd (congrArg UScalar.val hu) (by omega)))
    hurg_ok hurg_new
    hreact hrs hstep hst3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set
    g_has g_lastw hnag' hop' htos' hhop' hkam' hutm' ⟨hun_lo, hun_hi⟩
    (fun _ => hackt_k) (fun htw => (htw_t htw).1) (fun _ => hkao') htw_um (fun _ => finC')
    (fun hui' => by
      exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ hon => by
      by_cases hent : advEntered c c2 ack
      · -- the SACK entry ends the CUBIC epoch
        exfalso
        have hep := TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_entry_epoch hR hcs_nm hmatch0
          env (Or.inr (Or.inl hfw1)) hiu hgo hlift hadv hent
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
  -- TIME-WAIT entered on this receive: the anchor is the arrival's time (`twAnchor_snoc_received_enter`)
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
    have hpre : timeWait inc.agreed inc.proto = false := by
      have h0 := (hmatch0.state_sync hft).1
      rw [hfw1] at h0; exact h0
    have hpost : timeWait inc.agreed (inc.proto ++ [.received x]) = true := by
      have h0 := hst_sync.1
      rw [htw] at h0; exact h0
    have hanchor : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) = c.now.val :=
      TcpLayerTopCloseArriveRfc.twAnchor_snoc_received_enter inc.agreed inc.proto x hpre hpost
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw, hanchor]
    obtain ⟨-, -, -, htwv, -, -, htwf⟩ := htw_t htw
    exact ⟨htwv, htwf⟩
  refine ⟨hst_or, ?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst3 hack_owed' howes' hcms' hclose hring' hearly_cap hearly_runs hirs' hedge'
    (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
    (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h0 => by rcases h0 with h0 | h0 <;> rcases hst_or with h1 | h1 <;>
        rw [h1] at h0 <;> cases h0),
      (fun hui' => by
        exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w htw_ex
    (fun hntw => ⟨(hntw_k hntw).2.2.1, (hntw_k hntw).2.2.2⟩) hut_v hidle_pos ⟨hidle_ex.1, hidle_ex.2.1, hidle_ex.2.2.1, hidle_ex.2.2.2,
      KaOwedDue.of_no hkao'⟩ hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le hnow' hrhi
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_k hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le howes'
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_k hntw).1))

/-- **The advancing half of the FIN-WAIT-1 kept-join arm of `other_go`** (`KeptJoinFw1QuietSlice`
with SEG.ACK past SND.UNA): the `ProcOut` of the receive, from the ACK stage's reaction (the SACK
entry: `adv_entry_reaction_ok_any`; fast recovery: `adv_fast_reaction_ok_any`; an ECN-Echo cut:
`adv_cut_reaction_ok_any`, the log not in LAST-ACK after the receive; otherwise
`adv_open_reaction_ok_any`), its step (`peerFin_est_bare_adv_reaction_step`),
`fw1_kept_adv_procRowOk` and `other_go_procOut_of_procRowOk`: no queued position, the urgent
report `urgentReport c c' sg` (RFC 9293 section 3.10.7.4, sixth check), the row in CLOSING or
TIME-WAIT. -/
theorem otherGoKeptJoinFw1AdvPart_kept : OtherGoKeptStepOf cookieKey deviceMtu
    (fun M Bf Rn Rw Ow mem laws c c2 c' arv sg ack =>
      @KeptJoinFw1QuietSlice M Bf Rn Rw Ow mem laws c c2 c' arv sg ack ∧
        c.send.una.val < ack.val)
    (fun _ _ => TcpLayerTopDataArriveQuietResidual.KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hsl
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsackArg hclk _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hslice, hadv⟩ := hsl
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hfw1 : c.state = .FinWait1 := hslice.1
  have hiu : c.send.iss.val < c.send.una.val := hslice.2.1
  have htext : KeptJoinTextFw laws c arv sg := hslice.2.2
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg := fw1_adv_textAckKept hfw1 hiu hlift hadv
  have hflight := close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inr hfw1))
  have hack_le : ack.val ≤ c.send.max.val := by
    obtain ⟨ack', hlift', _, hle'⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    exact hle'
  obtain ⟨htk, hmove, -, -, -, -, -, -, hrepU, -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  have hst_or : c'.state = .Closing ∨ c'.state = .TimeWait := by
    rcases hmove with ⟨-, -, e, -⟩ | ⟨-, e, -⟩
    · exact Or.inl e
    · exact Or.inr e
  have hft' : HasFourTuple c'.state := by rcases hst_or with h0 | h0 <;> rw [h0] <;> trivial
  have hnss' : c'.state ≠ .SynSent := by
    rcases hst_or with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)
  -- the log after the receive is CLOSING or TIME-WAIT, never LAST-ACK
  have hlast : lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
    have hpeer : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = true := by
      obtain ⟨-, r1, -⟩ := kept_join_recv_fw_open (l := l) (bts := bts) (m := m)
        (rest := []) (es := []) (ceHonored := ce && ecnOn c) (samp := sampOf c sg.stamps ack tv)
        (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
        (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack)
        (hfin := hfin) (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin)
        (hes := fun _ h => by cases h) (hslice := htext)
      obtain ⟨_, -, -, -, -, hpf, -⟩ := r1 hft' hnss'
      have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
        rw [proto_procInc inc x m []]; exact List.append_nil _
      have hrfin' : c'.recv.fin = true := by
        obtain ⟨-, -, -, hrf, -⟩ :=
          kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
        exact hrf
      rw [hp1, hrfin'] at hpf
      exact hpf
    obtain ⟨-, hss, -⟩ := kept_join_state_sync_fw_open (bts := bts) (ack := ack)
      (hR := hR) (hRows := hRows) (hslot := hslot) (hcs_nm := hcs_nm) (hmatch0 := hmatch0)
      (env := env) (hseg := hseg) (hbytes := hbytes) (hrst := hrst) (hsyn := hsyn) (hack := hack)
      (hfin := hfin) (hgo := hgo) (hrun := hrun) (hlift := hlift) (hkf1 := hkf1) (hrfin := hrfin)
      (hslice := htext) (ceHonored := ce && ecnOn c) (samp := sampOf c sg.stamps ack tv)
      (hpeer := hpeer)
    have h0 := hss.2.2.1
    rcases hst_or with e | e <;> rw [e] at h0 <;> exact h0
  have hpins := (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val))
  have hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log) x m (rttOf c sg.stamps ack tv) u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) (inc.own.any Ev.isRebuilt) := by
    by_cases hent : advEntered c c2 ack
    · obtain ⟨hcg, hcr, -⟩ := hpins.2.2.1 hent
      rw [hcg hadv, hcr]
      exact TcpLayerTopCloseArriveClosingGoEntry.adv_entry_reaction_ok_any hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htk.send hiu hlift
        hadv htv hent
    obtain ⟨hcg, hcr, -⟩ := hpins.2.1 hadv hent
    rw [hcg, hcr]
    by_cases hf : c.congestion.recovery = .Fast
    · rw [decide_eq_false (TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.2.1 hft hf)]
      exact TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htk.congestion
        htk.send hiu hlift hadv htv hf hent
    by_cases hcut : eceCut c sg
    · exact TcpLayerTopDataArriveOtherGoEceCut.adv_cut_reaction_ok_any u hrel hR hRows hslot
        hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htk.congestion
        htk.send hiu hlift hadv htv hf hent hcut hlast
    rw [decide_eq_false hcut]
    exact TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any u hrel hR hRows hslot
      hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htk.congestion
      htk.send hiu hlift hadv htv hf hent hcut
  have hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val) :=
    peerFin_est_bare_adv_reaction_step (optRtt := rttOf c sg.stamps ack tv) (q := [])
      (optUrg := u) hR hcs_nm hmatch0 hrec env (Or.inr (Or.inl hfw1)) hiu hseg hsyn hack hgo hlift
      hadv hack_le htk.send htk.congestion hft' hrep hsackArg
      (fun at' h0 => (hflight at' h0).2) htime
      (by simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
        hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv) none none [])
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
    TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
  have hurg_ok : ∀ n, u = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length := by
    exact (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw1]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)).1
  have hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, u = some n ∧ n = uOff - (receivedStream (entries inc.log)).length := by
    exact (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw1]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)).2
  have hsome : ∀ n, u = some n → TcpLayerTopDataGeneralGo.UrgentSet c.reports c'.reports n := by
    intro n hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n := hn0
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
    cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [ht] at hn; cases hn
    · simp only [ht, ↓reduceIte, Option.some.injEq] at hn
      obtain ⟨e1, -⟩ := hrepU.1 ht
      exact TcpLayerTopDataGeneralGo.UrgentSet.of_reports e1 hn
  have hnone' : u = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c := by
    intro hn0
    have hn : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none := hn0
    have hrep' : c'.reports = c.reports := by
      unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport at hn
      cases ht : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
      · exact hrepU.2 ht
      · simp only [ht, ↓reduceIte, reduceCtorEq] at hn
    unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩
  obtain ⟨hst', hok, hestR⟩ := fw1_kept_adv_procRowOk (s' := s') hrel hR hRows hNB hDue hslot
    hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc
    hrr hrst hsyn hack hfin hact hgo hrun hlift htv hbts hslice hadv hclk hurg_ok hurg_new hreact
    hstep
  subst hbts
  exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _, u,
    other_go_procOut_of_procRowOk (hloss :=
      TcpLayerTopCloseArrivePeerFinResidual.pinReaction_loss_una c c2 c' ack sg c.now.val) [] u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg)
      (pinReaction c c2 c' ack sg c.now.val)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun _ hu => absurd (congrArg UScalar.val hu) (by omega))
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      hurg_ok hurg_new hreact (fun e he => (hpins.1 e he).1) hstep
      hnone' hsome hok hft' hestR⟩

end TcpLayerTopDataArriveOtherGoKeptFinWaitAdv
