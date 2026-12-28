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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BareFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.LeafFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstQuietCutStepAndLatch
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Entry
import TcpLayer.Lemmas.Data.Arrive.OtherGo.Kept.Quiet.KeptUrgAckTail
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Quiet.Fw1QuietClosing
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Sync.KeptJoinStateSyncFwOpen
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinRingFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinTimersFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Ts
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.DataQuietGoPlusStepOfArms
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry.Step
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.SameAck.Entry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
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
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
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
import TcpLayer.Lemmas.Stream.Closed.PeerFin.ScPinAdv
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
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf KeptFinStepOk other_go_procOut_of_procRowOk
  KeptJoinFw1QuietSlice OtherGoKeptJoinFw1QuietStep)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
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
  takesText_recv_fin textAckKept_of_not_advancing close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitSync (ack_go_fin_una kept_join_recv_fw_open
  kept_join_state_sync_fw_open)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTimers (kept_join_timers_fw kept_join_ring_fw)
open TcpLayerTopDataArriveOtherGoKeptFinWaitTs (kept_join_ts_sync_fw)
open TcpLayerTopDataArriveOtherGoKeptQuiet (kept_quiet_adv_reaction_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem fw1_kept_quiet_procRowOk
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32} {ds : fictionet_proto_tcp.segment.Summary}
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
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hbts : bts = tcpOcts bytes.val)
    (hslice : KeptJoinFw1QuietSlice laws c c2 c' arv sg ack)
    (hnadv : ¬ c.send.una.val < ack.val)
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hurg_ok : ∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
      phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none)]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none)]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact : AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
      (entries inc.log) (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) m none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false (inc.own.any Ev.isRebuilt)) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] none
    let rs := TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t none u none false ++ rs
    let rest := advRest (slotRecordId at_ c) x.t none u none false rs
    c'.state = .Closing ∧
    ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none u none false) rs ∧
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) ∧ c'.send.una = c.send.una := by
  subst hbts
  intro x rs u es rest
  obtain ⟨hfw1, hiu, htext⟩ := hslice
  have htext' := htext
  obtain ⟨-, hkept, hverd, position, textPosition, -, -, -, newText, -⟩ := htext'
  have hle : ack.val ≤ c.send.una.val := Nat.le_of_not_lt hnadv
  have hnoadv := peerFin_noadv_of_le env hseg hlift hle
  have hs0 : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have htext0 : sg.text ≠ 0#usize := by
    intro h0
    have : sg.text.val = 0 := by rw [h0]; rfl
    omega
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hne : c.state ≠ .Established := by rw [hfw1]; intro h0; cases h0
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.records.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg :=
    textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0 (fun a ha => by
      rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact hnadv)
  have hflight := close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inr hfw1))
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
    rw [hrr] at h; cases h
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨htk, hmove, hack_owed', hrfin', hnext', hearly0, hedge', hirs', hrepU, hnow',
    hun_lo, hun_hi, -, -, -, -, -, -, -, hrows'⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  obtain ⟨fin2, una2, st2⟩ := ack_go_fin_una (laws := laws) env ht hgo hlift
  obtain ⟨hc2fw1, hcl_st, hrt_k⟩ :=
    fw1_quiet_closing hfw1 hkf1 hlift hnadv hflight fin2 una2 st2 hmove
  have hclose : c'.reports.close = c.reports.close := by
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hrepU.2 hn]
    · rw [(hrepU.1 hn).1]
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  obtain ⟨hcms', howes', hgen, -, -, hntw_k, hackt_k, hrto_fl, hpers_fl,
    hut_v, hidle_pos, hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi,
    hkaf, hus, hos, hlh, hps, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos',
    hhop', hkam', hutm', hkao', hon_pr, hpa_eq, hpr_off_eq, -⟩ :=
    kept_join_timers_fw hRows hNB hslot hcs_nm hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes
      hkf1 hrfin htext (fun h0 => by rw [hfw1] at h0; cases h0)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
  have hntw' : c'.state ≠ .TimeWait := by rw [hcl_st]; intro h; cases h
  obtain ⟨-, -, htw_k, htwf_k⟩ := hntw_k hntw'
  have hesE : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t none u none false (fun e he =>
      (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1.1)
  obtain ⟨hrq, hrecv'⟩ := kept_join_recv_fw_open (l := l) (bts := tcpOcts bytes.val) (m := m)
    (rest := rest) (es := es) (ceHonored := ce && ecnOn c) (samp := none)
    (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
    (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
    (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin) (hes := hesE) (hslice := htext)
  have hpeer : (peerFinSeq inc.agreed (inc.proto ++ [.received x])).isSome = true := by
    obtain ⟨-, r1, -⟩ := kept_join_recv_fw_open (l := l) (bts := tcpOcts bytes.val) (m := m)
      (rest := rest) (es := []) (ceHonored := ce && ecnOn c) (samp := none)
      (hRows := hRows) (hslot := hslot) (hmatch0 := hmatch0) (env := env) (hseg := hseg)
      (hbytes := hbytes) (hdata := hdata) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
      (hgo := hgo) (hrun := hrun) (hkf1 := hkf1) (hrfin := hrfin) (hes := fun _ h => by cases h)
      (hslice := htext)
    obtain ⟨_, -, -, -, -, hpf, -⟩ := r1 (by rw [hcl_st]; trivial) (by rw [hcl_st]; intro h; cases h)
    have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
      rw [proto_procInc inc x m []]; exact List.append_nil _
    rw [hp1, hrfin'] at hpf
    exact hpf
  obtain ⟨-, hst_sync, finC'⟩ := kept_join_state_sync_fw_open (bts := tcpOcts bytes.val) (ack := ack)
    (hR := hR) (hRows := hRows) (hslot := hslot) (hcs_nm := hcs_nm) (hmatch0 := hmatch0) (env := env)
    (hseg := hseg) (hbytes := hbytes) (hrst := hrst) (hsyn := hsyn) (hack := hack) (hfin := hfin)
    (hgo := hgo) (hrun := hrun) (hlift := hlift) (hkf1 := hkf1) (hrfin := hrfin) (hslice := htext)
    (ceHonored := ce && ecnOn c) (samp := none) (hpeer := hpeer)
  have hts' := kept_join_ts_sync_fw (l' := l ++ (procEv (slotRecordId at_ c) inc.pair x m :: rest))
    (nm' := slotRecordId at_ c) (bts := tcpOcts bytes.val) (m := m) (es := es)
    hRows hslot hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
    (ce && ecnOn c) [] none hesE
  have hring' := kept_join_ring_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1
    hrfin htext
  have hpr_off := peerFin_hpr_off hRows hslot hft hrec
  -- the ACK check's row and the receive tail's ECN steps
  obtain ⟨ackL, hliftL, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hrecv2 := (open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hliftL hgo).recv_kept
  have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
  have tecn := peerFin_tail_ecn env hseg hrst hsyn hack hverd hpass hgo hrun
    (by rw [hrecv2]; exact env.next_lim) hfromtw2
  rw [hlift] at hliftL
  have hack_eq0 : ackL = ack := (TcpLayerArrive.ok_inj hliftL).symm
  rw [hack_eq0] at hlo hhi
  have est2 : c2.state = c.state := hc2fw1.trans hfw1.symm
  have hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) :=
    fun _ hq => htext0 hq.1
  -- the reaction (`keptReaction`): the SACK entry's loss reaction, or the quiet one with the
  -- recovery state kept, with or without an ECN-Echo cut
  obtain ⟨hEnt, hNEnt⟩ := TcpLayerTopDataArriveOtherGoKeptEntry.nonAdv_entered_of_nodup env
    hrec.records.2.1.fast_una_le (fun h => htext0 h.1) hgo hlift hle
  have hb : burstEs c.now.val none u none false =
      TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report c.now.val (Report.urgent n)) := by
    show [] ++ _ ++ [] ++ [] = _
    simp
  have htimeH0 : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime0 : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH0 hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hiss_max0 : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hss00 := hmatch0.snd_sync hft hiss_max0
  have hestL0 : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss00.2.2.2.1, decide_eq_true hiu]; rfl
  have hrb0 := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now)
    (bts := tcpOcts bytes.val) (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen)
    hcs_nm hmatch0 hrec hnet hsyn
  have hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val none u none false) rs := by
    rw [hb]
    by_cases hEn : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · -- the SACK entry (RFC 6675 section 5): its loss reaction
      have hrse : rs = TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c) :=
        TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_entered hEn
      rw [hrse]
      obtain ⟨hentered, hua⟩ := hEnt hEn
      obtain ⟨lifted0, liftRun0, -, exactAck⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      rw [hlift] at liftRun0
      have hal : ack = lifted0 := TcpLayerArrive.ok_inj liftRun0
      have hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val :=
        exactAck.mpr (hal.symm.trans hua)
      have hc2 : TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c) =
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val (ecnOn c) := by
        unfold TcpLayerTopDataGeneralGoReact.lossSuffix; rw [htk.congestion]
      rw [hc2]
      exact TcpLayerTopDataGeneralGoReactCong.same_ack_sack_entry_step config.receive_bytes key net
        (bufLaw laws) (runsLaw laws) env hmatch0 hiu
        (fun hfw2 => by rw [hfw1] at hfw2; cases hfw2) hgo hseg rfl hack hsyn hak
        (fun _ hq => htext0 hq.1) hentered htime0 (ecnOn c) u hrec.records.2.2.2 hrep hsackArg
        (by
          simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
            hrb0.smss_cap hestL0 hrr (ce && ecnOn c) none none none [])
        (hrec.records.1.rtoStrict hft hiss_max0) (hrec.records.1.newrenoNone hft hiss_max0)
    · -- no SACK entry: the quiet reaction, the recovery state kept
      have hrsq : rs = quietReaction c c' c.now.val (decide (eceCut c sg)) :=
        TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_quiet hEn
      rw [hrsq]
      have hrecKept : c2.congestion.recovery = c.congestion.recovery := hNEnt hEn
      by_cases hcut : eceCut c sg
      · exact (TcpLayerTopDataArriveOtherGoEceCut.quiet_cut_step_and_latch_tail (m := m)
          (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr ht hkf1 hiu
          hrfin hsyn hack hnoadv hgo htk.send htk.congestion htk.agreed tecn hrt_k est2 (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
          hrecKept hcut).1 [] u
      · exact (TcpLayerTopDataArriveQuietResidual.est_same_ack_quiet_step_and_latch_of_no_eceCut_tail
          (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr ht
          hkf1 hsyn hack hnoadv hgo htk.send htk.congestion htk.agreed tecn hrt_k est2 (fun h _ ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
          hrecKept hcut).1 [] u
  refine ⟨hcl_st, hstep, ?_⟩
  -- the reactions
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he =>
    (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1
  have hrs_nortt : ∀ e ∈ rs, e.isRtt = false := fun e he =>
    (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).2
  have hes : ∀ e ∈ es, ReactEntry e := hesE
  have hes_nortt : ∀ e ∈ es, e.isRtt = false := burstEs_nortt hrs_nortt
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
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
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      ht hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  obtain ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩ := peerFin_nonAdv_rto_last_karn_urgent
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (m := m) (bts := tcpOcts bytes.val) hRows hslot
    hopen hmatch0 env hseg hack (Or.inr htext0) hgo htk hlift hnadv hiss_max hestL hready hes
    hes_nortt hrec.records.1.rto_est_sync
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hft' : HasFourTuple c'.state := by rw [hcl_st]; trivial
  have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
    dsimp only [Fld.holds] at hsnd ⊢
    intro h1 h2
    have h := hsnd h1 h2
    rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
  have hrange : TcpEffect.AckInside c ack :=
    TcpEffect.inside_of_go _ _ _ _ hgo hlift
  have k_una : c'.send.una = c.send.una := by
    rw [htk.send, una2]; simp [hnadv]
  have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
  have hum' : c'.send.una.val ≤ c'.send.max.val := by rw [k_una, g_max]; exact env.una_le_max
  have hzwp : (c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
      (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
        TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true := by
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
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    obtain ⟨w_zero, w_nz⟩ :=
      TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
        (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inr (Or.inl hfw1)) hgo hlift hle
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
      (by rw [hfw1]; intro h; cases h) (Nat.le_of_lt hiu) env.una_le_max env.flight_le k_una g_max
      (by simpa only [decide_eq_true hiu] using hsa1) huna1
      (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
      (fun flight _ hz => by
        rw [htk.retrans]
        exact w_zero flight hiu (by rwa [htk.send] at hz))
      (fun h0 h1 => by
        rw [htk.retrans]
        exact w_nz.1 h0 (by rwa [htk.send] at h1))
      (fun _ before => (Nat.not_le_of_lt hiu before).elim)
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hfa : finAckedBy c ack = false := (hkf1 hne ack hlift).1 hfw1 hnadv
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len ack hlift hrange env.state env.cold
        env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
    have hc2r : c2 = r := (r_after.1 hfa).2
    obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hnadv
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
    have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_k, hc2r]
    rcases hrt with kept | armed
    · have hold : c.timers.retransmit ≠ seq.FAR := by
        rw [← kept, ← hrt']; exact running
      have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
      rw [hrt', kept]
      exact h0
    · obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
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
        have _rtt_0 : c.rtt.rto.val = c.incarnation.rtt.rto.val := rfl
        omega
      have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt']
      linarith [hr0', hrto_old]
  -- `cong_sync` and `ecn_sync`: the same-ACK row lemmas over the receive tail
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now)
    (bts := tcpOcts bytes.val) (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen)
    hcs_nm hmatch0 hrec hnet hsyn
  have hes_u : es = TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)) ++
      rs := by
    show ([] ++ TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)) ++
      [] ++ []) ++ rs = _
    rw [List.nil_append, List.append_nil, List.append_nil]
  have hsfin : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      c.send.iss.val < at'.val ∧ at'.val < c.send.max.val := fun at' hs => by
    have := hflight at' hs
    omega
  have hcong_ecn : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := by
    by_cases hEn : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · -- the SACK entry (RFC 6675 section 5): the loss reaction
      obtain ⟨hentered, hua⟩ := hEnt hEn
      have hrse : rs = TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c) :=
        TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_entered hEn
      obtain ⟨lifted0, liftRun0, -, exactAck⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      rw [hlift] at liftRun0
      have hal : ack = lifted0 := TcpLayerArrive.ok_inj liftRun0
      have hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val :=
        exactAck.mpr (hal.symm.trans hua)
      obtain ⟨una2', max2', ends2', agr2', has2', last2'⟩ :=
        TcpLayerTopCloseArrivePeerFinInputs.peerFin_nonAdv_ack_row (mem := mem) (laws := laws) env
          hgo hlift hle
      have hdupiff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (x := x) (bufLaw laws)
        (runsLaw laws) env hmatch0 hft hseg hiu rfl hack hsyn hak
      refine ⟨?_, ?_⟩
      · rw [hes_u, hrse]
        exact TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync (bufLaw laws) (runsLaw laws)
          (ur := TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)))
          env hmatch0 hrec.records.1 hiu hgo hseg rfl hack hak (fun h => htext0 h.1) hdupiff hentered
          (by rw [htk.send, una2']) (by rw [htk.send, max2']) (by rw [htk.agreed, agr2'])
          (by rw [htk.ends, ends2']) htk.congestion htk.send_cold (by rw [htk.has_rx_ack_window, has2'])
          (by
            rw [htk.last_rx_ack_window, last2']
            change sg.window.val = arv.segment.header.window.toNat
            rw [hseg.window, UInt16.toNat_ofNat']
            have hb : sg.window.val < 65536 := sg.window.hBounds
            exact (Nat.mod_eq_of_lt hb).symm)
          (by cases u <;> simp [TcpLayerTopDataProcBurst.optEntry])
      · rw [hes_u, hrse]
        exact TcpLayerTopDataArriveOtherGoKeptEntry.same_ack_ecn_sync_loss_tail (u := u)
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (hsfin := hsfin)
          (bufLaw laws) (runsLaw laws) env hmatch0 hseg hsyn hgo ht hkf1 htk.send htk.agreed
          tecn hrt_k est2 (by rw [hcl_st]; intro h; cases h) hak hiu rfl rfl rfl
          hready hrb.ecn_off_quiet (Or.inr ⟨fun first => htext0 first.1, hentered⟩)
    · have hrecKept : c2.congestion.recovery = c.congestion.recovery := hNEnt hEn
      have hrsq : rs = quietReaction c c' c.now.val (decide (eceCut c sg)) :=
        TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_quiet hEn
      have hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
        have hlim : c.send.una.val < seq.LIMIT.val :=
          Nat.lt_of_le_of_lt env.una_le_max env.max_lim
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, oldRound, sameRound, _⟩ :=
          TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
            (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
            (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
            env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
            (Nat.le_of_lt env.max_lim) (Or.inr (Or.inl hfw1)) hgo hlift hle
        by_cases hold : ack.val < c.send.una.val
        · exact oldRound hold
        · have hackEq : ack = c.send.una := UScalar.eq_of_val_eq (by omega)
          exact sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
      have hlatch0 : ∀ q, quietReaction c c' c.now.val (decide (eceCut c sg)) ≠ [] →
          fastRetransmitRecord inc.agreed (entries inc.log ++
            [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
              m]) = true →
          c.congestion.recovery = .Fast := by
        by_cases hcut : eceCut c sg
        · exact (TcpLayerTopDataArriveOtherGoEceCut.quiet_cut_step_and_latch_tail (m := m)
            (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr ht hkf1
            hiu hrfin hsyn hack hnoadv hgo htk.send htk.congestion htk.agreed tecn hrt_k est2
            (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩) hrecKept hcut).2
        · exact (TcpLayerTopDataArriveQuietResidual.est_same_ack_quiet_step_and_latch_of_no_eceCut_tail
            (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr
            ht hkf1 hsyn hack hnoadv hgo htk.send htk.congestion htk.agreed tecn hrt_k est2
            (fun h _ ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩) hrecKept hcut).2
      refine ⟨?_, ?_⟩
      · rw [hes_u, hrsq]
        exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_tail (u := u) (x := x)
          (m := m) (bufLaw laws)
          (runsLaw laws) env hmatch0 hseg hsyn hack hgo ht htk.send htk.congestion htk.ends
          htk.send_cold htk.agreed htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hnoadv (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
          hrecKept hsent (decide (eceCut c sg)) (fun hne hfr => hlatch0 _ hne hfr)
      · have h0 := TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet_tail (u := u)
          (hsyn' := by rw [hcl_st]; intro h; cases h) (hsfin := hsfin)
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (bufLaw laws)
          (runsLaw laws) env hmatch0
          hseg hsyn hgo ht hkf1 hnoadv htk.send htk.agreed tecn hrt_k est2 hiu rfl rfl rfl hready
          hrb.ecn_off_quiet (fun _ first => htext0 first.1) (fun hc =>
            TcpLayerTopEceCutReaction.eceCut_mayMark hrec.records.2.1 hft
            (by rw [hfw1]; intro h0; cases h0)
            (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv (by rw [hfw1]; intro h0; cases h0))
            rfl hc) hrecKept
          htk.congestion (hrec.records.2.1.cwnd_le_largest hft).1
        rw [hes_u, hrsq]
        exact h0
  obtain ⟨hcong', hecn'⟩ := hcong_ecn
  have hmatch' := peerFin_rowMatchesInc_arm (shiftOff := hrec.records.2.1.shift_off) (hbare := TcpLayerGoReply.emptyOutside_accept hverd)
      (hsc := by
      -- `stream_closed`: the kept join's reaction on an ACK of nothing new (`sc_kept`)
      dsimp only
      have hntwK : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
      have hnclK : c.state ≠ .Closing := by rw [hfw1]; intro h0; cases h0
      have hnssK : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
      refine TcpLayerTopStreamClosedPeerFin.sc_kept env hmatch0 hrec.records.2.1 hft hntwK hnclK hnssK
        hestL hiu ?_ (Or.inl htext0) hgo hlift hnadv htk.congestion
        (TcpLayerTopStreamClosedPeerFin.ru_of_tail tecn) _ _
        (fun hE => TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_entered hE)
        (fun hE => TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_quiet hE)
      exact hseg) (r := r_evs) (hrecv_move := ⟨by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega, hedge'⟩) hrel hR hRows hslot hopen hcs_nm
    hmatch0 env hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hact hgo
    htk ce hce (fun h _ hon => hce_back h hon) none (fun _ h => by cases h)
    hrq (TcpLayerTopCloseArrivePeerFinInputs.peerFin_crossingAckCompatible (mem := mem) (laws := laws) hRows hslot hopen hmatch0 env
      (hmatch0.crossing_offers hft)
      (fun _ hu => absurd (congrArg UScalar.val hu) (by omega)))
    hurg_ok hurg_new
    hreact hrs hstep (Or.inr (Or.inl hcl_st)) hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set
    g_has g_lastw hnag' hop' htos' hhop' hkam' hutm' hun_hi
    (fun hne => hackt_k.elim (fun hs => Nat.lt_of_lt_of_le
      (hmatch0.ack_timer_unacked hft (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).2.2.2.2 (by rwa [hs] at hne)) hun_lo) id)
    (fun htw => absurd htw hntw') (fun htw => absurd htw hntw')
    (fun htw => absurd htw hntw') (fun _ => finC')
    (fun hui' => by
      exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv'
    hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun _ _ => TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inl ⟨rfl,
      TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_single _ _ _ _ _ _⟩))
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
  refine ⟨?_, hrtoEst', k_una⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    (Or.inr (Or.inl hcl_st)) hack_owed' howes' hcms' hclose hring' hearly_cap hearly_runs hirs' hedge'
    (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
    (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcl_st] at h <;> cases h),
      (fun hui' => by
        exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl (fun htw => absurd htw hntw')
    (fun _ => ⟨htw_k, htwf_k⟩) hut_v hidle_pos ⟨hidle_ex.1, hidle_ex.2.1, hidle_ex.2.2.1, hidle_ex.2.2.2,
      KaOwedDue.of_no hkao'⟩ hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk (by rw [hcl_st]; nofun)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le hnow' hrhi hrlo
      (fun _ => by
        rw [tecn]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => by
        rw [tecn]
        exact TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end c2 sg _)
      (fun _ => hrt_k))
    (TcpLayerTopCloseArrivePeerFinResidual.peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm
      hmatch0 env hgo htk (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le howes'
      (fun _ => by
        rw [tecn]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_k))

/-- **The quiet half of the FIN-WAIT-1 kept-join arm of `other_go`** (`KeptJoinFw1QuietSlice`,
SEG.ACK at or below SND.UNA), for the kept-join FIN premise `KeptFinStepOk`: the `ProcOut` of the
receive, from `kept_quiet_adv_reaction_ok`, `fw1_kept_quiet_procRowOk` and
`other_go_procOut_of_procRowOk`: no queued position, the urgent report `urgentReport c c' sg`
(RFC 9293 section 3.10.7.4, sixth check; none when URG is clear), the row in CLOSING. -/
theorem otherGoKeptJoinFw1NonAdv_kept : OtherGoKeptStepOf cookieKey deviceMtu
    (fun M Bf Rn Rw Ow mem laws c c2 c' arv sg ack =>
      @KeptJoinFw1QuietSlice M Bf Rn Rw Ow mem laws c c2 c' arv sg ack ∧
        ¬ c.send.una.val < ack.val) (fun _ _ => KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hsl
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsackArg hclk _ _ _ _ _ _ _ _ _ _ _ _
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hslice, hnadv⟩ := hsl
  have hfw1 : c.state = .FinWait1 := hslice.1
  have hiu : c.send.iss.val < c.send.una.val := hslice.2.1
  have hs0 : sampOf (runsLaw laws) c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have hr0 : rttOf (runsLaw laws) c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
  have hreact := TcpLayerTopDataArriveOtherGoKeptQuiet.advReactionOk_urg_of_noCong u
    (kept_quiet_adv_reaction_ok (config := config) (key := key) (net := net)
      (bts := bts) (m := m) (ce := ce) (tv := tv) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv)
  have hreactN := TcpLayerTopDataArriveOtherGoKeptQuiet.advReactionOk_urg_of_noCong u
    (peerFin_nonAdv_advReactionOk (config := config) (key := key) (net := net) (bts := bts) (m := m)
      (ceHon := ce && ecnOn c) (q := []) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv)
  have htext : KeptJoinTextFw laws c arv sg := hslice.2.2
  have ht : TakesText c.state := Or.inr (Or.inl hfw1)
  have hrfin : c.recv.fin = false :=
    takesText_recv_fin hRows hslot hmatch0 hrec.records.2.1.recv_fin_state ht
  have hkf1 : TextAckKept c sg :=
    textAckKept_of_not_advancing hR hRows hslot hcs_nm hmatch0 (fun a ha => by
      rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact hnadv)
  obtain ⟨-, -, -, -, -, -, -, -, hrepU, -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin htext
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hlog : ∀ samp,
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] samp
      (∀ n, u = some n →
        phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
        (peerFinSeq inc.agreed inc.proto).isNone = true ∧
        ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
          (receivedStream (entries inc.log)).length < uOff ∧
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true ∧
          n = uOff - (receivedStream (entries inc.log)).length) ∧
      (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
        (peerFinSeq inc.agreed inc.proto).isNone = true →
        ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
          (receivedStream (entries inc.log)).length < uOff →
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true →
          ∃ n, u = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) := by
    intro samp x
    have hready : established inc.agreed (inc.proto ++ [.received x]) = true :=
      TcpLayerTopCloseArriveClosingGoTiming.established_snoc_rx inc.agreed inc.proto x hsyn hestL
    exact TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
      (x := x) hmatch0.butKarn hft (by rw [hfw1]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
      hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)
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
  obtain ⟨hurgN_ok, hurgN_new⟩ := hlog none
  obtain ⟨hcl', hstep, hok, hestR, kuna⟩ := fw1_kept_quiet_procRowOk (s' := s') hrel hR hRows hNB hDue
    hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
    hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hbts hslice hnadv hrep hsackArg hclk hurgN_ok
    hurgN_new hreactN
  obtain ⟨hurg_ok, hurg_new⟩ := hlog (sampOf (runsLaw laws) c sg.stamps ack tv)
  subst hbts
  exact ⟨ce && ecnOn c, [], sampOf (runsLaw laws) c sg.stamps ack tv, _, _, u,
    other_go_procOut_of_procRowOk (hloss :=
      fun t y h => TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_loss_una
        c c2 c' ack sg c.now.val t y kuna h) [] u none false
      (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun _ hu => absurd (congrArg UScalar.val hu) (by omega))
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      hurg_ok hurg_new
      hreact
      (fun e he =>
        (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1)
      (by rw [hs0, hr0]; exact hstep)
      hnone' hsome (by rw [hs0, hr0]; exact hok) (by rw [hcl']; trivial)
      (by rw [hs0, hr0]; exact hestR)⟩

end TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet
