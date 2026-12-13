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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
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
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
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
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.EstAdvKeptJoinReactionOk
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.KeptJoinTimers
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.OtherGoKeptJoinAdvKept
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Sync.KeptJoinStateSyncFwOpen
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
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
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
open TcpLayerTopDataArriveQuietResidual (KeptJoinQuietSlice KeptJoinUrgSlice OtherGoKeptStepOf KeptFinStepOk KeptJoinCase
  OtherGoKeptJoinStep otherGoKeptStepOf_or3 other_go_procOut_of_procRowOk)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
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

namespace TcpLayerTopDataArriveOtherGoKeptQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`ProcRowOk` of the row a `KeptJoinQuietSlice` receive leaves**: CLOSE-WAIT, the
reports kept, the processed decision with no queued position (the FIN's run was the last
held run), no RTT sample (SEG.ACK at or below SND.UNA), no congestion record in the burst,
the quiet reaction after it. The analog of
`TcpLayerTopDataArriveOtherGoKeptFin.peerFin_est_kept_adv_procRowOk` with the ACK-check
fields of `TcpLayerTopCloseArrivePeerFinResidual.peerFin_est_bare_nonAdv_procRowOk`
(`peerFin_nonAdv_rto_last_karn_urgent`, the same-ACK walk for the retransmission fields)
and the same-ACK row lemmas over the receive tail (`same_ack_cong_sync_slice_tail`,
`same_ack_ecn_sync_quiet_tail`). -/
theorem peerFin_est_kept_quiet_procRowOk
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
    (hbts : bts = tcpOcts bytes.val)
    (htext : TcpLayerTopDataArriveOtherGoKeptFin.KeptJoinText laws c arv sg)
    (hcls : ack.val ≤ c.send.una.val)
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
      (entries inc.log) (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) m none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false (inc.own.any Ev.isRebuilt))
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] none) m ::
        burstEs c.now.val none (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none false)
        (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val)) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] none
    let rs := TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t none u none false ++ rs
    let rest := advRest (slotRecordId at_ c) x.t none u none false rs
    c'.state = .CloseWait ∧
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  subst hbts
  intro x rs u es rest
  have htext' := htext
  obtain ⟨hest, hkept, hverd, -, textPosition, -, -, -, newText, -⟩ := htext'
  have hle : ack.val ≤ c.send.una.val := hcls
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hle
  have hnoadv := peerFin_noadv_of_le env hseg hlift hle
  have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have htext0 : sg.text ≠ 0#usize := by
    intro h0
    have : sg.text.val = 0 := by rw [h0]; rfl
    omega
  obtain ⟨hEnt, hNEnt⟩ := TcpLayerTopDataArriveOtherGoKeptEntry.nonAdv_entered_of_nodup env
    hrec.2.1.fast_una_le (fun h => htext0 h.1) hgo hlift hle
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := fun h => by
    rw [hrr] at h; cases h
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨htk, hcw_st, hack_owed', hrfin', hnext', hearly0, hedge', hirs', hrepU, hnow',
    hun_lo, hun_hi, -, -, -, -, -, -, -, hrows'⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFin.kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo
      hrun hbytes htext
  have hclose : c'.reports.close = c.reports.close := by
    cases hn : TcpLayerTopDataGeneralGoTextUrg.urgentNotify c sg
    · rw [hrepU.2 hn]
    · rw [(hrepU.1 hn).1]
  obtain ⟨hcms', howes', hgen, hrt_k, hackt_k, -, htw_k, htwf_k, hrto_fl, hpers_fl,
    hpers_w, hut_v, hidle_pos, hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi,
    hkaf, hus, hos, hlh, hps, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos',
    hhop', hkam', hutm', hon_pr, hpa_eq, hpr_off_eq, hout_since⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFin.kept_join_timers (m := m) (tv := tv) hrel hR hRows hNB hDue
      hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
      hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv htext hclk
  have hst_sync := TcpLayerTopDataArriveOtherGoKeptFin.kept_join_state_sync (m := m) (tv := tv)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce
    hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv htext hclk
  have hesE : ∀ e ∈ es, ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry x.t none u none false (fun e he =>
      (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1.1)
  obtain ⟨hrq, hrecv'⟩ := TcpLayerTopDataArriveOtherGoKeptFin.kept_join_recv (m := m) (tv := tv)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce
    hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv none es rest hesE htext hclk
  have hts' := TcpLayerTopDataArriveOtherGoKeptFin.kept_join_ts_sync (m := m) (tv := tv)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce
    hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv none es rest hesE htext hclk
  have hring' := TcpLayerTopDataArriveOtherGoKeptFin.kept_join_ring (m := m) (tv := tv)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce
    hce_back hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv htext hclk
  have hclk_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  have hnow_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hpr_off := peerFin_hpr_off hRows hslot hft hrec
  -- the ACK check's row and the receive tail's ECN steps
  obtain ⟨ackL, hliftL, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have ackStage := open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hliftL hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hc2est : c2.state = .Established := by rw [hest] at hst2; exact hst2
  have hc2tw : c2.state ≠ .TimeWait := by rw [hc2est]; intro h0; cases h0
  have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
  have tecn := peerFin_tail_ecn env hseg hrst hsyn hack hverd hpass hgo hrun
    (by rw [hrecv2]; exact env.next_lim) hfromtw2
  rw [hlift] at hliftL
  have hack_eq0 : ackL = ack := (TcpLayerArrive.ok_inj hliftL).symm
  rw [hack_eq0] at hlo hhi
  -- the reactions
  have hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val := fun e he =>
    (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1
  have hrs_nortt : ∀ e ∈ rs, e.isRtt = false := fun e he =>
    (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).2
  have hes : ∀ e ∈ es, ReactEntry e := hesE
  have hes_nortt : ∀ e ∈ es, e.isRtt = false := burstEs_nortt hrs_nortt
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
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
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
      (Or.inl hest) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
    rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
      TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
    exact h0
  obtain ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩ := peerFin_nonAdv_rto_last_karn_urgent
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (m := m) (bts := tcpOcts bytes.val) hRows hslot
    hopen hmatch0 env hseg hack (Or.inr htext0) hgo htk hlift hnadv hiss_max hestL hready hes
    hes_nortt hrec.1.rto_est_sync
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
    peerFin_bare_owed_sync hmatch0 env hft hgo htk
      (fun h => by
        have o_un := ((hRows.slot_wf at_ c hslot).connected hft).una_le_next
        have := congrArg UScalar.val h; omega)
      rfl hverd hes hack_owed'
      (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
      (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
      hedge'
  -- `retrans_sync` and `retrans_timer_ge_lastSend` on an ACK of nothing new: the shared
  -- same-ACK walk (`same_ack_retrans_walk`, `same_ack_retrans_sync_row`) and the ACK stage's
  -- kept-or-armed timer, as in `peerFin_est_bare_nonAdv_procRowOk`.
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hrange : TcpEffect.AckInside c ack :=
    TcpEffect.inside_of_go _ _ _ _ hgo hlift
  have k_una : c'.send.una = c.send.una := by
    obtain ⟨ack', step', c2', hstep', hlift', hout, hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl
    rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
    have hrangeInside : TcpEffect.AckInside c ack :=
      TcpEffect.AckInside.of_out hout (by intro h; cases h)
    have huna2 := (hin2' hrangeInside).una_after
    rw [htk.send, huna2]; simp [hnadv]
  have hretrans' : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    obtain ⟨w_zero, w_nz⟩ :=
      TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
        (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inl hest) hgo hlift hle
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
      (by rw [hest]; intro h; cases h) (Nat.le_of_lt hiu) env.una_le_max env.flight_le k_una g_max hidle'
      (by simpa only [decide_eq_true hiu] using hsa1) huna1
      (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
      (fun _ hz => by
        rw [htk.retrans, hout_since]
        exact w_zero hiu (by rwa [htk.send] at hz))
      (fun h0 h1 => by
        rw [htk.retrans, hout_since]
        exact w_nz.1 h0 (by rwa [htk.send] at h1))
      (fun before => (Nat.not_le_of_lt hiu before).elim)
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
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
    have hc2r : c2 = r := (r_after.1 (by simp [hfin_none])).2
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
  have hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) :=
    fun _ hq => htext0 hq.1
  have hes_u : es = TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)) ++
      rs := by
    show ([] ++ TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)) ++
      [] ++ []) ++ rs = _
    rw [List.nil_append, List.append_nil, List.append_nil]
  have hcong_ecn : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) := by
    by_cases hEn : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
    · -- The SACK entry (RFC 6675 section 5): the loss reaction.
      obtain ⟨hentered, hua⟩ := hEnt hEn
      have hrse : rs = TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c) :=
        TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_entered hEn
      obtain ⟨lifted0, liftRun0, -, exactAck⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      rw [hlift] at liftRun0
      have hal : ack = lifted0 := TcpLayerArrive.ok_inj liftRun0
      have hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val :=
        exactAck.mpr (hal.symm.trans hua)
      obtain ⟨una2, max2, ends2, agr2, has2, last2⟩ :=
        TcpLayerTopCloseArrivePeerFinInputs.peerFin_nonAdv_ack_row (mem := mem) (laws := laws) env hgo hlift hle
      have hdupiff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (x := x) (bufLaw laws)
        (runsLaw laws) env hmatch0 hft hseg hiu rfl hack hsyn hak
      refine ⟨?_, ?_⟩
      · rw [hes_u, hrse]
        exact TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync (bufLaw laws) (runsLaw laws)
          (ur := TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (Report.urgent n)))
          env hmatch0 hrec.1 hiu hgo hseg rfl hack hak (fun h => htext0 h.1) hdupiff hentered
          (by rw [htk.send, una2]) (by rw [htk.send, max2]) (by rw [htk.agreed, agr2])
          (by rw [htk.ends, ends2]) htk.congestion htk.send_cold (by rw [htk.has_rx_ack_window, has2])
          (by
            rw [htk.last_rx_ack_window, last2]
            change sg.window.val = arv.segment.header.window.toNat
            rw [hseg.window, UInt16.toNat_ofNat']
            have hb : sg.window.val < 65536 := sg.window.hBounds
            exact (Nat.mod_eq_of_lt hb).symm)
          (by cases u <;> simp [TcpLayerTopDataProcBurst.optEntry])
      · rw [hes_u, hrse]
        exact TcpLayerTopDataArriveOtherGoKeptEntry.same_ack_ecn_sync_loss_tail (u := u)
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hsfin := fun at' h => by rw [hfin_none] at h; cases h)
          (bufLaw laws) (runsLaw laws) env hmatch0 hseg hsyn hgo (Or.inl hest)
          (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) htk.send htk.agreed
          tecn hrt_k (hc2est.trans hest.symm) (by rw [hcw_st]; intro h; cases h) hak hiu rfl rfl rfl
          hready hrb.ecn_off_quiet (Or.inr ⟨fun first => htext0 first.1, hentered⟩)
    · have hrecKept : c2.congestion.recovery = c.congestion.recovery := hNEnt hEn
      have hsentKept : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 :=
        quiet_sackRoundRead env hmatch0 hest hgo hlift hle hrecKept
      have hrsq : rs = quietReaction c c' c.now.val (decide (eceCut c sg)) :=
        TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_quiet hEn
      have hlatch : quietReaction c c' x.t (decide (eceCut c sg)) ≠ [] →
          fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
          c.congestion.recovery = .Fast := by
        intro hne hfr
        by_cases hcut : eceCut c sg
        · exact (TcpLayerTopDataArriveOtherGoEceCut.est_quiet_cut_step_and_latch_tail (m := m)
            (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr hest hsyn
            hack hnoadv hgo htk.send htk.congestion htk.agreed tecn hrt_k
            (hc2est.trans hest.symm) (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩) hrecKept hcut).2 _ hne hfr
        obtain ⟨-, hl⟩ :=
          TcpLayerTopDataArriveQuietResidual.est_same_ack_quiet_step_and_latch_of_no_eceCut_tail
            (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
            hsyn hack hnoadv hgo htk.send htk.congestion htk.agreed tecn hrt_k (hc2est.trans hest.symm) (fun h _ ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
            hrecKept hcut
        exact hl _ hne hfr
      have hcong' : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
          (procInc inc (Entry.received x m :: es)) := by
        rw [hes_u, hrsq]
        exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_tail (u := u) (x := x) (m := m)
          (bufLaw laws)
          (runsLaw laws) env hmatch0 hseg hsyn hack hgo (Or.inl hest) htk.send htk.congestion htk.ends
          htk.send_cold htk.agreed htk.has_rx_ack_window htk.last_rx_ack_window hiu rfl hnoadv (fun h ⟨a, b, g, _⟩ => hquietc h ⟨a, b, g⟩)
          hrecKept hsentKept (decide (eceCut c sg)) hlatch
      have hecn' : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
          (procInc inc (Entry.received x m :: es)) := by
        have h0 := TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet_tail (u := u)
          (hsyn' := by rw [hcw_st]; intro h; cases h) (hsfin := fun at' h => by rw [hfin_none] at h; cases h)
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (bufLaw laws) (runsLaw laws)
          env hmatch0
          hseg hsyn hgo (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hnoadv htk.send htk.agreed tecn hrt_k (hc2est.trans hest.symm) hiu rfl rfl rfl hready
          hrb.ecn_off_quiet (fun _ first => htext0 first.1) (fun hc => TcpLayerTopEceCutReaction.eceCut_mayMark hrec.2.1 hft
            (by rw [hest]; intro h0; cases h0)
            (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv (by rw [hest]; intro h0; cases h0))
            rfl hc) hrecKept
          htk.congestion (hrec.2.1.cwnd_le_largest hft).1
        rw [hes_u, hrsq]
        exact h0
      exact ⟨hcong', hecn'⟩
  obtain ⟨hcong', hecn'⟩ := hcong_ecn
  have hmatch' := peerFin_rowMatchesInc (hsc := by
      -- `stream_closed`: the kept join's reaction on an ACK of nothing new (`sc_kept`)
      dsimp only
      have hntwK : c.state ≠ .TimeWait := by rw [hest]; intro h0; cases h0
      have hnclK : c.state ≠ .Closing := by rw [hest]; intro h0; cases h0
      have hnssK : c.state ≠ .SynSent := by rw [hest]; intro h0; cases h0
      refine TcpLayerTopStreamClosedPeerFin.sc_kept env hmatch0 hrec.2.1 hft hntwK hnclK hnssK
        hestL hiu ?_ (Or.inl htext0) hgo hlift hnadv htk.congestion
        (TcpLayerTopStreamClosedPeerFin.ru_of_tail tecn) _ _
        (fun hE => TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_entered hE)
        (fun hE => TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_quiet hE)
      exact hseg) (r := r_evs) (hrecv_move := ⟨by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega, hedge'⟩) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hact hgo htk
    ce hce (fun h _ hon => hce_back h hon) none (fun _ h => by cases h)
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
    hsnd (by rw [hs0] at hst_sync; exact hst_sync) hrecv'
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
  refine ⟨hcw_st, ?_, hrtoEst'⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    (Or.inl hcw_st) hack_owed' howes' hcms' hclose hring' hearly_cap hearly_runs hirs' hedge'
    (by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega)
    (by rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h => by rcases h with h | h <;> rw [hcw_st] at h <;> cases h),
      (fun hui' => by
        exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w (fun htw => absurd htw hntw')
    (fun _ => ⟨htw_k, htwf_k⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le hnow' hrhi
      (fun _ => by
        rw [tecn]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_k))
    (TcpLayerTopCloseArrivePeerFinResidual.peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm
      hmatch0 env hgo htk (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le howes'
      (fun _ => by
        rw [tecn]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => hrt_k))

/-- **The `KeptJoinQuietSlice` arm of `other_go`** (arms B2b and B2c): the
`ProcOut` of the receive, from `kept_quiet_adv_reaction_ok`,
`kept_quiet_reaction_step`, `peerFin_est_kept_quiet_procRowOk` and
`other_go_procOut_of_procRowOk`: no queued position, no urgent report (URG
clear), the reports kept. -/
theorem otherGoKeptJoinQuiet_kept : OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinQuietSlice (fun _ _ => KeptFinStepOk) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m
    sg bytes netR decoded sack sack_len ce ack hslice
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfinOk hingress hact hgo hrun
    hlift hsackArg hclk _ _ _ _ _ _ _ _ _ _ _ _
  have hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment := hfinOk
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hest : c.state = .Established := hslice.1
  have hurg : arv.segment.header.flags.urg = false := hslice.2.2.2.1
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hslice.2.2.2.2.1
  have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
  have hr0 : rttOf c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
    (by rw [hest]; intro h0; cases h0)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hreact := kept_quiet_adv_reaction_ok (config := config) (key := key) (net := net)
    (bts := bts) (m := m) (ce := ce) (tv := tv) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
  have htext := TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_quiet hslice
  obtain ⟨htk, tecn, hrt_k, hc2est⟩ := kept_join_ack_tail (s' := s') (m := m) (tv := tv) hrel hR
    hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
    hnet hloc hdst hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv htext hclk
  have hstep : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
    kept_reaction_step (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm
    hmatch0 hrec env hnow hseg hnet hrr hsyn hack hgo hlift htext hslice.2.2.2.2.1 hrep
    hsackArg htk tecn hrt_k hc2est none
  have hu0 : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none := by
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport
    rw [TcpLayerTopDataArriveOtherGoKeptFin.urgentNotify_of_no_urg hseg hurg]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, hrepU, -⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFin.kept_join_step hRows hslot env hseg hrst hsyn hack (hfin) hgo
      hrun hbytes htext
  have hrep' : c'.reports = c.reports :=
    hrepU.2 (TcpLayerTopDataArriveOtherGoKeptFin.urgentNotify_of_no_urg hseg hurg)
  obtain ⟨hcw', hok, hestR⟩ := peerFin_est_kept_quiet_procRowOk (s' := s') hrel hR hRows hNB hDue
    hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
    hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hbts htext
    hslice.2.2.2.2.1 hclk
    (fun n hn => by rw [hu0] at hn; cases hn)
    (fun _ _ uOff hu _ _ => by
      rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu; cases hu)
    (by rw [hu0]; have h := hreact; rw [hs0, hr0] at h; exact h) (by rw [hu0, hbts]; exact hstep)
  simp only [hu0] at hok hestR
  subst hbts
  exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _, none,
    other_go_procOut_of_procRowOk (hloss := fun t y h => by
        have tailUna := (TcpLayerTopDataArriveOtherGoKeptFinWaitSync.ack_go_fin_una
          (laws := laws) env (by rw [hest]; exact Or.inl rfl) hgo hlift).2.1
        have sameUna : c'.send.una = c.send.una := by rw [htk.send, tailUna, ite_eq_right hnadv]
        exact TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_loss_una
          c c2 c' ack sg c.now.val t y sameUna h) [] none none false
      (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val)
      hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
      hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
      (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
      (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
      (fun _ h0 => by cases h0)
      (by
        intro _ _ _ uOff hu
        rw [TcpLayerTopCloseArrivePeerFinInputs.rxUrgentOffset_none_of_no_urg _ _ _ hurg] at hu
        cases hu)
      hreact
      (fun e he =>
        (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1)
      (by rw [hs0, hr0]; exact hstep)
      (fun _ => by unfold rowPendingReports; rw [hrep']; exact ⟨rfl, rfl⟩)
      (fun _ h0 => by cases h0) (by rw [hs0, hr0]; exact hok) (by rw [hcw']; trivial)
      (by rw [hs0, hr0]; exact hestR)⟩

/-- **The urgent report of a `KeptJoinUrgSlice` receive against the log** (
RFC 9293 section 3.10.7.4, sixth check): `urgentReport c c' sg` is the report
`proc_rx_react_burst_ok` takes (`hurg_ok`, `hurg_new`), as
`TcpLayerTopDataGeneralGoTextUrg.urgent_report_log`: the retained FIN is not yet taken
in the log (`peerFinSeq` is none), and the run's `note_urgent` reads the row the ACK
and ECN steps left, whose RCV.NXT, RCV.UP, receive buffer and signalled flag are `c`'s. -/
theorem kept_urg_report_log
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (_hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (_hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (_hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (_hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (_hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (_hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (_hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (_hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (_hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (_hce : ce = true → arv.ce = true)
    (_hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (_hnet : network inc.pair = some net)
    (_hloc : m.localAddress = inc.pair.localSocket.address)
    (_hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (_hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (_hrr : arv.returnRoute = none)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (_hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (_hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (_htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack)
    (_hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    ∀ q samp,
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      (∀ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n →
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
          ∃ n, TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = some n ∧
            n = uOff - (receivedStream (entries inc.log)).length) := by
  intro q samp x
  have hest : c.state = .Established := hslice.1
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
    (by rw [hest]; intro h0; cases h0)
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
  obtain ⟨-, -, -, -, -, -, -, -, hrepU, -⟩ :=
    TcpLayerTopDataArriveOtherGoKeptFin.kept_join_step hRows hslot env hseg hrst hsyn hack hfin hgo
      hrun hbytes (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
  exact TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
    (x := x) hmatch0.butKarn hft (by rw [hest]; intro h0; cases h0) (by rw [env.phase]; intro h0; cases h0)
    hrfin hseg (phase_synchronized_of_established hready) rfl (fun ht => (hrepU.1 ht).2)

/-- **`ProcRowOk` of the row a `KeptJoinUrgSlice` receive leaves on an advancing
ACK**: `peerFin_est_kept_adv_procRowOk` with the urgent report
`urgentReport c c' sg` in the burst. -/
theorem kept_urg_adv_procRowOk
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
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hcls : c.send.una.val < ack.val)
    (hstep : ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++
        Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) m ::
        burstEs c.now.val (rttOf c sg.stamps ack tv) (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
          (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg))
      (pinReaction c c2 c' ack sg c.now.val)) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] (sampOf c sg.stamps ack tv)
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let es := burstEs x.t (rttOf c sg.stamps ack tv) u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val
    let rest := advRest (slotRecordId at_ c) x.t (rttOf c sg.stamps ack tv) u (pinCong c c2 c' ack)
      (pinCwndRed c c2 ack sg) (pinReaction c c2 c' ack sg c.now.val)
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  intro x u es rest
  obtain ⟨hurg_ok, hurg_new⟩ := kept_urg_report_log (s' := s') (m := m) (tv := tv) hrel hR hRows
    hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet
    hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk [] (sampOf c sg.stamps ack tv)
  have hreact := kept_urg_adv_reaction_ok (s' := s') (bts := bts) (m := m) (tv := tv) hrel hR
    hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
    hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk hcls
  exact (TcpLayerTopDataArriveOtherGoKeptFin.peerFin_est_kept_adv_procRowOk (s' := s') hrel hR
    hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
    hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv
    (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
    hcls hclk hurg_ok hurg_new (hreact [] u) hstep).2

/-- **`ProcRowOk` of the row a `KeptJoinUrgSlice` receive leaves on a quiet ACK**
`peerFin_est_kept_quiet_procRowOk` with the urgent report
`urgentReport c c' sg` in the burst. -/
theorem kept_urg_quiet_procRowOk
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
    (hslice : KeptJoinUrgSlice laws c c2 c' arv sg ack)
    (hclk : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hcls : ack.val ≤ c.send.una.val) {ds : fictionet_proto_tcp.segment.Summary}
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (hbts : bts = tcpOcts bytes.val) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) [] none
    let u := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    let rs := TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val
    let es := burstEs x.t none u none false ++ rs
    let rest := advRest (slotRecordId at_ c) x.t none u none false rs
    ProcRowOk mem laws config key cookieKey deviceMtu s' (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
      at_ c' (procInc inc (Entry.received x m :: es)) ∧
    TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
  intro x u rs es rest
  have hest : c.state = .Established := hslice.1
  have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hcls
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
    (by rw [hest]; intro h0; cases h0)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
  have hreact := advReactionOk_urg_of_noCong u
    (peerFin_nonAdv_advReactionOk (config := config) (key := key) (net := net) (bts := bts) (m := m)
      (ceHon := ce && ecnOn c) (q := []) hmatch0 env hft hiss_max hseg hack hgo hlift hnadv)
  obtain ⟨htk, tecn, hrt_k, hc2est⟩ := kept_urg_ack_tail (s' := s') (m := m) (tv := tv) hrel hR
    hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
    hnet hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk
  have hstep : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
    kept_reaction_step (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm
    hmatch0 hrec env hnow hseg hnet hrr hsyn hack hgo hlift
    (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice) hcls hrep hsackArg htk tecn hrt_k
    hc2est (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
  obtain ⟨hurg_ok, hurg_new⟩ := kept_urg_report_log (s' := s') (m := m) (tv := tv) hrel hR hRows
    hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet
    hloc hdst hsrc hrr hrst hsyn hack hfin hact hgo hrun hlift htv hslice hclk [] none
  exact (peerFin_est_kept_quiet_procRowOk (s' := s') hrel hR hRows hNB hDue hslot hcs_nm hmatch0
    hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc hrr hrst hsyn hack
    hfin hact hgo hrun hlift htv hbts (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice)
    hcls hclk hurg_ok hurg_new hreact (by rw [hbts]; exact hstep)).2

/-- **The `KeptJoinUrgSlice` arm of `other_go`**: the text that reaches the
retained FIN carries URG (RFC 9293 section 3.10.7.4, sixth check: RCV.UP is
raised and the user is told of urgent data, then the eighth check takes the
FIN), on the advancing ACK of `otherGoKeptJoinAdv` or the quiet ACK of
`otherGoKeptJoinQuiet`; the urgent report is `urgentReport c c' sg`. -/
theorem otherGoKeptJoinUrg_kept : OtherGoKeptStepOf cookieKey deviceMtu @KeptJoinUrgSlice (fun _ _ => KeptFinStepOk) := by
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
  obtain ⟨hcw', hsome, hnone⟩ := kept_urg_reports (s' := s') (m := m) (tv := tv) hrel hR hRows
    hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet
    hloc hdst hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk
  have hlog := kept_urg_report_log (s' := s') (m := m) (tv := tv) hrel hR hRows hNB hDue hslot
    hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst hsrc
    hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk
  have hnone' : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c :=
    fun h0 => by unfold rowPendingReports; rw [hnone h0]; exact ⟨rfl, rfl⟩
  rcases hslice.2.2.2.2.1 with hcls | hcls
  · have hreact := kept_urg_adv_reaction_ok (s' := s') (bts := bts) (m := m) (tv := tv) hrel hR
      hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
      hnet hloc hdst hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk hcls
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
      kept_urg_tail_keep hRows hslot env hseg hrst hsyn hack (hfin) hgo hrun hbytes hslice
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
              (sampOf c sg.stamps ack tv)) m ::
            burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg (pinCong c c2 c' ack)
              (pinCwndRed c c2 ack sg))
          (pinReaction c c2 c' ack sg c.now.val) := fun q optUrg =>
      peerFin_est_bare_adv_reaction_step (optRtt := rttOf c sg.stamps ack tv) (q := q)
        (optUrg := optUrg) hR hcs_nm hmatch0 hrec env (Or.inl hest) hiu hseg hsyn hack hgo hlift
        hcls hack_le tailSend tailCong (by rw [tailState]; trivial) hrep hsack
        (fun at' h0 => by rw [hfinN] at h0; cases h0) htime
        (by simpa [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerTopDataProcBurst.optEntry] using
          hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv) none none q)
    obtain ⟨hok, hestR⟩ := kept_urg_adv_procRowOk (s' := s') (m := m) (tv := tv) hrel hR hRows hNB hDue
      hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
      hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk hcls
      (hstep [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
    obtain ⟨hurg_ok, hurg_new⟩ := hlog [] (sampOf c sg.stamps ack tv)
    exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _,
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg,
      other_go_procOut_of_procRowOk (hloss :=
        TcpLayerTopCloseArrivePeerFinResidual.pinReaction_loss_una c c2 c' ack sg c.now.val)
        [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
        (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) (pinReaction c c2 c' ack sg c.now.val)
        hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce hce_back
        hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
        (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
        (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
        hurg_ok hurg_new
        (hreact [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
        (fun e he => ((pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg)
          (t := c.now.val)).1 e he).1)
        (hstep [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg))
        hnone' hsome hok (by rw [hcw']; trivial) hestR⟩
  · have hnadv : ¬ c.send.una.val < ack.val := Nat.not_lt.mpr hcls
    have hs0 : sampOf c sg.stamps ack tv = none := by unfold sampOf; simp [hnadv]
    have hr0 : rttOf c sg.stamps ack tv = none := by unfold rttOf; simp [hnadv]
    have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
    have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
    have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen
      (by rw [hest]; intro h0; cases h0)
    have hiu : c.send.iss.val < c.send.una.val := by
      have := env.iss_le_una
      have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
      omega
    have hiss_max : c.send.iss.val < c.send.max.val := Nat.lt_of_lt_of_le hiu env.una_le_max
    have hreact := advReactionOk_urg_of_noCong (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
      (kept_quiet_adv_reaction_ok (config := config) (key := key) (net := net)
        (bts := bts) (m := m) (ce := ce) (tv := tv) hmatch0 env hft hiss_max hseg hack hgo hlift
        hnadv)
    obtain ⟨htk, tecn, hrt_k, hc2est⟩ := kept_urg_ack_tail (s' := s') (m := m) (tv := tv) hrel hR
      hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back
      hnet hloc hdst hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk
    obtain ⟨hok, hestR⟩ := kept_urg_quiet_procRowOk (s' := s') (m := m) (tv := tv) hrel hR hRows hNB hDue
      hslot hcs_nm hmatch0 hrec env hnow hrecv hseg hbytes hdata hdisc hce hce_back hnet hloc hdst
      hsrc hrr hrst hsyn hack (hfin) hact hgo hrun hlift htv hslice hclk hcls hrep hsack hbts
    have hstep : TcpLayerTopDataGeneralGoReact.ReactionStep deviceMtu _ _ _ _ _ _ _ := fun {_ _} =>
      kept_reaction_step (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm
      hmatch0 hrec env hnow hseg hnet hrr hsyn hack hgo hlift
      (TcpLayerTopDataArriveOtherGoKeptFin.keptJoinText_of_urg hslice) hcls hrep hsack htk tecn hrt_k
      hc2est (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
    obtain ⟨hurg_ok, hurg_new⟩ := hlog [] (sampOf c sg.stamps ack tv)
    subst hbts
    exact ⟨ce && ecnOn c, [], sampOf c sg.stamps ack tv, _, _,
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg,
      other_go_procOut_of_procRowOk (hloss := fun t y h => by
        have tailUna := (TcpLayerTopDataArriveOtherGoKeptFinWaitSync.ack_go_fin_una
          (laws := laws) env (by rw [hest]; exact Or.inl rfl) hgo hlift).2.1
        have sameUna : c'.send.una = c.send.una := by rw [htk.send, tailUna, ite_eq_right hnadv]
        exact TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_loss_una
          c c2 c' ack sg c.now.val t y sameUna h) [] (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) none
        false (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction c c2 c' ack sg c.now.val)
        hrel hR hRows hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg rfl hrep hdisc hce hce_back
        hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hingress hact hgo hrun hlift htv
        (fun hfw1 => by rw [hest] at hfw1; cases hfw1)
        (TcpLayerTopCloseArrivePeerFinInputs.receiveQueueOk_nil _ _ _ rfl)
        hurg_ok hurg_new
        hreact
        (fun e he =>
          (TcpLayerTopDataArriveOtherGoKeptEntry.keptReaction_facts c c2 c' ack sg c.now.val e he).1)
        (by rw [hs0, hr0]; exact hstep)
        hnone' hsome (by rw [hs0, hr0]; exact hok) (by rw [hcw']; trivial)
        (by rw [hs0, hr0]; exact hestR)⟩

end TcpLayerTopDataArriveOtherGoKeptQuiet
