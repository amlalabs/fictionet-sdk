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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.S.OutOfPartsIss
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Fin.Step.ActiveCloseOfCloseRequested
import TcpLayer.Lemmas.Close.Arrive.LastSend
import TcpLayer.Lemmas.Close.Arrive.PeerFin.AckDataKept
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.AdvAck
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinNonAdvEcnSync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.FinWait1.PeerFinAdvOfSynUnacked
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.LeafFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.OpenFields
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Pin
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinProcRowOkOfMatch
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRetransmitArmed
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RowMatch.PeerFinRowMatchesIncOfAckTimer
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Rfc.SnocReceivedCloseReads
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Adv.Fw1AdvTwUnaMax
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Sync.KeptJoinStateSyncFwOpen
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinRingFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Timers.KeptJoinTimersFw
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait.Ts
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Go.Bare
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AdvancingAckUrgentSync
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Answer
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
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
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Frame.Fields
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
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

/-! # FIN-WAIT-1 at SND.UNA = ISS, an ACK of our SYN, text reaching a retained FIN (`TcpLayerTopDataArriveOtherGoKeptFinWaitIssAdv`)

RFC 9293 section 3.10.4 and 3.10.7.4: on the row a CLOSE in SYN-RECEIVED left (SND.UNA = ISS), an
ACK of our SYN (SEG.ACK = ISS + 1) keeps FIN-WAIT-1 and one of our SYN and FIN (ISS + 2) enters
FIN-WAIT-2; in-order text reaching the held FIN then takes it: CLOSING, or TIME-WAIT. The ACK
establishes the log: the first congestion record (`synRecv_adv_reaction_none`,
`synRecv_go_cong_sync`), the RTO from `begin_data` and the ACK's sample
(`establishing_ack_rto_sync`), `snd_sync` from `go_snd_sync_syn` (as `Fw1IssAdv`). Native witness:
`layers/tcp/tests/suite/fin_wait_1_at_iss_kept_fin_join.rs`.
-/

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
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf KeptJoinFw1QuietSlice
  OtherGoKeptJoinFw1QuietStep)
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

open TcpLayerTopDataArriveOtherGoKeptFinWaitAdv
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitIssAdv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **FIN-WAIT-1 at SND.UNA = ISS, an ACK of our SYN (and FIN), text reaching a retained FIN**: the
row moves to CLOSING, or through FIN-WAIT-2 to TIME-WAIT. -/
theorem fw1_iss_kept_adv_procRowOk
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
    (hfw1 : c.state = .FinWait1) (hui : c.send.una = c.send.iss)
    (htext : KeptJoinTextFw laws c arv sg)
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
  have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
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
  have hkf1 : TextAckKept c sg := by
    refine fun _ a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩
    · rw [hlift] at ha
      obtain rfl := TcpLayerArrive.ok_inj ha
      exact absurd hadv hna
    · rw [hfw1] at h2; cases h2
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
    hut_v, hidle_pos, hidle_ex, hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi,
    hkaf, hus, hos, hlh, hps, hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos',
    hhop', hkam', hutm', hkao', hon_pr, hpa_eq, hpr_off_eq, hout_since⟩ :=
    kept_join_timers_fw hRows hNB hslot hcs_nm hmatch0 env hseg hrst hsyn hack hfin hgo hrun hbytes
      hkf1 hrfin htext (fun h0 => by rw [hfw1] at h0; cases h0)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot)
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
  have hiss_max : c.send.iss.val < c.send.max.val := by omega
  have hss0 := hmatch0.snd_sync hft hiss_max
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
  -- SND.UNA = ISS (the row a CLOSE in SYN-RECEIVED left, RFC 9293 section 3.10.4): the old log is
  -- not established, and this ACK acknowledges our SYN (the facts `Fw1IssAdv` reads)
  have hflI : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hnss : c.state ≠ .SynSent := by rw [hfw1]; intro h0; cases h0
  have hntw0 : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
  have hnest : established inc.agreed inc.proto = false := by
    unfold established; rw [hss0.2.2.2.1, hui]; simp
  have hlast0 : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hmem0 : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast0
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem0
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have records := htr.congestion_records
  have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
    TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established records hnest
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h0 := noCong (entries inc.log).length
    rwa [List.take_length] at h0
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment records hnest
    hmatch0.no_pending_obl
  obtain ⟨hcong0I, -⟩ := hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui
  have hmax2I := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  have hlt62 : c.recv.next.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
    exact env.next_lim
  obtain ⟨pos, hpos, -⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hlt62)
  obtain ⟨ackL0, hliftL0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hackE0 : ackL0 = ack := by rw [hlift] at hliftL0; exact (TcpLayerArrive.ok_inj hliftL0).symm
  rw [hackE0] at hlo0 hhi0
  have hcover : ack.val ≤ c.send.iss.val + 1 ∨
      ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1 := by
    have hlen := hmatch0.syn_unacked_no_text hft hui hfw1
    have hmb := hRows.send_max_le_buf at_ c hslot hft
    have hlenv : c.send_buffer.len.val = 0 := by
      have h0 := congrArg UScalar.val hlen
      have hz : (0#usize : Usize).val = 0 := rfl
      omega
    unfold textStart at hmb
    cases hf : c.send.fin with
    | Sent at' =>
      have := (hflight at' hf).2
      exact Or.inr ⟨at', rfl, by omega⟩
    | None =>
      left
      simp only [hf] at hmb
      omega
    | Queued =>
      left
      simp only [hf] at hmb
      omega
  have n_rec : c2.congestion.recover = c.congestion.recover :=
    (TcpLayerTopCloseArrivePeerFinResidual.peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui
      hgo hlift hpos hlo0 hhi0 hadv).2.2.2.2.2.1
  obtain ⟨n_mss, n_dup, n_nf, n_prev, -, n_ep⟩ :=
    TcpLayerTopCloseArriveClosingGoClassS.closing_iss_ack_cong (bufLaw laws) (runsLaw laws) hgo
      (Or.inl hfw1) hui env.sacked env.send_buf env.flight.planning.bounds env.cong env.iss_lo env.max_lim env.send_shift
      env.rtt_valid env.rtt_bounded hflI hcong0I.not_fast hcong0I.prev_loss_zero hmax2I hlift hpos
      hlo0 hhi0 hadv hcover
  -- no ECN-Echo cut at SND.UNA = ISS (RFC 3168 section 6.1.1), no SACK entry (no fast recovery)
  have hnc : ¬ eceCut c sg := TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss huiv
  have hnEn : ¬ advEntered c c2 ack := fun h0 => n_nf h0.1
  obtain ⟨hpinC, hpinR, hpinX⟩ := hpins.2.1 hadv hnEn
  have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
    TcpLayerTopSndShift.snd_shift_sync hR hlast0 hmatch0 hft hnss env.phase hrec.2.1.shift_off
  -- `snd_sync` of the moved row: the ACK of our SYN (`go_snd_sync_syn`)
  have hsnd : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
      (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (es := es) env hmatch0 hft
      hui hiss_max hshift hseg hsyn hack rfl rfl hgo htk.send hes (by rw [huna_eq]; exact hadv)
  have hsaAfter : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have h := hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)
    rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)] at h
    have h1 := h.2.2.2.1
    rw [huna_eq, g_iss] at h1
    exact h1.trans (decide_eq_true (by omega))
  have hready : established inc.agreed (inc.proto ++ [.received x]) = true := by
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn
    unfold established; rw [hpeer, env.peer_syn, hsaAfter]; rfl
  have hrb0 := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now)
    (bts := tcpOcts bytes.val) (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen)
    hcs_nm hmatch0 hrec hnet hsyn
  have hkarnAdv : TcpLayerTopCloseArriveAckSyncSpec.AckAdvancingKarn c c2 ack := by
    obtain ⟨_, c3, run3, karn⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _ (bufLaw laws)
        (runsLaw laws) c sg sack sack_len ack hlift
        (TcpEffect.AckInside.of_una_le hadv.le hack_le) env.state env.cold
        env.send_buf env.flight.planning env.sacked env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflI hadv
    rw [hgo] at run3
    obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run3)
    exact karn
  -- `rto_sync` and the estimator containment (`establishing_ack_rto_sync`, RFC 6298 section 5.7):
  -- `begin_data`, then the ACK's sample, kept by the receive tail
  have hes_pins : es = burstEs c.now.val optRtt u (some cv) false ++ [] := by
    show burstEs x.t optRtt u (pinCong c c2 c' ack) (pinCwndRed c c2 ack sg) ++
      pinReaction c c2 c' ack sg c.now.val = _
    rw [hpinC, hpinR, decide_eq_false hnc, hpinX]
    rfl
  have hsplitB : burstEs c.now.val optRtt u (some cv) false ++ [] =
      TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt c.now.val) ++
        (TcpLayerTopDataProcBurst.optEntry u
          (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv]) := by
    simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
  have hesB : ∀ e ∈ burstEs c.now.val optRtt u (some cv) false ++ [], ReactEntry e :=
    TcpLayerTopDataGeneralGoAdvReact.burstEs_reactEntry c.now.val optRtt u (some cv) false
      (fun _ h0 => nomatch h0)
  have hes2B : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry u
      (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv],
      ReactEntry e := fun e he => hesB e (by rw [hsplitB]; exact List.mem_append_right _ he)
  have hes2B_rtt : ∀ e : Entry Msg, e ∈ TcpLayerTopDataProcBurst.optEntry u
      (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv] →
      e.isRtt = false := by
    intro e he
    rcases List.mem_append.mp he with h0 | h0
    · clear_value u
      cases u with
      | none => simp [TcpLayerTopDataProcBurst.optEntry] at h0
      | some n =>
        simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h0; rw [h0]; rfl
    · rw [List.mem_singleton] at h0; rw [h0]; rfl
  obtain ⟨_step2, c2', hrun2, synObs⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack hlift
      (TcpEffect.AckInside.of_window_unacked hui hlo0 hhi0) env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflI
  rw [hgo] at hrun2
  obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
  obtain ⟨xr, _valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := synObs hui hadv
  rw [← hc2, show c2.incarnation.rtt = c'.rtt from htk.rtt.symm] at obs
  have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
    rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
  have hnative : rttOf c sg.stamps ack tv =
      (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
        fun s0 => s0.acknowledged_at.val - s0.sent_at.val := by
    rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
    exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv
  have hrtoE := TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync
    (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := c.now.val)
    hmatch0.butKarn hft hnest hready hes2B hes2B_rtt began cfg obs htvx hnative
    (hNB.rtt_min_floor at_ c hslot).2 hrb0.w_rtt_contained
  rw [← hsplitB] at hrtoE
  obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) ∧
        TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    rw [hes_pins]
    exact And.imp id (fun h _ => h) hrtoE
  have hkarn' : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
    · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
      have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hkeptK := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len ack pos env.send_buf env.flight.planning env.sacked
        env.iss_lo
        (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hui hadv hack_le
        hlift hpos hgo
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
        (bufLaw laws) (runsLaw laws) hmatch0 hft hkarnAdv htk.karn (by rw [huna_eq])
        (Nat.le_of_lt hadv) g_max (by rw [g_agr])
        (fun h1 h2 => by
          cases h3 : c.karn.active
          · rfl
          · exact absurd ⟨h1, h2, h3⟩ hcl)
        hes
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
    have hold_off : ackedStreamOffset inc.agreed inc.proto =
        c.send.una.val - (c.send.iss.val + 1) := by
      have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
        rw [hss0.2.2.2.1]; exact decide_eq_false (by omega)
      have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
        htr0.1 htr0.events_ok hsa0
      change ackedStreamOffset inc.agreed inc.proto = 0 at h0
      rw [h0]
      omega
    exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off
      env.una_le_max env.flight_le (Or.inr ⟨hui, hsaAfter⟩) hadv hack_le huna_rx hes g_iss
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
  have hlast' : Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rw [hes_pins, hsplitB]
    exact TcpLayerTopCloseArriveClosingGoTiming.close_go_last_send_rto (bufLaw laws) (runsLaw laws)
      htr.1 hes2B
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    by_cases htw : c'.state = .TimeWait
    · have hum' := htw_um htw
      exact fun _ _ hlt => by rw [hum'] at hlt; omega
    have hrt_k : c'.timers.retransmit = c2.timers.retransmit := (hntw_k htw).1
    -- RFC 6298 section 5.3: the run restarts the timer at now plus the RTO, turns it off, or
    -- leaves nothing outstanding (`AckAdvancingTimers`); SND.UNA's last send is an old send, at
    -- most now, its RTO at most the row's (`lastSend_rto_le`)
    obtain ⟨⟨-, -, -, a_rt, -, -⟩, -, -, -⟩ :=
      (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv (bufLaw laws) (runsLaw laws) env hgo
        ⟨Or.inr hfw1, hkf1⟩ hlift ⟨hlo0, hhi0⟩ (fun he => by rw [hfw1] at he; cases he)).2.2.1 hadv
    have hrr0 := (hrto' hft').1
    rw [hes_pins, hsplitB]
    rw [hes_pins, hsplitB] at hrr0
    have hlog := TcpLayerTopDataGeneralGoLog.procInc_entries inc
      (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt c.now.val) ++
          (TcpLayerTopDataProcBurst.optEntry u
            (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv])))
    have hshape' := TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m
      c.now.val optRtt _ htr.1 hes2B
    have hnosent : ∀ e : Entry Msg, e ∈ Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt c.now.val) ++
          (TcpLayerTopDataProcBurst.optEntry u
            (fun n => Entry.report c.now.val (.urgent n)) ++ [Entry.congestion c.now.val cv])) →
        ∀ x' n', e ≠ .sent x' n' := by
      intro e he x' n' heq
      subst heq
      rcases List.mem_cons.mp he with h0 | h0
      · cases h0
      · rcases List.mem_append.mp h0 with h0 | h0
        · cases hr : optRtt with
          | none => rw [hr] at h0; simp [TcpLayerTopDataProcBurst.optEntry] at h0
          | some v =>
            rw [hr] at h0
            simp only [TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at h0; cases h0
        · rcases hes2B _ h0 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
            cases h'
    dsimp only [Fld.holds]
    intro _ running houts t0 r0 last
    rw [hlog] at hrr0
    have hr0 := TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ hshape' _ t0 r0
      (by rw [← hlog]; exact last)
    have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := hr0.trans hrr0
    obtain ⟨_r1, h1⟩ := TcpLayerTopCloseArriveClosingGoTiming.lastSend_time_keep _ _ _ _ t0 _
      hnosent r0 (by rw [← hlog]; exact last)
    obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
    have sentBy : t0 ≤ c.now.val := het ▸ htime e he
    rcases a_rt with afar | deadline | ⟨full, -, -, -⟩
    · exact absurd (hrt_k.trans afar) running
    · rw [core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val]
        at deadline
      have hfar : seq.FAR.val = 18446744073709551615 := by
        simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        simp [U64.max, U64.numBits]
      rw [hmax, hfar] at deadline
      have notFar : c2.timers.retransmit.val ≠ 18446744073709551615 := by
        intro hv
        apply running
        rw [hrt_k]
        apply UScalar.eq_of_val_eq
        rw [hv, hfar]
      have hrtt : c'.rtt.rto.val = c2.rtt.rto.val := by rw [htk.rtt]
      have below : c2.timers.retransmit.val < 18446744073709551616 := by
        have := UScalar.hmax c2.timers.retransmit
        rw [UScalarTy.U64_numBits_eq] at this
        exact this
      have restart : t0 + c'.rtt.rto.val ≤ c2.timers.retransmit.val := by
        have _rtt_1 : c'.rtt.rto.val = c'.incarnation.rtt.rto.val := rfl
        have _rtt_2 : c2.rtt.rto.val = c2.incarnation.rtt.rto.val := rfl
        have hrt_def : c2.incarnation.timers.retransmit.val = c2.timers.retransmit.val := rfl
        omega
      have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (c2.timers.retransmit.val : Rat) :=
        Nat.cast_le.mpr restart
      push_cast at cast
      rw [hrt_k]
      linarith
    · rw [huna_eq, g_max, full] at houts
      exact absurd houts (Nat.lt_irrefl _)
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
      have := congrArg UScalar.val huna_eq; have := congrArg UScalar.val g_iss; omega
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
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩)
      (TcpLayerTopDataGeneralGo.go_forgets_keep_alive hseg hrst hsyn hack hpass hgo hrun) hzwp
  -- `owed_sync`: an owed <SYN,ACK> heads the log before our FIN (`RowReads.synack_head`), and the
  -- old log is synchronized but not established, so none is owed
  have howed' : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    have hmono : c.recv.next.val ≤ c'.recv.next.val := by
      rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega
    have hcap : c'.recv.next.val ≤ c.recv.edge.val := by
      rw [hnext']; have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2; omega
    intro _ r hr
    have hws := cwndOnly_proj hes
    obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
      inc.proto x rfl hverd env.phase hmatch0.not_ended
    change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
    rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed] at hr
    rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _, hsendA⟩ | ⟨rfl, -⟩
    · refine Or.inl ⟨n, rfl, hack_owed',
        (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).1, ?_⟩
      rw [hedge']
      exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).2
    · exact Or.inr (Or.inl ⟨rfl, hack_owed',
        TcpLayerTopCloseArrivePeerFinAckDataKept.peerFin_ackData_kept (bufLaw laws) (runsLaw laws)
          env hgo htk hsendA⟩)
    · exfalso
      have hnone := TcpLayerTopRowSynUnacked.SynAckHeadLog.before_fin
        (hrec.2.1.synack_head hft hntw0) hr
      have h0 := env.phase
      unfold phase at h0
      rw [hnone, hnest] at h0
      simp only [Option.isSome_none, Bool.and_false, Bool.or_false, Bool.false_eq_true,
        ↓reduceIte] at h0
      split at h0 <;> try cases h0
      split at h0 <;> cases h0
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
    have hno_ent := hnEn
    rw [hes_eq hno_ent] at hrto0
    rw [hes_eq hno_ent]
    exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
      (hfiniss := hrec.2.1.fin_past_iss)
      (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
      (hfinmax := hfinmax)
      env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo (fun _ => hc2tw) htk.agreed htk.send htk.rtt
      htail (fun hntw => (hntw_k hntw).1) (Or.inr hnoCong) rfl rfl rfl hlift hadv huna_rx
      hrb.ecn_off_quiet hrb.ecn_may_mark hrto0 hno_ent hsyn'
  -- `cong_sync`: the first congestion record (`synRecv_go_cong_sync`, RFC 5681 section 3.1)
  have hcong' : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rw [hes_eq hnEn, decide_eq_false hnc]
    have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have hnew : acksNew inc.agreed inc.proto x = true := by
      rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
      exact decide_eq_true hadv
    have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
      rw [g_lastw]
      change sg.window.val = arv.segment.header.window.toNat
      rw [hseg.window, UInt16.toNat_ofNat']
      have hb : sg.window.val < 65536 := sg.window.hBounds
      exact (Nat.mod_eq_of_lt hb).symm
    exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync hmatch0.butKarn hrec.1.rto_sync hft hnss
      hcong0I.mss_eq hcong0I.prev_loss_zero noLoss noCong hui
      (by have := env.flight_le; omega) rfl hack hnew (by rw [huna_eq]; exact huna_rx)
      (by rw [huna_eq]; exact hadv) (by rw [huna_eq, g_max]; exact hack_le) g_max
      (congrArg conn.Agreed.send_mss g_agr)
      (congrArg conn.Agreed.stamps g_agr)
      g_ends (by rw [htk.congestion]; exact n_mss)
      (by rw [htk.congestion]; exact n_dup) (by rw [htk.congestion]; exact n_nf)
      (by rw [htk.send_cold, n_prev, hcong0I.prev_loss_zero])
      (fun _ => by rw [htk.congestion]; exact n_rec) g_has hlastw
  have hmatch' := peerFin_rowMatchesInc_of_ackTimer (hoff := hrec.2.1.shift_off)
      (hbare := TcpLayerGoReply.emptyOutside_accept hverd)
      (hsc := by
      -- `stream_closed`: the burst after a log with no congestion state (`sc_burst_noCong`)
      dsimp only
      have hntw0 : c.state ≠ .TimeWait := by rw [hfw1]; intro h0; cases h0
      obtain ⟨hcg, hcr, hpr⟩ := hpins.2.1 hadv hnEn
      rw [hcg, hcr, hpr, decide_eq_false hnc]
      exact TcpLayerTopStreamClosedRxCut.sc_burst_noCong noCong
        (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hntw0) hnest) (r := r_evs) (hrecv_move := ⟨by rw [hnext']; have : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1; omega, hedge'⟩) hrel hR hRows hslot hopen hcs_nm
    hmatch0 env hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hact hgo
    htk ce hce (fun h _ hon => hce_back h hon) samp hsamp_ok
    hrq (TcpLayerTopCloseArrivePeerFinInputs.peerFin_crossingAckCompatible (mem := mem) (laws := laws)
      hRows hslot hopen hmatch0 env (hmatch0.crossing_offers hft)
      (fun hf hu hoff => TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.2.1 hf hu hoff))
    hurg_ok hurg_new
    hreact hrs hstep hst3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set
    g_has g_lastw hnag' hop' htos' hhop' hkam' hutm' ⟨hun_lo, hun_hi⟩
    (fun _ => hackt_k) (fun htw => (htw_t htw).1) (fun _ => hkao') htw_um (fun _ => finC')
    (fun hui' => absurd (congrArg UScalar.val hui') (by rw [huna_eq, g_iss]; omega))
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hurg', halive', hretrans', hrto', hrt_ge', hlast', hkarn'⟩
    (fun hlt _ => absurd hlt (by omega))
    (fun _ hon => by
      exfalso
      rw [htk.cc] at hon
      have h0 := (hmatch0.cubic_sync hft hntw0 (n_ep hon)).1
      rw [hnest] at h0
      cases h0)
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
      (fun hui' => absurd (congrArg UScalar.val hui') (by rw [huna_eq, g_iss]; omega))⟩)
    hrto_fl hpers_fl htw_ex
    (fun hntw => ⟨(hntw_k hntw).2.2.1, (hntw_k hntw).2.2.2⟩) hut_v hidle_pos ⟨hidle_ex.1, hidle_ex.2.1, hidle_ex.2.2.1, hidle_ex.2.2.2,
      KaOwedDue.of_no hkao'⟩ hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk (by rcases hst_or with h | h <;> rw [h] <;> nofun)
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le hnow' hrhi hrlo
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun _ => by
        rw [htail]
        exact TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_hold_end c2 sg _)
      (fun hntw => (hntw_k hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk_le hnow_le howes'
      (fun _ => by
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_k hntw).1))

#print axioms fw1_iss_kept_adv_procRowOk

end TcpLayerTopDataArriveOtherGoKeptFinWaitIssAdv
