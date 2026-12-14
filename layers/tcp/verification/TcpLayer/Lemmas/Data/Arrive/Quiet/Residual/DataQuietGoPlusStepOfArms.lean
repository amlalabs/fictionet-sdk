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
import TcpLayer.Inv.TopInv.RowCongestionHistory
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
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.DataQuietGoInputsOfInputsResidual
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvCubicCwBound
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EstAdvProcOutNoCut
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.SameAckFields
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceTailOwes
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckKarnThird
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Owed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Spec
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk CrossingAckCompatible burstEs tailEs advRest
  go_slice_reads_open_compatible procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction adv_ece_no_eceCut_congestion)
open TcpLayerTopDataGeneralGoSameAckFields
  (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row ece_bit open_fields
   quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react
   QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataArriveQuiet (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow
  effNow_route_eq una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuietResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section DischargedSubObligations

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Discharged quiet same-ACK `ProcOut` + `ContainsEstimate` producer when `¬ eceCut c sg`**,
with or without URG: discharges `hstep`, `hlatch`, `hclock`, and `hrtimer_armed`, leaving
only `hretrans` (when `c.send.una.val < c.send.max.val`). The record's new last log is the
arrival, its optional urgent report `u` (none without URG) and `quietReaction`. Past our SYN
(ISS < SND.UNA) or at SND.UNA = ISS on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left, whose
log stays unestablished and whose ACK check counts no duplicate (`fw1_iss_quiet_ack`; `hquietc`
is needed only past ISS). -/
theorem est_same_ack_quiet_no_eceCut_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hsentKept : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (hncut : ¬ eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hretrans : ∀ u : Option Nat,
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none
      let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
      c.send.una.val < c.send.max.val →
        Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
            ((match u with
              | none => []
              | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
              rs.map (reactCall (slotRecordId at_ c))))
          (slotRecordId at_ c') c'
          (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    ∃ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) ∧
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc x m
        ((match u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c)))
        (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))
        u ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto
          (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).agreed
          (entries (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).log)).estimate := by
  intro x rs
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, sameSettings, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
      hfin hverd hnoadv hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  -- SND.UNA past ISS, or SND.UNA = ISS on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left
  -- (RFC 9293 section 3.10.4), whose log is not established (`una_iss_not_established`)
  have hiss_or : c.send.iss.val < c.send.una.val ∨ c.send.una = c.send.iss := by
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega))
  have estOld : c.send.iss.val < c.send.una.val → established inc.agreed inc.proto = true := by
    intro oldSynAcked
    unfold established
    rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
      decide_eq_true oldSynAcked]
    rfl
  have hnoadvP : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false := by
    change lt32 (sndState inc.agreed inc.proto).una arv.segment.header.ack = false
    rw [env.snd_una]; exact hnoadv
  have hestEq : established inc.agreed (inc.proto ++ [.received x]) =
      established inc.agreed inc.proto :=
    TcpLayerTopDataProcRetransObs.established_snoc_rx_noadv _ _ x hsyn hnoadvP
  have unestIss : c.send.una = c.send.iss → established inc.agreed inc.proto = false :=
    TcpLayerTopDataGeneralGoHost.una_iss_not_established hmatch0 env hft
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hret_no_cut, -⟩ :=
    same_ack_ecn_row (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin
      hgeometry hfin hverd hbytes hnoadv
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    retrans_timer_ge_lastSend_of_timer_eq hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax (hret_no_cut hncut)
      (by
        rcases hiss_or with oldSynAcked | hui
        · exact synRtoReinit_false_of_established _ (estOld oldSynAcked)
        · refine synRtoReinit_false_of_unestablished ?_
          rw [TcpLayerTopHandshakePreEstRxTrace.proj_snoc_rx]
          change established inc.agreed (inc.proto ++ [.received x]) = false
          rw [hestEq]
          exact unestIss hui)
  have hallow1 : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  obtain ⟨hstep, hlatch⟩ := est_same_ack_quiet_step_and_latch_of_no_eceCut (m := m)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr_none hest hkf1 hrfin hgeometry hverd
    hrst hsyn hack hfin hnoadv hgo hrun hbytes hquietc hrecKept hncut
  -- At SND.UNA = ISS: FIN-WAIT-1, no fast recovery, the ACK check runs `accept_ack` alone
  -- (`fw1_iss_quiet_ack`), so the quiet reaction is empty (no duplicate is counted; SameAckFirst
  -- needs ISS < SND.UNA).
  have issAck := fun hui : c.send.una = c.send.iss =>
    fw1_iss_quiet_ack hR hRows hslot hcs_nm hmatch0 hrec env hest hui hseg hnoadv hgo
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, -, -, -, -, -, -, -, vstate, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have est2' : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest hgo
      posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  have hnilIss : c.send.una = c.send.iss → rs = [] := by
    intro hui
    obtain ⟨-, -, -, hnf, -, -⟩ := issAck hui
    have huiv := congrArg UScalar.val hui
    exact same_ack_no_eceCut_not_fast_quietReaction_nil_tail (x := x) (bufLaw laws)
      (runsLaw laws) c.now.val env hseg hgo hest hkf1 hnoadv vsend vcong tagr tecn sameTimer
      est2' hncut (fun _ h => by have := h.2.2.2.1; omega) hrecKept hnf
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    (hsettle := fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv hquietc
      rw [hka, act] at cleared
      cases cleared) (contained := hrec.1.rto_est_sync) (x := x) (rs := rs)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce hce_back
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin hest hkf1 hrfin hgeometry
    history hverd hnoadv hgo
    hrun hrb.old_deadlines (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
    (quietReaction_time c c' c.now.val (decide (eceCut c sg))) hstep rfl hclk hnow'
    (fun u _ => by
      -- the open fields for the log with the optional urgent report `u`
      generalize hesdef : optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs = es
      generalize hrestdef : ((match (generalizing := false) u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c))) = rest
      have hesQ : ∀ e ∈ es, QuietEntry e := by
        rw [← hesdef]
        exact urgent_quiet_entries x.t u rs (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
      have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
        (procInc inc [Entry.received x m]) rest es hesQ
      have hsplit : procInc inc (Entry.received x m :: es) =
          TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (es.map Ev.entry) :=
        procInc_cons_split inc _ _
      have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest =
          (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++ rest := by simp
      have hrtimer : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .retrans_timer_ge_lastSend (by decide)
          (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
          hrtimer1
      have hallow : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_allowance_sync (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl <;> decide))
          hallow1
      have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rcases hiss_or with oldSynAcked | hui
        · rw [← hesdef]
          exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := u) (bufLaw laws)
            (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
            hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes oldSynAcked rfl hnoadv
            (fun h => hquietc h oldSynAcked)
            hrecKept hsentKept (decide (eceCut c sg)) (fun hne => hlatch _ hne)
        · -- SND.UNA = ISS: the log after the arrival is not established (the quiet entries are
          -- `cwndReduced` at most), so `cong_sync` holds vacuously
          dsimp only [Fld.holds]
          intro _ hest'
          exfalso
          rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc] at hest'
          have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj
            (fun e he => quietEntry_react (hesQ e he))
          have h2 : established inc.agreed (inc.proto ++ [.received x]) = false := by
            rw [hestEq]; exact unestIss hui
          have hnew : established inc.agreed (inc.proto ++ [.received x] ++ proj es) =
              established inc.agreed (inc.proto ++ [.received x]) := by
            unfold established peerSyn
            rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws,
              TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ hws]
          have hag : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
          rw [hag, hnew, h2] at hest'
          cases hest'
      have hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv hquietc ⟨sameUna, sameMax⟩
          (by rw [t_agr])
          (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
      have hecn : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rcases hiss_or with oldSynAcked | hui
        swap
        · rw [← hesdef, hnilIss hui, List.append_nil]
          obtain ⟨ragr, runa, rmax, rfin, -, rece, -, r4, -, -, r7, -, -, -, r11, -, -⟩ :=
            TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row_tail (x := x) (bufLaw laws)
              (runsLaw laws) env hseg hgo hest hkf1 hnoadv vsend tagr tecn sameTimer est2'
          obtain ⟨-, hissMax, -, -, -, -⟩ := issAck hui
          have huiv := congrArg UScalar.val hui
          have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
          obtain ⟨net', -, -, htr⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
          have hunest := unestIss hui
          have hnoCong : congestionNow (entries inc.log) = none := by
            have h0 := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
              htr.congestion_records hunest (entries inc.log).length
            rwa [List.take_length] at h0
          refine TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_open (x := x) hmatch0 hft
            (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
            (fun _ => hnoCong) (fun h0 => by rw [hunest] at h0; cases h0) rfl hsyn ?_ rfl ?_ ragr
            runa rmax rfin hissMax ?_ (hrec.2.1.ecn_off_quiet hft) ?_ r7 r11 ?_ sameIss ?_ ?_ ?_ ?_ ?_
          · exact TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadvP
          · intro e he
            cases u with
            | none => cases he
            | some n =>
              simp only [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
              exact Or.inr ⟨_, _, he⟩
          · -- ECN-Echo owed
            have hfl : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
            have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
              unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
            rw [rece, show x.d.ceHonored = (ce && ecnOn c) from rfl, hfl, hb]
          · left
            refine ⟨TcpLayerTopDataGeneralGoReact.urgent_proj _ _, ?_⟩
            exact r4 hncut (fun h0 => by have := h0.2.2.2.2; omega) hrecKept
          · -- SND.UNA = ISS: `handle_ece`'s guard holds (RFC 3168 section 6.1.1)
            intro _ _ _ hng _
            exact absurd (Or.inl huiv) hng
          · rw [vstate, est2']
            exact TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest
          · intro rs0 t h0
            exfalso
            have hl := congrArg List.getLast? h0
            cases u <;> simp [TcpLayerTopDataProcBurst.optEntry] at hl
          · intro _ _ _ hne
            exact absurd huiv hne
          · intro _ t cv h0
            cases u <;> simp [TcpLayerTopDataProcBurst.optEntry] at h0
          · intro _ _
            refine ⟨fun t y h0 => by cases u <;> simp [TcpLayerTopDataProcBurst.optEntry] at h0,
              fun i t cv pc h0 => ?_⟩
            exfalso
            cases u with
            | none => simp [TcpLayerTopDataProcBurst.optEntry] at h0
            | some n => cases i <;> simp [TcpLayerTopDataProcBurst.optEntry] at h0
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet (hsfin := hrec.2.1.fin_past_iss (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)) (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv oldSynAcked rfl rfl rfl
          (by rw [hestEq]; exact estOld oldSynAcked)
          hrb.ecn_off_quiet (fun ack h => hquietc ack oldSynAcked ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
          (fun cut => (hncut cut).elim)
          hrecKept (hrec.2.1.cwnd_le_largest hft).1
      have howed : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws)
          env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
          hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv rfl rfl rfl
          (fun e he => quietEntry_react (hesQ e he))
      have halive : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        est_proc_alive_sync (x := x) (m := m) (es := es) hR hRows hslot hcs_nm hmatch0
          hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          rfl rfl rfl (fun e he => quietEntry_react (hesQ e he))
      have hretrans_full : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        by_cases hfl : c.send.una.val < c.send.max.val
        · rw [← hesdef, ← hrestdef]
          exact hretrans u hfl
        · exact same_ack_retrans_sync_of_no_flight sameUna sameMax hfl
      have hcubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
                (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
          rw [← hesdef]
          obtain ⟨epochView, _, _, _, _, _, _⟩ :=
            go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
              timerWf.early_runs recvRoom recvLe (by omega)
              hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          simp only [ackView, Prod.mk.injEq] at epochView
          rcases hiss_or with oldSynAcked | hui
          · exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_quiet (u := u)
              env hmatch0 (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) oldSynAcked hseg hnoadv hgo epochView.2.2.2.2.1
              epochView.2.2.2.2.2.1 sameSettings sameIss sameUna (by rw [hestEq]; exact estOld oldSynAcked)
          · -- SND.UNA = ISS: the old row has no CUBIC epoch (`cubic_sync` needs ISS + 1 < SND.UNA)
            -- and the ACK check starts none (`fw1_iss_quiet_ack`)
            obtain ⟨-, -, -, -, -, d_ep⟩ := issAck hui
            have huiv := congrArg UScalar.val hui
            apply TcpLayerTopCubicSync.rowCubicSync_of_epoch_false
            cases hep : c'.cc.cubic.epoch_active
            · rfl
            · exfalso
              rw [epochView.2.2.2.2.2.1] at hep
              have sync := hmatch0.cubic_sync hft
                (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0) (d_ep hep)
              have := sync.2.2.2.1
              omega
      have haor : Fld.ack_owed_read.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_owed_read (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> decide))
          (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
      have hsc : Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        have hne : c.state ≠ .TimeWait := fun h0 => by
          rcases hest with e | e | e <;> rw [e] at h0 <;> cases h0
        show StreamClosed deviceMtu (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)
        rw [procInc_entries, ← hesdef]
        rcases hiss_or with oldSynAcked | hui
        · exact TcpLayerTopStreamClosedRxCut.sc_same_ack_quiet (t1 := x.t) env hmatch0 hft hne
            (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
            (estOld oldSynAcked) oldSynAcked (hrec.2.1.cwnd_le_largest hft).1 hseg hnoadv hgo vcong
            hrecKept (fun hak ht hf hl hg => hquietc hak oldSynAcked ⟨ht, hl, hg, hf⟩)
            (fun hc => absurd hc hncut) u
        · -- SND.UNA = ISS: no congestion state in the old log, the quiet reaction is empty
          rw [hnilIss hui, List.append_nil]
          have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
          obtain ⟨net0, -, -, htr0⟩ :=
            (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
          have hnone := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
            htr0.congestion_records (unestIss hui)
          refine StreamClosed.noCong_rx hnone
            (TcpLayerTopStreamClosedRx.twLive_false_of_row hmatch0 hft hne) (unestIss hui) ?_ ?_
          · intro e he
            cases u <;> simp [optEntry] at he
            subst he
            exact Or.inr ⟨trivial, by simp⟩
          · intro i t cv hi
            cases u <;> rcases i with _ | i <;> simp [optEntry] at hi
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans_full hkarn hrtimer hcubic (by
        rcases hiss_or with oldSynAcked | hui
        · intro _ hu _ _ _ _
          exfalso
          have h1 := congrArg UScalar.val hu
          have h2 := congrArg UScalar.val sameUna
          have h3 := congrArg UScalar.val sameIss
          omega
        · have hproto_eq : (procInc inc (Entry.received x m :: es)).proto = inc.proto ++ [.received x] := by
            rw [← hesdef, hnilIss hui, List.append_nil, TcpLayerTopDataGeneralGoAckObs.proto_procInc]
            cases u <;> simp [optEntry, proj, Entry.event?]
          have hsynx : x.seg.header.flags.syn = false := hsyn
          have hsyn' : x.seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
          exact TcpLayerTopInv.syn_ack_ts_offer_of_append' hmatch0 (fun _ => hft)
            (fun _ => TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest)
            (by rw [t_agr]) sameUna sameIss
            (by rw [hproto_eq, TcpLayerTopDataRfcRx.ourSyns_snoc_received])
            (TcpLayerTopInv.peerInitialSyn_of_peerSyns_eq (by
              rw [hproto_eq, TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
                (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx)]))
            ⟨Entry.received x m :: es, TcpLayerTopDataGeneralGoLog.procInc_entries inc _⟩))
  exact ⟨u, hu, hout, hcont hrb.w_rtt_contained⟩

/-- The third duplicate ACK reads the timer bounds from the receive and reaction, for
the log with the receive's optional urgent report `u` before `lossSuffix` (`u = none`
when the segment has no URG). -/
theorem est_same_ack_third_procOut_from_row {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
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
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := by assumption) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
        (keptPeerFin c').toList) none
    let rs := lossSuffix c c' c.now.val (ecnOn c)
    ∃ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) ∧
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc x m
        ((match u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c)))
        (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))
        u ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto
          (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).agreed
          (entries (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).log)).estimate := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  intro x rs
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
      hfin hverd (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have t_est := t_est' hkiss
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    by_cases hE : c.state = .Established
    · rcases states same with h0 | h0 | h0 | h0 <;> rw [hE] at h0 <;> cases h0
    · have hlt := hkiss hE
      rw [same] at hlt
      exact Nat.lt_irrefl _ hlt
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true oldSynAcked]; rfl
  obtain ⟨_, -, -, _, hdup_eq, hfast_iff, -⟩ := hmatch0.cong_sync hft hestL
  have ⟨_, _, _, _, hnf0, hdup2, _⟩ := hthird
  have hno_ep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some p =>
      exfalso
      exact hnf0 (hfast_iff.mpr (Or.inr (by simp [hep])))
  have hdup2v : c.congestion.duplicate_acks.val = 2 := by rw [hdup2]
  have hdup_lt3 : dupAcks inc.agreed (entries inc.log) < 3 := by
    have hd := hdup_eq (by omega)
    omega
  have hnewreno := hrb.newreno (Nat.lt_trans oldSynAcked hthird.2.1)
  have hlimited := hrb.limited hestL hno_ep hdup_lt3
  have hsmssCap : ∀ q0, c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed
        (entries inc.log ++
          [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q0 none) m]) := by
    intro q0
    simpa [headEs, optEntry] using hrb.smss_cap hestL hrr_none (ce && ecnOn c) none none none q0
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc2 : lossSuffix c c2 c.now.val (ecnOn c) = lossSuffix c c' c.now.val (ecnOn c) := by
    unfold lossSuffix; rw [view.2.2.2.2.1]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hstep : ∀ q0 (optUrg : Option Nat),
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q0 none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs := by
    intro q0 optUrg
    show ReactionStep deviceMtu _ _ _ _ _ _ (lossSuffix c c' c.now.val (ecnOn c))
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step config.receive_bytes key
      net (bufLaw laws) (runsLaw laws) env hmatch0 hest hkf1 oldSynAcked hrfin
      timerWf.early_runs hgo hseg rfl (acceptOrZeroWindow_verd hverd) hack hsyn hfin0 hak hthird.1 hthird.2.1
      hthird.2.2 htime (ecnOn c) optUrg hnewreno hlimited (hsmssCap q0)
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes sameUna
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer
      (same_ack_rtimer_armed_of_finite hrel hR hcs_nm hmatch0 env hnow hest oldSynAcked)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1 := by
    refine third_budget_of_gt_one (fun hgt => ?_)
    obtain ⟨hpos, hb⟩ := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
      (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0 hverd hbytes hak oldSynAcked hthird).2 hgt
    have hissSome : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
      change (sndState inc.agreed inc.proto).iss.isSome = true
      simp only [(TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hmatch0 hft
        (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).1, Option.isSome_some]
    have hcov := flight_le_outstandingSegments (tr := entries inc.log) (u := c.send.una)
      hrec.1.flight_cover hft ⟨[], (List.append_nil _).symm⟩ hissSome env.snd_una
      env.snd_nxt le_rfl (by have := env.flight_le; omega) env.iss_le_una
    rw [outstandingSegments_snoc_received_at_una inc.agreed (entries inc.log) x m
      (hak.trans env.snd_una.symm)]
    exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun _ _ h => by
      rw [sameUna]
      exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c' _ _ h)
    (hsettle := fun _ _ _ => ⟨Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
      by show Entry.lossDetected _ _ ∈ TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)
         simp [TcpLayerTopDataGeneralGoReact.lossSuffix], Or.inr ⟨_, _, rfl⟩⟩) (contained := hrec.1.rto_est_sync) (x := x) (rs := rs)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce hce_back
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin hest hkf1 hrfin hgeometry
    history hverd (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
    hrun hrb.old_deadlines (lossSuffix_quiet c c' c.now.val (ecnOn c))
    (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val (ecnOn c)) e he).2)
    hstep rfl hclk hnow'
    (fun u _ => by
      -- the open fields for the log with the optional urgent report `u`
      generalize hesdef : optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs = es
      generalize ((match (generalizing := false) u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c))) = rest
      have hesQ : ∀ e ∈ es, QuietEntry e := by
        rw [← hesdef]
        exact urgent_quiet_entries x.t u rs (lossSuffix_quiet c c' c.now.val (ecnOn c))
      have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
        (procInc inc [Entry.received x m]) rest es hesQ
      have hsplit : procInc inc (Entry.received x m :: es) =
          TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (es.map Ev.entry) :=
        procInc_cons_split inc _ _
      have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest =
          (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++ rest := by simp
      have hrtimer : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .retrans_timer_ge_lastSend (by decide)
          (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
          hrtimer1
      have hallow : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_allowance_sync (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl <;> decide))
          hallow1
      have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (u := u)
          (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
          (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0 hverd hbytes oldSynAcked rfl
          hak hthird (ecnOn c) hbudget
      have hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        show Fld.karn_sync.holds _ _ _ _ _ _ (procInc inc (Entry.received x m ::
          (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ lossSuffix c c' c.now.val (ecnOn c))))
        rw [← hc2]
        exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := u) (reduced := ecnOn c)
          (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
          (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0 hverd hbytes hak oldSynAcked
          hthird.1 hthird.2.1 hthird.2.2
      have hecn : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_loss (hsfin := hrec.2.1.fin_past_iss (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)) (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hak oldSynAcked rfl rfl rfl t_est
          hrb.ecn_off_quiet (Or.inl ⟨hthird.1, hthird.2.1, hthird.2.2, oldSynAcked,
        (by rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hseg.flags]; exact hfin0)]; rfl)⟩)
      have howed : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws)
          env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
          hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl
          (fun e he => quietEntry_react (hesQ e he))
      have halive : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        est_proc_alive_sync (x := x) (m := m) (es := es) hR hRows hslot hcs_nm hmatch0
          hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          rfl rfl rfl (fun e he => quietEntry_react (hesQ e he))
      have hretrans : Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        same_ack_retrans_sync_any (hkiss := hkiss) (x := x) (m := m) (rs := es) hR hRows hslot hcs_nm hmatch0
          env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl
          (fun e he => quietEntry_react (hesQ e he))
      have hcubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
                (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
          have fast := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
            (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs
            recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin0
            hverd hbytes hak oldSynAcked hthird).1
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_loss (x := x)
            env hmatch0 (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) oldSynAcked hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.2.1 fast
      have haor : Fld.ack_owed_read.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_owed_read (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> decide))
          (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
      have hsc : Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        show StreamClosed deviceMtu (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)
        rw [procInc_entries, ← hesdef]
        have hne : c.state ≠ .TimeWait := fun h => by rcases hest with e | e | e <;> rw [e] at h <;> cases h
        by_cases hcut : eceCut c sg
        · exact TcpLayerTopStreamClosedRxCut.sc_same_ack_cut env hmatch0 hft hne hestL hseg
            (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.1 hcut u
        · exact TcpLayerTopStreamClosedRx.sc_rx_lossSuffix hmatch0 hft hne rfl u
            (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg oldSynAcked
              hcut rfl _)
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  exact ⟨u, hu, hout, hcont hrb.w_rtt_contained⟩

/-- **General `other_go` `ProcOut` producer from `ProcRowOk`**:
automatically discharges:
- all 7 host fields (`c'.generation`, `c'.ends`, `c'.state ≠ .Closed`, `c'.state ≠ .Listen`,
  `c'.now`, `COLD_DEFERRED`, `negative_advice_owed`) via `peerFin_go_host_fields_of_procRowOk`;
- `sampOf` / `rttOf` timestamp & `ReceiveRttWitness` obligations via `open_rtt_inputs`;
- `CrossingAckCompatible` via `open_data_crossingAckCompatible`;
- `old_ack_deadlines`, `RecvOk`, `ChallengeArrivalOk`, and `Lookup.Dispatch`. -/
theorem other_go_procOut_of_procRowOk
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (q : List UInt32) (optUrg : Option Nat) (optCong : Option CongestionVars)
    (emitCwndRed : Bool) (rs : List (Entry Msg))
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hingress : Lookup.discardsIngress arv = false)
    (hact : ∀ ceHon q0 samp0, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q0 samp0))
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
    (hsendShiftOff : c.state = .FinWait1 → c.send.una = c.send.iss →
      c.agreed.scaling = .Off → c.agreed.send_shift.val = 0)
    (hrq : ReceiveQueueOk inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)))
    (hurg_ok : ∀ n, optUrg = some n →
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hreact :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        x m (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hstep :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m ::
          burstEs c.now.val (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed)
        rs)
    (hnone : optUrg = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c)
    (hsome : ∀ n, optUrg = some n → UrgentSet c.reports c'.reports n)
    (hok :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      let es := burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed rs
      ProcRowOk mem laws config key cookieKey deviceMtu s'
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
        at_ c' (procInc inc (Entry.received x m :: es)))
    (hfour' : HasFourTuple c'.state)
    (est :
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      let es := burstEs x.t (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed ++ rs
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es))) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
    let es := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    ProcOut mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc x m rest inc' optUrg := by
  intro samp optRtt x es rest inc'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hcl : c.state ≠ .Closed := (open_data_state_ne hst).1
  obtain ⟨hseg, _, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hfresh := old_ack_deadlines (now := now) hrel hR hRows hslot hcl hcs_nm hmatch0
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack ce hce (fun h0 _ => hce_back h0)
      (fun required => (hmatch0.ecn_sync hft).2.2.1 required env.peer_syn)
      q samp (hact _ _ _) hrq
      (fun sample hs => hsamp bts (ce && ecnOn c) q sample hs)
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro hla_true
    have h0 := (hmatch0.state_sync hft).2.2.1
    cases hstEq : c.state with
    | Established | FinWait1 | FinWait2 | CloseWait =>
      rw [hstEq] at h0; rw [hla_true] at h0; cases h0
    | _ => simp [IsOpenDataState, hstEq] at hst
  have hcompat : CrossingAckCompatible inc.agreed inc.proto x :=
    open_data_crossingAckCompatible hRows hslot hst hmatch0 env hsendShiftOff
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    constructor <;> intro impossible <;> cases impossible
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨hreads, -⟩ := go_slice_reads_open_compatible config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hRows.handOffs_complete hcs_nm env hmatch0 hcompat hla
    hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  have hsg_rst : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
    rw [← hseg.flags]; exact hrst
  have hsg_syn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by
    rw [← hseg.flags]; exact hsyn
  have hsg_ack : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
    rw [← hseg.flags]; exact hack
  have hpass :=
    open_go_checksPass (config := config) (key := key) env c.now.val
      (arv.ce && ecnOn c) q (sampOf c sg.stamps ack tv) hseg hv1 hv2 hrst hsyn hack (hact _ _ _)
  obtain ⟨gen, ends, hnc', hnl', clk, defbit, adv⟩ :=
    TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_host_fields_of_procRowOk
      env hst hsg_rst hpass hsg_syn hsg_ack hgo hrun hok hfour'
  obtain ⟨s_agr, s_una⟩ := TcpLayerTopOpenGoSettle.open_go_una_agreed (bufLaw laws) (runsLaw laws)
    env hst hsg_rst hpass hsg_syn hsg_ack hgo hrun hnc'
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (by rw [s_agr]) (s_una ack hlift)
    (rfl : rttOf c sg.stamps ack tv = rttOf c sg.stamps ack tv)
  exact procOut_of_adv (hloss := hloss) (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov)) (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
    (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
    hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok est

end DischargedSubObligations

/-- **Assemble `DataQuietGoPlusStep`** from the arms proved in the modules this one cannot import
(the `OtherGo*Step` premises) and the sub-obligations of Section 1; no step is left over
(`other_go_unreachable`). -/
theorem dataQuietGoPlusStep_of_arms (keptJoin : (OtherGoKeptJoinStep cookieKey deviceMtu)) (closeWait : (OtherGoCloseWaitStep cookieKey deviceMtu))
    (sackEntry : (OtherGoEstSackEntryStep cookieKey deviceMtu)) (zeroWindow : (OtherGoEstZeroWindowStep cookieKey deviceMtu))
    (finWaitSame : (OtherGoFinWaitSameStep cookieKey deviceMtu))
    (estCut : (OtherGoEstAdvCutStep cookieKey deviceMtu)) (quietCut : (OtherGoEstQuietCutStep cookieKey deviceMtu))
    (takesTextQuiet : (OtherGoTakesTextQuietStep cookieKey deviceMtu))
    (estEntry : (OtherGoEstAdvEntryStep cookieKey deviceMtu))
    (finWait1Adv : (OtherGoFinWait1AdvStep cookieKey deviceMtu))
    (fw1IssQuiet : (OtherGoFw1IssQuietStep cookieKey deviceMtu)) (fw1IssAdv : (OtherGoFw1IssAdvStep cookieKey deviceMtu))
    (fw1FinAckedMark : (OtherGoFw1FinAckedMarkStep cookieKey deviceMtu))
    (finWaitKept : (OtherGoKeptJoinFw1QuietStep cookieKey deviceMtu))
    (finWait2Kept : (OtherGoKeptJoinFw2Step cookieKey deviceMtu)) (finWaitIss : (OtherGoKeptJoinFw1IssStep cookieKey deviceMtu))
    (estJoinGeom : EstJoinGeomCase deviceMtu) (fw1JoinGeom : Fw1JoinGeomCase deviceMtu) (fw2JoinGeom : Fw2JoinGeomCase deviceMtu)
    (fw1IssJoinGeom : Fw1IssJoinGeomCase deviceMtu) : (DataQuietGoPlusStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hsackArg hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨ack, hlift, _, _⟩ := open_go_ack_lift env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  by_cases hzw : EstZeroWindowSlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED arrival of the zero-window allowance: `OtherGoEstZeroWindowStep`.
    exact zeroWindow hzw hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hbs : EstSackEntrySlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED SACK entry on an ACK of nothing new: `OtherGoEstSackEntryStep`.
    exact sackEntry hbs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfw : FinWaitSameSlice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-1 / FIN-WAIT-2 ACK of nothing new: `OtherGoFinWaitSameStep`.
    exact finWaitSame hfw hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hcs : EstAdvCutSlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED advancing ACK with an ECN-Echo cut: `OtherGoEstAdvCutStep`.
    exact estCut hcs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hcq : EstQuietCutSlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED quiet ACK with an ECN-Echo cut: `OtherGoEstQuietCutStep`.
    exact quietCut hcq hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases htq : TakesTextQuietSlice laws c c2 c' arv sg ack
  · -- An ACK of nothing new on a row that takes text: `OtherGoTakesTextQuietStep`.
    exact takesTextQuiet htq hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hce' : EstAdvEntrySlice laws c c2 c' arv sg ack
  · -- An ESTABLISHED advancing ACK that takes the SACK entry: `OtherGoEstAdvEntryStep`.
    exact estEntry hce' hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfa : FinWait1AdvSlice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-1 advancing ACK short of our FIN: `OtherGoFinWait1AdvStep`.
    exact finWait1Adv hfa hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfwk : KeptJoinFw1QuietSlice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-1 ACK whose text reaches a retained FIN: `OtherGoKeptJoinFw1QuietStep`.
    exact finWaitKept hfwk hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfw2k : KeptJoinFw2Slice laws c c2 c' arv sg ack
  · -- A FIN-WAIT-2 step whose text reaches a retained FIN: `OtherGoKeptJoinFw2Step`.
    exact finWait2Kept hfw2k hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hfwi : KeptJoinFw1IssSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1 at SND.UNA = ISS whose text reaches a retained FIN: `OtherGoKeptJoinFw1IssStep`.
    exact finWaitIss hfwi hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hq5 : Fw1IssQuietSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1 at SND.UNA = ISS, an ACK of nothing new: `OtherGoFw1IssQuietStep`.
    exact fw1IssQuiet hq5 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases ha5 : Fw1IssAdvSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1 at SND.UNA = ISS, an ACK of our SYN (and FIN): `OtherGoFw1IssAdvStep`.
    exact fw1IssAdv ha5 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hmk : Fw1FinAckedMarkSlice laws c c2 c' arv sg ack
  · -- FIN-WAIT-1, the ACK covers our FIN with a SACK entry or an ECN-Echo cut:
    -- `OtherGoFw1FinAckedMarkStep`.
    exact fw1FinAckedMark hmk hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
      hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
      hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
      hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  by_cases hbase : c.state = .Established ∧ c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧
      rxVerd c arv.segment = .accept
  · obtain ⟨hest, hrfin, hnoKept, hverd⟩ := hbase
    have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
    have hft : HasFourTuple c.state := by rw [hest]; trivial
    by_cases hadv_slice : c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg
    · obtain ⟨hadv, hno_ent, hncut⟩ := hadv_slice
      have hreact : ∀ q (optUrg : Option Nat),
          AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
            (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
              (sampOf c sg.stamps ack tv))
            m (rttOf c sg.stamps ack tv) optUrg
            (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
            false (inc.own.any Ev.isRebuilt) := by
        by_cases hfast : c.congestion.recovery = .Fast
        · obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
            hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
          exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent
        obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
          hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
        exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent hncut
      subst hbts
      have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
      obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_no_cut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
        hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin
        (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept)
        (Or.inl hverd) hgo hrun hlift hadv htv hno_ent hncut hs_le hc_le hreact
      exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩
    · by_cases quietSlice : (ack.val < c.send.una.val ∨
          (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
            ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
              TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))) ∧
          c2.congestion.recovery = c.congestion.recovery ∧
          c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∧ ¬ eceCut c sg
      · obtain ⟨whichAck, hrecKept, hsentKept, hncut⟩ := quietSlice
        obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak whichAck)
        have hretrans : ∀ u : Option Nat,
            let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
              (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
            let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
            c.send.una.val < c.send.max.val →
              Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
                (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
                  ((match u with
                    | none => []
                    | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] :
                        List (CallsEv Msg)) ++
                    rs.map (reactCall (slotRecordId at_ c))))
                (slotRecordId at_ c') c'
                (procInc inc (Entry.received x m ::
                  (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))) :=
          fun u _ =>
            same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
              hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes hnoadv rfl rfl rfl
              (fun e he => quietEntry_react (urgent_quiet_entries _ u _
                (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he))
        subst hbts
        obtain ⟨u, _, hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
          hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
          hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin)
          (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
          (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept)
          (Or.inl hverd) hnoadv hgo hrun (fun h _ => guard h) hrecKept (Or.inl hsentKept) hncut hs_le
          hc_le (by
            simp only [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]
            exact hretrans)
        exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
      · by_cases hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val
        · by_cases hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
              TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window
          · -- the third duplicate ACK, with or without URG
            subst hbts
            obtain ⟨u, _, hout, _⟩ := est_same_ack_third_procOut_from_row (hkiss := hkiss) (s' := s')
              hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
              hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
              hrfin (Or.inl hnoKept)
              (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept)
              (Or.inl hverd) hak hgo hrun hthird hs_le hc_le
            exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
          · by_cases hsame_kept : c2.congestion.recovery = c.congestion.recovery ∧
                c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent
            · have hnc : ¬ ¬ eceCut c sg := fun noCut =>
                quietSlice ⟨Or.inr ⟨hak, hthird⟩, hsame_kept.1, hsame_kept.2, noCut⟩
              exact absurd ⟨hest, hverd, Or.inl hnoKept, Or.inr ⟨hak, hthird, hsame_kept.1⟩,
                Classical.not_not.mp hnc⟩ hcq
            · by_cases hround : c2.congestion.recovery = c.congestion.recovery ∧ ¬ eceCut c sg
              · -- SEG.ACK = SND.UNA, not the third duplicate ACK, the recovery state kept, no
                -- ECN-Echo cut, the round's send count changed: in fast recovery the duplicate
                -- stage ends the round only on time, under SACK repair (`same_ack_congestion`'s
                -- last conjunct), and SACK repair means SACK agreed; the quiet same-ACK producer
                obtain ⟨hrecKept, hncut⟩ := hround
                obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak (Or.inr ⟨hak, hthird⟩))
                have hackEq : ack = c.send.una := by
                  obtain ⟨lifted, run, _, exactAck⟩ :=
                    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg
                      hnoadv
                  rw [hlift] at run
                  exact (TcpLayerArrive.ok_inj run).trans (exactAck.mp hak)
                have hlim : c.send.una.val < seq.LIMIT.val :=
                  Nat.lt_of_le_of_lt env.una_le_max env.max_lim
                obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sameRound, _⟩ :=
                  TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
                    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
                    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
                    env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
                    (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift
                    (Nat.le_of_eq (congrArg UScalar.val hackEq))
                have hsent := sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
                have hretrans : ∀ u : Option Nat,
                    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
                      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
                    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
                    c.send.una.val < c.send.max.val →
                      Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
                        (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
                          ((match u with
                            | none => []
                            | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] :
                                List (CallsEv Msg)) ++
                            rs.map (reactCall (slotRecordId at_ c))))
                        (slotRecordId at_ c') c'
                        (procInc inc (Entry.received x m ::
                          (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))) :=
                  fun u _ =>
                    same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
                      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes hnoadv rfl rfl rfl
                      (fun e he => quietEntry_react (urgent_quiet_entries _ u _
                        (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he))
                subst hbts
                obtain ⟨u, _, hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
                  hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
                  hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin)
                  (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
                  (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key)
                    hnoKept)
                  (Or.inl hverd) hnoadv hgo hrun (fun h _ => guard h) hrecKept hsent hncut hs_le
                  hc_le (by
                    simp only [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin (Or.inl hverd) hbytes hnoKept, Option.toList,
                      List.append_nil]
                    exact hretrans)
                exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
              · exact (other_go_unreachable hRows hslot env hst estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom hmatch0 hrec.2.1.recv_fin_state.2 hseg hsyn hlift hv1 hv2
                  (fun _ _ _ ha hn hc => hadv_slice ⟨ha, hn, hc⟩) (fun ⟨_, k, _⟩ => hnoKept k)
                  (fun hk => by rcases hk with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨_, k, _⟩ <;> exact hnoKept k)
                  (fun hcw => absurd (hest.symm.trans hcw) (by intro h0; cases h0))
                  hzw hcs htq hce' hfa hq5 ha5 hmk hfwk hfw2k hfwi).elim
        · exact (other_go_unreachable hRows hslot env hst estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom hmatch0 hrec.2.1.recv_fin_state.2 hseg hsyn hlift hv1 hv2
            (fun _ _ _ ha hn hc => hadv_slice ⟨ha, hn, hc⟩) (fun ⟨_, k, _⟩ => hnoKept k)
            (fun hk => by rcases hk with ⟨_, k, _⟩ | ⟨_, k, _⟩ | ⟨_, k, _⟩ <;> exact hnoKept k)
            (fun hcw => absurd (hest.symm.trans hcw) (by intro h0; cases h0))
            hzw hcs htq hce' hfa hq5 ha5 hmk hfwk hfw2k hfwi).elim
  · by_cases hbq : c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
          TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
          (ack.val < c.send.una.val ∨
            (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
              ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
                TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))) ∧
          c2.congestion.recovery = c.congestion.recovery ∧
          (c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨ ack.val = c.send.una.val) ∧
          ¬ eceCut c sg
    · -- A retained FIN, a quiet ACK of nothing new without an ECN-Echo cut, and text that stops
      -- before the FIN's run or no text (`TailGeometry`): the quiet same-ACK producer. The
      -- round's send count is kept, or SEG.ACK = SND.UNA with recovery kept: then
      -- The same-ACK frame reads the round (`SackRoundRead`).
      obtain ⟨hest, kept, hverd, geom, whichAck, hrecKept, hsentOr, hncut⟩ := hbq
      have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
      have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
      have hft : HasFourTuple c.state := by rw [hest]; trivial
      have hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2 := by
        rcases hsentOr with hsentKept | hav
        · exact Or.inl hsentKept
        · have hackEq : ack = c.send.una := UScalar.eq_of_val_eq hav
          have hlim : c.send.una.val < seq.LIMIT.val :=
            Nat.lt_of_le_of_lt env.una_le_max env.max_lim
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sameRound, _⟩ :=
            TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
              (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
              (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
              env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
              (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift
              (Nat.le_of_eq (congrArg UScalar.val hackEq))
          exact sameRound hackEq hrecKept (hmatch0.repair_sack_sync hft)
      obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak whichAck)
      obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
        (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
      subst hbts
      obtain ⟨u, _, hout, _⟩ := est_same_ack_quiet_no_eceCut_procOut (s' := s')
        hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
        hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin)
        (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom (fun _ => het0.2.2.2.2.1) (Or.inl hverd) hnoadv hgo hrun (fun h _ => guard h) hrecKept hsent
        hncut hs_le hc_le
        (fun u _ =>
          same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo
            hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes hnoadv rfl rfl rfl
            (fun e he => quietEntry_react (urgent_quiet_entries _ u _
              (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
      exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
    · by_cases hbt : c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
            TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
            arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
            sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
            TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window
      · -- A retained FIN and the third duplicate ACK (no text at RCV.NXT, URG clear):
        -- the third-duplicate producer.
        obtain ⟨hest, -, hverd, geom, hak, hthird⟩ := hbt
        have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
        have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
        obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
          (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
        subst hbts
        obtain ⟨u, _, hout, _⟩ := est_same_ack_third_procOut_from_row (hkiss := hkiss) (s' := s')
          hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
          hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack hfin
          (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
          hrfin geom (fun _ => het0.2.2.2.2.1) (Or.inl hverd) hak hgo hrun hthird hs_le hc_le
        exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩
      · by_cases hb1 : (c.state = .Established ∧ TcpLayerArrive.KeptFin c ∧ rxVerd c arv.segment = .accept ∧
              TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
              c.send.una.val < ack.val ∧ ¬ advEntered c c2 ack ∧ ¬ eceCut c sg)
        · -- A retained FIN and an advancing ACK without SACK entry or ECN-Echo cut, the text
          -- stopping before the FIN's run, lying off RCV.NXT or empty (`TailGeometry`), URG set or clear: the
          -- advancing producer.
          obtain ⟨hest, -, hverd, geom, hadv, hno_ent, hncut⟩ := hb1
          have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
          have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
          obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
            (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
          have hreact : ∀ q (optUrg : Option Nat),
              AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
                (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q
                  (sampOf c sg.stamps ack tv))
                m (rttOf c sg.stamps ack tv) optUrg
                (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
                false (inc.own.any Ev.isRebuilt) := by
            by_cases hfast : c.congestion.recovery = .Fast
            · obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
                hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin geom (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
              exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent
            obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
              hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin geom (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (Or.inl hverd) hbytes
            exact fun q optUrg => TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo tailCong tailSend (TcpLayerTopCloseArrivePeerFinInputs.peerFin_iss_lt_una_of_not_finWait1 hRows hslot env (by simp [IsOpenDataState, hest]) (by rw [hest]; intro h0; cases h0)) hlift hadv htv hfast hno_ent hncut
          subst hbts
          have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
          obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_no_cut (s' := s')
            hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
            hce (fun h _ => hce_back h) hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin) (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin
            geom (fun _ => het0.2.2.2.2.1) (Or.inl hverd) hgo hrun hlift hadv htv hno_ent hncut hs_le hc_le
            hreact
          exact ⟨ce && ecnOn c, _, _, _, _, _, hout⟩
        · by_cases hb2 : KeptJoinCase laws c c2 c' arv sg ack
          · exact keptJoin hb2 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
              hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
              hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
              hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
          · by_cases hb3 : CloseWaitClassSlice laws c c2 c' arv sg ack
            · exact closeWait hb3 hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env hnow
                hrecv hdec hsg hbts harv hrep hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2
                hrst hsyn hack (FinOk.of_false hfin) hingress hact hgo hrun hlift hsackArg
                hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
            · exact (other_go_unreachable hRows hslot env hst estJoinGeom fw1JoinGeom fw2JoinGeom fw1IssJoinGeom hmatch0 hrec.2.1.recv_fin_state.2 hseg hsyn hlift hv1 hv2
                (fun hE hacc nk _ _ _ => hbase ⟨hE, hRows.est_recv_fin at_ c hslot hE, nk, hacc⟩)
                hb1 hb2 hb3 hzw hcs htq hce' hfa hq5 ha5 hmk hfwk hfw2k hfwi).elim

#print axioms est_same_ack_quiet_no_eceCut_procOut
#print axioms est_same_ack_third_procOut_from_row
#print axioms other_go_procOut_of_procRowOk
#print axioms dataQuietGoPlusStep_of_arms
end TcpLayerTopDataArriveQuietResidual
