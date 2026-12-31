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
import TcpLayer.Lemmas.Data.General.Go.PacedSlice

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
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample w_rtt_native_of)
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
  (RowRecords LiveRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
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
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Discharged quiet same-ACK `ProcOut` + `ContainsEstimate` producer when `¬ eceCut c sg`**,
with or without URG: discharges `hstep`, `hlatch`, `hclock`, and `hrtimer_armed`, leaving
only `hretrans` (when `c.send.una.val < c.send.max.val`). The record's new last log is the
arrival, its optional urgent report `u` (none without URG) and `quietReaction`. An ACK of nothing
new is past our SYN (`open_go_advances`). -/
theorem est_same_ack_quiet_no_eceCut_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : LiveRecords deviceMtu (runsLaw laws) c inc)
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
      ValidTraceUntimed (ownConfig cfgOf (slotRecordId at_ c)) secret traceNet tolPpm inc.agreed inc.proto)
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
  obtain ⟨_, lifted, unadvanced, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have oldSynAcked : c.send.iss.val < c.send.una.val :=
    Nat.lt_of_le_of_ne env.iss_le_una fun same =>
      Nat.not_lt.mpr unadvanced (open_go_advances env hgo lifted (UScalar.eq_of_val_eq same.symm))
  have estOld : established inc.agreed inc.proto = true := by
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hret_no_cut, -⟩ :=
    same_ack_ecn_row (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin
      hgeometry hfin hverd hbytes hnoadv
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have paced := TcpLayerGoPaced.paced_slice
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
    (x := x) rfl rfl rfl rfl rfl m (es := []) (fun _ h => by cases h)
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    retrans_timer_ge_lastSend_of_timer_eq hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax (hret_no_cut hncut)
      (synRtoReinit_false_of_established _ estOld)
  have hallow1 : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
      (by have h := paced.withheld; rwa [show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at h)
  obtain ⟨hstep, hlatch⟩ := est_same_ack_quiet_step_and_latch_of_no_eceCut (m := m)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr_none hest hkf1 hrfin hgeometry hverd
    hrst hsyn hack hfin hnoadv hgo hrun hbytes hquietc hrecKept hncut
  obtain ⟨view, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, -, -, -, vcong, vcc, -⟩ := view
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.records.2.1)
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    (hsettle := fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv hquietc
      rw [hka, act] at cleared
      cases cleared) (contained := hrec.records.1.rto_est_sync) (x := x) (rs := rs)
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
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes oldSynAcked rfl hnoadv
          (fun h => hquietc h oldSynAcked)
          hrecKept hsentKept (decide (eceCut c sg)) (fun hne => hlatch _ hne)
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
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet (hsfin := hrec.records.2.1.fin_past_iss (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)) (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv oldSynAcked rfl rfl rfl
          (by rw [hestEq]; exact estOld)
          hrb.ecn_off_quiet (fun ack h => hquietc ack oldSynAcked ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)
          (fun cut => (hncut cut).elim)
          hrecKept (hrec.records.2.1.cwnd_le_largest hft).1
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
          hrec.records.2.1 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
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
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_quiet (u := u)
            env hmatch0 (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hseg hnoadv hgo
            vcong vcc sameSettings sameIss sameUna (by rw [hestEq]; exact estOld)
      have haor : Fld.ack_owed_read.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_owed_read (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> decide))
          (paced.ack_owed_read _ _ hmatch0.ack_owed_read)
      have hsc : Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        have hne : c.state ≠ .TimeWait := fun h0 => by
          rcases hest with e | e | e <;> rw [e] at h0 <;> cases h0
        show StreamClosed deviceMtu (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)
        rw [procInc_entries, ← hesdef]
        exact TcpLayerTopStreamClosedRxCut.sc_same_ack_quiet (t1 := x.t) env hmatch0 hft hne
          (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
          estOld oldSynAcked (hrec.records.2.1.cwnd_le_largest hft).1 hseg hnoadv hgo vcong
          hrecKept (fun hak ht hf hl hg => hquietc hak oldSynAcked ⟨ht, hl, hg, hf⟩)
          (fun hc => absurd hc hncut) u
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans_full hkarn hrtimer hcubic
        (fun _ hu _ _ _ _ => by
          have h1 := congrArg UScalar.val hu
          have h2 := congrArg UScalar.val sameUna
          have h3 := congrArg UScalar.val sameIss
          omega))
  exact ⟨u, hu, hout, hcont hrb.w_rtt_contained⟩


end DischargedSubObligations

end TcpLayerTopDataArriveQuietResidual
