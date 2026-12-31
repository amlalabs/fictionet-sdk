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
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstQuietCutStepAndLatch
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.DataQuietGoInputsOfInputsResidual
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.Fw1JoinGeomCase
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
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
import TcpLayer.Lemmas.Data.General.Go.SameAck
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncSliceThird
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host.TakeGeneralGoSameAckQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Owed
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Row
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Go.PacedSlice

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields
  (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row ece_bit open_fields
   quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react
   QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple)
open TcpLayerTopRowsInvPlus (RowRecords LiveRecords)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoEceCut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **`ProcOut` + `ContainsEstimate` of an ESTABLISHED quiet ACK with an ECN-Echo cut**
(`est_same_ack_quiet_no_eceCut_procOut` with the cut): the reaction and the latch from
`est_quiet_cut_step_and_latch`, `retrans_timer_ge_lastSend` from `same_ack_retransmit` (the cut
may arm the retransmission timer at one SMSS), `ecn_sync` with the cut's `ecnMayMark`. With or
without URG; `hretrans` as without a cut. -/
theorem est_quiet_cut_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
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
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hsentKept : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (hcut : eceCut c sg)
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
          (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))))
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := by assumption) :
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
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes sameUna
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
      (by have h := paced.withheld; rwa [show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at h)
  obtain ⟨hstep, hlatch⟩ := est_quiet_cut_step_and_latch (m := m)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr_none hest hkf1 oldSynAcked hrfin hgeometry hverd
    hrst hsyn hack hfin hnoadv hgo hrun hbytes hquietc hrecKept hcut
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := t_est
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.records.2.1)
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    (hsettle := fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv (fun h _ => hquietc h)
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
      have haor : Fld.ack_owed_read.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_owed_read (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> decide))
          (paced.ack_owed_read _ _ hmatch0.ack_owed_read)
      have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes oldSynAcked rfl hnoadv hquietc
          hrecKept hsentKept (decide (eceCut c sg)) (fun hne => hlatch _ hne)
      have hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv (fun h _ => hquietc h) ⟨sameUna, sameMax⟩
          (by rw [t_agr])
          (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
      have hecn : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet (hsfin := hrec.records.2.1.fin_past_iss (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)) (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv oldSynAcked rfl rfl rfl hestL1
          hrb.ecn_off_quiet (fun ack h => hquietc ack ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun hc => TcpLayerTopEceCutReaction.eceCut_mayMark hrec.records.2.1 hft
            (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
            (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv
              (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0))
            rfl hc)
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
          obtain ⟨epochView, _, _, _, _, _, _⟩ :=
            go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
              timerWf.early_runs recvRoom recvLe (by omega)
              hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          simp only [ackView, Prod.mk.injEq] at epochView
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_quiet (u := u)
            env hmatch0 (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hseg hnoadv hgo epochView.2.2.2.2.1
            epochView.2.2.2.2.2.1 sameSettings sameIss sameUna t_est
      have hsc : Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        have hestL : established inc.agreed inc.proto = true := by
          unfold established
          rw [env.peer_syn, (hmatch0.snd_sync hft
            (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1, decide_eq_true oldSynAcked]
          rfl
        have hne : c.state ≠ .TimeWait := fun h0 => by
          rcases hest with e | e | e <;> rw [e] at h0 <;> cases h0
        obtain ⟨cutView, _, _, _, _, _, _⟩ :=
          go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
            timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
        simp only [ackView, Prod.mk.injEq] at cutView
        have hc'c2 : c'.congestion = c2.congestion := cutView.2.2.2.2.1
        obtain ⟨pos, lifted, unadv, -⟩ :=
          TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
        obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.same_ack_cut_cong (runsLaw laws)
          env.sacked (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong env.state hgo lifted
          unadv hcut
        rw [← hc'c2] at bm bcw bss
        -- the cut moves `reduced_until` past the old marker
        have hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until := by
          obtain ⟨-, -, -, -, -, -, hcutE, -⟩ := same_ack_ecn_row (x := x) (bufLaw laws)
            (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv
          have h1 := (hcutE hcut).2.1
          have hg := hcut.2
          unfold eceGuard at hg
          simp only [not_or, Nat.not_lt, Nat.not_le] at hg
          intro he
          rw [he] at h1
          omega
        have hrs : rs = [Entry.congestion c.now.val
            ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
            Entry.wire (.cwndReduced c.now.val)] := by
          show quietReaction c c' c.now.val (decide (eceCut c sg)) = _
          rw [decide_eq_true hcut, TcpLayerTopEceCutReaction.quietReaction_of_ru_ne hru]
          rfl
        show StreamClosed deviceMtu (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)
        rw [procInc_entries, ← hesdef, hrs]
        exact TcpLayerTopStreamClosedRxCut.sc_rx_pair_cut hmatch0 hft hne hestL oldSynAcked
          env.una_le_max env.flight_le u bm bcw bss
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans_full hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  exact ⟨u, hu, hout, hcont hrb.w_rtt_contained⟩

#print axioms est_quiet_cut_procOut

/-- **The ESTABLISHED quiet-ACK ECN-Echo cut arm of `other_go`** (`EstQuietCutSlice`): SEG.ACK
advances nothing and the native third-duplicate guard fails off SND.UNA
(`quiet_slice_noadv_guard`), then `est_quiet_cut_procOut`; `retrans_sync` from
`same_ack_retrans_sync_any`. -/
theorem otherGoEstQuietCutStep_holds : (OtherGoEstQuietCutStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hest, hverd, geom, whichAck0, hcut⟩ := hcase
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce := Or.inl hverd
  have hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true :=
    fun h _ => hce_back h
  have whichAck : ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)) :=
    whichAck0.imp id (fun h => ⟨h.1, h.2.1⟩)
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnf : c.congestion.recovery ≠ .Fast := fun hf =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hf hcut
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak whichAck)
  -- outside fast recovery the ACK check keeps the round's send count or the SACK blocks end it
  have hle_ack : ack.val ≤ c.send.una.val := by
    rcases whichAck with old | ⟨hak, _⟩
    · exact old.le
    · obtain ⟨_, run, _, exactAck⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      rw [hlift] at run
      rw [(TcpLayerArrive.ok_inj run).trans (exactAck.mp hak)]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨cg, c3, frame, -, -, h6, h7, -, hround, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
      env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift hle_ack
  -- an ACK below SND.UNA takes no SACK entry: the recovery state is `handle_ece`'s, kept
  have hrecKept : c2.congestion.recovery = c.congestion.recovery := by
    rcases whichAck0 with old | ⟨_, _, kept⟩
    · have hne : ack ≠ c.send.una := fun e => by rw [e] at old; exact Nat.lt_irrefl _ old
      rcases h7 with ⟨h7a, -⟩ | ⟨_, e, -⟩
      · rw [h7a, (h6 (fun e => absurd e hne)).1]
        exact frame.recovery_kept
      · exact absurd e hne
    · exact kept
  have hsentKept := hround hnf hrecKept
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  subst hbts
  obtain ⟨u, _, hout, _⟩ := est_quiet_cut_procOut (hkiss := hkiss) (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
    hce hce_back hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken) (Or.inl hest)
    (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom
    (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun guard hrecKept hsentKept hcut hs_le hc_le
    (fun u _ => same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
      (fun e he => quietEntry_react (urgent_quiet_entries _ u _
        (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
  exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩

#print axioms otherGoEstQuietCutStep_holds

end TcpLayerTopDataArriveOtherGoEceCut
