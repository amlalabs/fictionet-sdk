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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.CongSync.PeerFinReactionStepPinned
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.OtherGo.EceCut.EstAdvCutReactionOk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TakesTextIssLtUnaOfFast
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn.AdvEcnSyncSliceNocut
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.GoStepAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read.NativeReceiveRttSample
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Proc.Fields
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.ReducedWindowCut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.Base
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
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

/-! ## `ProcOut` -/

/-- **`ProcOut` + `ContainsEstimate` of an advancing ACK with an ECN-Echo cut on a row the ACK
keeps in its state** (`AdvKept`: ESTABLISHED, or FIN-WAIT-1 leaving our FIN unacknowledged),
outside fast recovery and with no SACK entry (`est_adv_procOut_no_cut` with the cut's burst: the
congestion record then `cwndReduced`). `cong_sync` from `est_adv_cong_sync_any` and
`cong_sync_snoc_cwndReduced`, `ecn_sync` from `adv_ecn_sync_slice_any`, `cubic_sync` from
`est_adv_cut_cubic_sync`; the rest as without a cut. -/
theorem est_adv_procOut_cut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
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
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed (ownConfig cfgOf (slotRecordId at_ c)) secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) (hnf : c.congestion.recovery ≠ .Fast)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf (runsLaw laws) c sg.stamps ack tv))
        m (rttOf (runsLaw laws) c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        true (inc.own.any Ev.isRebuilt)) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
      let samp := sampOf (runsLaw laws) c sg.stamps ack tv
      let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
      let cv : CongestionVars :=
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      let es := burstEs x.t optRtt optUrg (some cv) true
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true []
      let inc' := procInc inc (Entry.received x m :: es)
      ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        at_ c c' init inc x m rest inc' optUrg ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := fun hi =>
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val hi.2.1) hcut
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hest.textIss_of hni
  have hft : HasFourTuple c.state := hest.takesText.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val :=
    TcpLayerTopDataArriveQuietResidual.advKept_iss_lt_una hRows hslot env hest hni
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hsamp := open_ts_sample (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by rcases hest.1 with h0 | h0 <;> simp [IsOpenDataState, h0])) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  let samp := sampOf (runsLaw laws) c sg.stamps ack tv
  let optRtt := rttOf (runsLaw laws) c sg.stamps ack tv
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hnfr := no_further_reactions (deviceMtu := deviceMtu) (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
  have hkarn := est_adv_karn_covered env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hlift hadv hhi
  obtain ⟨c5, c6, _, _, hearly, -, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt (some cv) true hreact []
      (hnfr [] c.now.val).1 (fun _ _ => (hnfr _ 0).2.2) hkarn (w_rtt_native_of hadv htv)
      (hnfr [] 0).2.1 hrb.w_rtt_contained hclk hnow' hrec.records.2.1.shift_off (fun _ _ h => nomatch h)
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish0⟩ := hstep_adv
  have hfinish := fun hf => hfinish0 hf (fun hia' => absurd hia' hni)
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
  let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
  let es := burstEs x.t optRtt optUrg (some cv) true
  have hes_eq : burstEs x.t optRtt optUrg (some cv) true ++ ([] : List (Entry Msg)) =
      headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)] := by
    simp [burstEs, headEs, optEntry, optCwnd, List.append_assoc]
  have hreact_es : ∀ e ∈ headEs x.t optRtt optUrg ++
      [Entry.congestion (Message := Msg) x.t cv, Entry.wire (.cwndReduced x.t)],
      ReactEntry e := by
    intro e he
    simp only [headEs, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · cases hr : optRtt with
      | none => simp only [hr, optEntry] at he; cases he
      | some r =>
        simp only [hr, optEntry, List.mem_singleton] at he
        exact Or.inl ⟨x.t, r, he⟩
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        exact Or.inr (Or.inl ⟨x.t, n, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x.t, cv, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x.t, rfl⟩)))
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest.takesText)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest.takesText hgo).takesText hest.takesText).hasFourTuple
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env hest hgo hlift hadv view
  have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps c.incarnation.send.una ack c'.rtt env.rtt_valid := by
    rw [t_rtt]; exact (observation hiu).2
  have ackTail := view
  simp only [ackView, Prod.mk.injEq] at view
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have hi := hi0 (TcpEffect.AckInside.of_advancing env.iss_le_una hadv hhi)
  have iss2 : c2.send.iss = c.send.iss := hi.iss_kept
  have una2 : c2.send.una = ack := by
    rw [hi.una_after]; simp [hadv]
  have max2 : c2.send.max = c.send.max := hi.max_kept
  have hc'una : c'.send.una = ack := by rw [view.2.1]; exact una2
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hest.takesText hiu hshift hseg hsyn hack
    rfl rfl hgo view.2.1 hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h1 := hsnd1.2.2.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una,
        view.2.1, iss2] at h1
      exact h1.trans (decide_eq_true (hiu.trans hadv))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
      hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  let suffix : List (Entry Msg) := optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
    [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    simp only [headEs, suffix, List.append_assoc] at he ⊢
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · rfl
    · rfl
  have hrto_est := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
    (l' := l) (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
    hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt observed env.clock_far
    htv (w_rtt_native_of (lwE := runsLaw laws) hadv htv tv htv)
    (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv] ++ optCwnd (decide (eceCut c sg)) x.t))).rto ≤
        (c'.rtt.rto.val : Rat) := by
    have h0 := (hrto_est.1 hft').1
    have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++
          optCwnd (decide (eceCut c sg)) x.t := by
      rw [decide_eq_true hcut]
      simp [headEs, suffix, optCwnd, List.append_assoc]
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, hsp] at h0
    exact h0
  obtain ⟨hst', hset_reads, htw_clear, hAlgorithm⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := l ++ procEv (slotRecordId at_ c)
      inc.pair x m :: advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (nm' := slotRecordId at_ c') (x := x) (m := m)
      (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)])
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg
      hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hreact_es
  have hcong0 := (est_adv_cong_sync_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (reduced := true)
    hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin
    hverd hbytes rfl hlift hadv huna'
    (fun hent => absurd hent hno_ent)).1 hno_ent
  have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) := by
    rw [show (Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]) : List (Entry Msg)) =
        (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])) ++
          [Entry.wire (.cwndReduced x.t)] by simp]
    exact TcpLayerTopCloseArrivePeerFinResidual.cong_sync_snoc_cwndReduced hcong0
  have hmay : eceCut c sg → ecnMayMark inc.proto = true := fun hc =>
    TcpLayerTopEceCutReaction.eceCut_mayMark hrec.records.2.1 hft (by rcases hest.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
      (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv
        (by rcases hest.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1))
      rfl hc
  have hecn0 := TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_sync_slice_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
    (cv := cv) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu rfl rfl rfl hlift hadv
    huna' hrb.ecn_off_quiet hmay hrto' hno_ent rfl
  have hecn : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) := by
    rw [show (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)] : List (Entry Msg)) =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++
          optCwnd (decide (eceCut c sg)) x.t by
      rw [decide_eq_true hcut]; simp [optCwnd]]
    exact hecn0
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (nm' := slotRecordId at_ c') (x := x) (m := m)
    (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)])
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hun_nx
      (hrec.records.2.1.synack_head hft (by intro h0; rcases hest.1 with h1 | h1 <;> rw [h1] at h0 <;> cases h0))
      (by have := env.iss_le_una; omega) rfl rfl rfl
    hreact_es
  have halive := est_proc_alive_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (x := x) (m := m) (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)])
    hR hRows hslot hcs_nm hmatch0 hrec.records.2.1 env hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
    hfin hverd hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hefin := TcpLayerTopDataGeneralGoProcFields.adv_early_fin_below_edge hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hco : Fld.crossing_offers.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) := by
    intro _ he
    have hestP : established inc.agreed
        (inc.proto ++ [.received x] ++
          proj (headEs x.t optRtt optUrg ++
            [Entry.congestion (Message := Msg) x.t cv, Entry.wire (.cwndReduced x.t)])) =
        established inc.agreed (inc.proto ++ [.received x]) := by
      unfold established
      have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact_es
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
    rw [show (procInc inc _).agreed = inc.agreed from rfl,
      TcpLayerTopDataGeneralGoAckObs.proto_procInc, hestP, hestAfter] at he
    cases he
  have hkept' : Fld.kept_fin_backed.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) :=
    hkept _ _ _
  have hefin' : Fld.early_fin_below_edge.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) :=
    hefin _ _ _
  have hcubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) :=
    est_adv_cut_cubic_sync hR hcs_nm hmatch0 env hest.1 hiu hestL hestAfter hgo hlift hadv hhi hno_ent hnf hcut
      view.2.2.2.2.1 view.2.2.2.2.2.1 hAlgorithm (by rw [view.2.1, iss2]) hc'una huna'
  have hres := hfinish (fun f => by
    rw [hes_eq]
    have hc'c2 : c'.congestion = c2.congestion := view.2.2.2.2.1
    obtain ⟨bm, bcw, bss⟩ := est_adv_cut_bound env hgo hlift hadv hnf hno_ent hcut
    rw [← hc'c2] at bm bcw bss
    have hne : c.state ≠ .TimeWait := fun h0 => by
      rcases hest.1 with e | e <;> rw [e] at h0 <;> cases h0
    have hiss : c.send.iss.val < c.send.una.val :=
      Nat.lt_of_le_of_ne env.iss_le_una
        (fun e => TcpLayerTopDataGeneralGoSameAckFields.eceCut_una_ne_iss hcut e.symm)
    have hburst : burstEs x.t optRtt optUrg (some cv) true =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)] := by
      rw [← hes_eq, List.append_nil]
    have hsc0 := TcpLayerTopStreamClosedRx.sc_rx_burst (emit := true) (x := x) (m := m) (t := x.t)
      (optRtt := optRtt) (optUrg := optUrg) (cv := cv) hmatch0 hft hne
      (TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong hmatch0 hft hestL hiss env.una_le_max
        env.flight_le (burstEs x.t optRtt optUrg (some cv) true)
        (k := (headEs x.t optRtt optUrg).length) (t := x.t) (cv := cv)
        (by rw [hburst, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
        (by show c'.congestion.mss.val = _; rw [bm]) bcw bss
        ⟨(headEs x.t optRtt optUrg).length + 1, x.t, by
          rw [hburst, List.getElem?_append_right (Nat.le_succ _),
            show (headEs x.t optRtt optUrg).length + 1 - (headEs x.t optRtt optUrg).length = 1 by omega]
          rfl⟩)
      (Or.inl rfl)
    rw [hburst] at hsc0
    exact adv_open_fields (hsc := by
        show StreamClosed deviceMtu (network inc.pair) inc.agreed (entries (procInc inc _).log)
        rw [procInc_entries]
        exact hsc0)
      (haor := (TcpLayerGoPaced.paced_slice (bufLaw laws) (runsLaw laws) env hmatch0
        hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText
        hest.kept hrfin hgeometry hfin hverd hbytes (x := x) rfl rfl rfl rfl rfl m
        hreact_es).ack_owed_read _ _ hmatch0.ack_owed_read) (hsato := by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 : c'.send.iss.val = c.send.iss.val := by rw [view.2.1, iss2]
        have h4 := congrArg UScalar.val hc'una
        omega) hcong hecn howed halive htw_clear hset_reads hco hkept'
      (by
        rcases (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          hest.takesText hgo).takesText hest.takesText with e | e | e <;>
          simp [Fld.holds, hst', e]) hcubic hefin'
      (TcpLayerTopDataGeneralGoAdvTail.orphan_release_after_open_ack env hmatch0 hft hgo ackTail
        (by rw [procInc_entries])).2 f)
  dsimp only at hres ⊢
  rw [List.append_nil] at hres
  exact hres

#print axioms est_adv_procOut_cut

/-- **The advancing-ACK ECN-Echo cut arm of `other_go`** (`EstAdvCutSlice`: ESTABLISHED, or FIN-WAIT-1
leaving our FIN unacknowledged, accepted or of the zero-window allowance): in fast
recovery an ECN-Echo is no cut (`not_eceCut_of_fast`), so the row is outside it; the reaction is
`est_adv_cut_reaction_ok`, then `est_adv_procOut_cut`. -/
theorem otherGoEstAdvCutStep_holds : (OtherGoEstAdvCutStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hk, _, hverdCase, hadv, hno_ent, hcut⟩ := hcase
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := fun hi =>
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val hi.2.1) hcut
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hk.textIss_of hni
  have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := hk.takesText
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hrfin : c.recv.fin = false := TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot
    hmatch0 hrec.records.2.1.recv_fin_state ht
  have hnf : c.congestion.recovery ≠ .Fast := fun hfast =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.records.2.1 hft hfast hcut
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  -- The run, CE mark and verdict: accepted, or the zero-window allowance with the run at
  -- `ce = false` (`TcpLayerTopDataArriveQuietResidual.run_ce_false`).
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ := TcpLayerTopDataArriveQuietResidual.run_of_verdict_case
    env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
    hseg hrst hsyn hack hgo hrun0 hk hrfin geom (hfin.untaken) hverd hbytes
  have hreact := est_adv_cut_reaction_ok (bts := bts) (m := m) (tv := tv) hrel hR hRows hslot
    hcs_nm hmatch0 hrec env hnow hseg hsyn hack hnet hdst hsrc hrr hgo hrun0 hk hrfin
    tailCong tailSend tailFour (TcpLayerTopDataGeneralGoTakesText.KeptFinOk.of_untaken hfin.untaken)
    hverd hbytes hlift hadv htv hnf hno_ent hcut
  rw [decide_eq_true hcut] at hreact
  subst hbts
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_cut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (hfin.untaken) hk hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun0 hlift hadv htv hno_ent hcut hnf hs_le hc_le
    hreact
  exact ⟨ce0 && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoEstAdvCutStep_holds

end TcpLayerTopDataArriveOtherGoEceCut
