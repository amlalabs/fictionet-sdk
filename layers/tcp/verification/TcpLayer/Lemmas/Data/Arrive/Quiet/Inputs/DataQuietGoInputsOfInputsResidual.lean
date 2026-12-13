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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Host.ColdMask
import TcpLayer.Lemmas.Data.General.Go.Host.Match.GoSliceMatchFields
import TcpLayer.Lemmas.Data.General.Go.Host.Persist.GoSliceAckView
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceSlotWf
import TcpLayer.Lemmas.Data.General.Go.Host.Slot.GoSliceTailOwes
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.GoStepSliceReact
import TcpLayer.Lemmas.Data.General.Go.React.SameAckKarnThird
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Recv.GoSliceKeepsNoFin
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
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
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.TakeGeneralGoSliceReact
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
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
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.SndShift
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.AdvCutCong
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.BindingQuiet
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
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceCut open_fields quietReaction_time)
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
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveQuietInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section EstablishedProcOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The host events of the optional urgent report and the reaction after a
receive are the connection events of their entries. -/
theorem toHostLog_urgentRest (nm t : Nat) (u : Option Nat) (rs : List (Entry Msg)) :
    toHostLog ((match u with
      | none => []
      | some n => [.queueReport nm t (.urgent n)] : List (CallsEv Msg)) ++
        rs.map (reactCall nm)) =
      (optEntry u (fun n => Entry.report t (.urgent n)) ++ rs).map
        fun e => HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
  rw [toHostLog_append, TcpLayerTopDataGeneralGoReact.toHostLog_reactCalls, List.map_append]
  congr 1
  cases u <;> simp [optEntry, toHostLog, TcpLayerTopDataGeneralGoReads.reactTag]

/-- **`ProcOut` + `ContainsEstimate` on the `Established` same-ACK `.accept` slice** for
any `net : Network` (fixing `take_general_go_slice_react`'s network direction so
`net = netSwap (TcpSegmentRfc.netOf netR)` works directly). With or without URG:
the record's new last log is the arrival, its optional urgent report `u` (none
without URG) and the quiet reaction `rs`; `hfields` names the open fields for
every such `u`. -/
theorem est_same_ack_procOut_react {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    {x : Rx} {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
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
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hrs : ∀ e ∈ rs, QuietReact e) (hrt : ∀ e ∈ rs, e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hfields : ∀ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) →
      ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_reopen_log → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .device_mss_sync → f ≠ .v6_device → f ≠ .smss_le_send_mss → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync → f ≠ .last_send_rto →
      f ≠ .kept_fin_backed → f ≠ .early_fin_below_edge → f ≠ .tw_retransmit_clear → f ≠ .settings_reads → f ≠ .crossing_offers →
      f ≠ .syn_recv_crossing_offer → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest → f ≠ .orphan_release → f ≠ .passive_binding_sync → f ≠ .release_orphaned →
      f ≠ .ka_owed_rxs_due →
      f ≠ .invalid_ack_sync →
      f.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
          ((match u with
            | none => []
            | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
            rs.map (reactCall (slotRecordId at_ c))))
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m ::
          (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))))
    (contained : TcpLayerTopRowRecovery.RtoEst c inc)
    (hreads : RowReads deviceMtu c inc)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ e ∈ rs, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y)) :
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
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto
            (procInc inc (Entry.received x m ::
              (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).agreed
            (entries (procInc inc (Entry.received x m ::
              (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).log)).estimate) := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have h_cold_mask_sound : ColdMaskSound c' := by
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected hft).next_le_edge
    have hedge := (hwf.connected hft).edge_lt_limit
    exact TcpLayerTopDataGeneralGoHost.go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env
      hwf.recv_ring hwf.early_runs hle (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hverd hbytes
  obtain ⟨hready, t_st, t_agr, t_reset, -, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_fin, t_len, t_un, t_nm, -, -, -, -, t_iss, t_una, -, -, t_rtt, -, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
      hfin hverd hnoadv hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have hnss : c.state ≠ .SynSent := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) (by rw [hcs_nm]; simp) hmatch0
  -- an ACK of nothing new leaves `established` as it was
  have hestSame : established inc.agreed (inc.proto ++ [.received x]) =
      established inc.agreed inc.proto :=
    TcpLayerTopDataProcRetransObs.established_snoc_rx_noadv _ _ _ (by rw [hx]; exact hsyn)
      (by rw [hx, env.snd_una]; exact hnoadv)
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk (inc.proto ++
      [.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)]) :=
    fun _ => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩
  have hactive : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hactive
      (by rcases hest with e | e | e <;> simp [IsOpenDataState, e]) arv hingress
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  obtain ⟨c5, c6, -, -, hearly, hkept, hout⟩ := TcpLayerTopDataGeneralGoReact.goStep_slice_react (s' := s')
    (hcompat := fun _ => TcpLayerTopDataGeneralGo.crossingAckCompatible_of_row hRows hslot hft hnss
      hmatch0 env (fun _ hoff => hreads.shift_off hft hnss hoff))
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hkf1 hrfin hgeometry history hfin hverd hurgp hnoadv hce_back hbytes
    hdata hnet m hlocal hret none
    (fun _ _ hs => nomatch hs) hports ⟨hdst, hsrc, hloc⟩ hdispatch hfresh rs
    (fun e he => ⟨quietReact_reaction (hrs e he), hrt e he⟩) hstep hsettle hloss
  -- without URG there is no urgent report
  have hu_none : arv.segment.header.flags.urg = false →
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg = none := by
    intro hurg
    have mask : (sg.flags &&& arrive.URG) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
        (by rw [← hseg.flags]; exact hurg)
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport TcpLayerTopDataGeneralGoTextUrg.urgentNotify
    simp [mask]
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
          (keptPeerFin c6).toList) none := by
    rw [hx, hearly, hkept]
  rw [← hx6] at hout
  obtain ⟨-, hnp2, himp⟩ := hout
  generalize TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg = u at hu_none hnp2 himp
  -- the record's new last log and the host's events
  let es : List (Entry Msg) := optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs
  let rest : List (CallsEv Msg) :=
    (match (generalizing := false) u with
      | none => []
      | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
      rs.map (reactCall (slotRecordId at_ c))
  let inc' := procInc inc (Entry.received x m :: es)
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hinc' : inc' = procInc inc (Entry.received x m :: es) := rfl
  have hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest := rfl
  have hesQ : ∀ e ∈ es, QuietEntry e := urgent_quiet_entries x.t u rs hrs
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened (inc'.own.any Ev.isRebuilt) := hnp2
  have hact : x.d.action = .process := by rw [hx]; rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rcases hest with e | e | e <;> rw [e]
  obtain ⟨-, -, -, howed⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      (∀ o, TcpProtoSpec.Reply.rst o ∉
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x])) ∧
      (rxInWin c arv.segment = true →
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x]) =
          TcpProtoSpec.owedReplies inc.agreed inc.proto) := by
    rcases hverd with hacc | ⟨hout, -⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact (by rw [hx]; exact hacc) hphase hmatch0.not_ended
      exact ⟨a1, a2, by rw [a4]; exact hmatch0.no_owed_rst, fun _ => a4⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact (by rw [hx]; exact hout) hphase hmatch0.not_ended
      refine ⟨a1, a2, fun o ho => ?_, fun h0 => by rw [rxInWin_of_outside hout] at h0; cases h0⟩
      rw [a4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · simp at ho
  have hreact : ∀ e ∈ es, ReactEntry e := fun e he => quietEntry_react (hesQ e he)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
      RowReadyOrDeferred c' := by
    intro hne
    cases hin : rxInWin c arv.segment
    · exact Or.inl (TcpLayerTopDataGeneralGo.goStep_slice_recv_tail_untaken hRows hslot hmatch0 env
        hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd
        hce_back hbytes hdata none (fun _ _ hs => nomatch hs) hin).1
    apply hready
    -- a row that takes text is past SYN-RECEIVED and holds no SYN,ACK retry
    refine (hDue.owed_conn_replies at_ c inc hactive ?_).resolve_right (fun held => ?_)
    · rwa [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed hin] at hne
    · rcases hest with e | e | e <;> exact conn.State.noConfusion (e.symm.trans held.2.1)
  -- our SYN acknowledged, or SND.UNA = ISS with the processed row's probe unanswered
  have hissCase : TcpLayerTopDataGeneralGoTakesText.TextIss c ∨ (c.send.una = c.send.iss ∧
      c.send.iss.val < c.send.max.val ∧
      (HasFourTuple c'.state → c'.send.una = c'.send.iss → c'.probe_answered = conn.Answered.No)) := by
    by_cases hui : c.send.una = c.send.iss
    · -- no zero-window probe was seen at SND.UNA = ISS (`RowReads.syn_unseen`), so the ACK
      -- answers none (`arrive_ack_with_probe_answer_spec`)
      refine Or.inr ⟨hui, hiss_max, fun _ _ => ?_⟩
      have hntw : c.state ≠ .TimeWait := by
        rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
      have hunseen : c.retrans.probe_seen = false := hreads.syn_unseen hntw hft hui
      have hno : c.probe_answered = conn.Answered.No := hmatch0.syn_probe_unanswered hft hui
      have hwf := hRows.slot_wf at_ c hslot
      have wle := (hwf.connected hft).next_le_edge
      have wedge := (hwf.connected hft).edge_lt_limit
      have wroom := (hwf.connected hft).window_storage
      have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      obtain ⟨hans2, -, -⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
          env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight hgo
      obtain ⟨-, -, -, t_pa, -, -⟩ :=
        est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
          hwf.early_runs wroom wle (Nat.lt_of_lt_of_le wedge (Nat.sub_le _ _)) hseg hrst hsyn
          hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
      rw [t_pa]
      rcases hans2 with h0 | ⟨-, h0⟩
      · rw [h0, hno]
      · rw [hunseen] at h0; cases h0
    · refine Or.inl (TcpLayerTopDataGeneralGoTakesText.TextIss.of_lt ?_)
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      have := env.iss_le_una
      omega
  have hfields1 := TcpLayerTopDataGeneralGoHost.go_slice_match_fields (hkiss := hissCase)
    (inc' := procInc inc [Entry.received x m])
    (l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m]) hRows hdec hsg hslot hest hkf1 hgo hrun
    hmatch0 env harv hdisc0 hce hrst hsyn hack hrfin hgeometry
    history
    hfin hverd hnoadv hce_back m none (fun _ _ hs => nomatch hs)
    hx
    rfl rfl
  have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) rest es hesQ
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (es.map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ es
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++ rest := by
    rw [hl']; simp
  have hmatch_fields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .orphan_release → f.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    intro f hts hack_timer hsnd _
    by_cases ho : f = .no_pending_obl
    · subst f; exact hnp'
    by_cases hka_rxs : f = .ka_owed_rxs_due
    · subst f
      exact TcpLayerTopDataGeneralGoAckObs.kaOwedRxsDue_of_alive_sync hact hreact
        (by apply hfields u hu_none <;> intro impossible <;> cases impossible)
    by_cases hopen : f = .cong_sync ∨ f = .ecn_sync ∨ f = .owed_sync ∨ f = .alive_sync ∨
        f = .ack_allowance_sync ∨ f = .retrans_sync ∨ f = .karn_sync ∨
        f = .retrans_timer_ge_lastSend
    · rcases hopen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply hfields u hu_none <;> intro hcontra <;> cases hcontra)
    by_cases hls : f = .listen_sync
    · subst f; intro state; rw [t_st] at state; rcases hest with e | e | e <;> rw [e] at state <;> cases state
    by_cases hlc : f = .syn_recv_listen_carried
    · subst f; intro state; rw [t_st] at state; rcases hest with e | e | e <;> rw [e] at state <;> cases state
    simp only [not_or] at hopen
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hopen
    by_cases hcubic : f = .cubic_sync
    · subst f
      apply hfields u hu_none <;> intro impossible <;> cases impossible
    by_cases hsc : f = .stream_closed
    · subst f
      apply hfields u hu_none <;> intro impossible <;> cases impossible
    by_cases hpbs : f = .passive_binding_sync
    · subst f
      rw [hsplit, hl1]
      exact TcpLayerTopDataGeneralGoSameAckReact.passive_binding_sync_quiet
        (by apply hfields1 <;> intro impossible <;> cases impossible) hesQ
        (TcpLayerTopDataGeneralGoSameAckReact.nonOpen_urgent_react (slotRecordId at_ c) x.t u rs
          (fun e he => Or.inl (hrs e he)))
    rw [hsplit, hl1]
    exact react_frame f h6 (fun o hor => hkept o (reads_kept f h1 h2 h7 h6 hls hlc ho hcubic hsc hpbs o hor))
      (hfields1 f hts hack_timer hsnd ho h1 h2 h3 h4 h5 h6 h7 h8 hcubic hsc hka_rxs)
  have h_pre_sync_clean : (c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize) := by
    rw [t_st]
    exact ⟨(fun hh => by rcases hest with e | e | e <;> rw [e] at hh <;> cases hh),
      (fun hh => by rcases hest with e | e | e <;> rw [e] at hh <;> cases hh),
      (fun hh => by rcases hest with e | e | e <;> rw [e] at hh <;> cases hh)⟩
  have h_receive_shift_sync : HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0) := by
    intro _
    have h0 := hRows.receive_shift_sync at_ c hslot hft
    rw [t_st, t_agr]; exact h0
  have hncl0 : c.state ≠ .Closed := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hreset0 := hRows.live_no_reset at_ c hslot hncl0
  have h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None :=
    fun _ => t_reset.trans hreset0
  have h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true :=
    fun hne => absurd (t_reset.trans hreset0) hne
  have h_retrans_limits_wf : c'.retrans.r2_syn_ms = 180000#u64 ∧
      c'.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT :=
    ⟨by rw [t_r2s.1]; exact hRows.retrans_limits_wf at_ c hslot,
     by rw [t_r2s.2]; exact hRows.next_rtt_default at_ c hslot⟩
  have h_ts_offset_sync : TsOffsetSync key c' :=
    (hRows.ts_offset_sync at_ c hslot).of_stamps (fun _ => hft)
      (by rw [t_st]; intro hss; rcases hest with e | e | e <;> rw [e] at hss <;> cases hss) t_ends t_tso (by rw [t_agr])
  have h_live_no_close_report : c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None :=
    fun _ => by rw [t_rep.1]; exact hRows.live_no_close_report at_ c hslot hncl0
  have h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val := by
    rw [t_slen]; exact hRows.rx_shift_eq at_ c hslot
  obtain ⟨-, -, -, h_slot_wf⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_slot_wf (config := config) (key := key) hRows hslot
      hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd
      hce_back hbytes hdata none (fun _ _ hs => nomatch hs) l' inc'
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have oldRtoFloor := (timerWf.connected hft).rto_min
  have oldRtoCap := (timerWf.connected hft).rto_max
  have recvRoom := (timerWf.connected hft).window_storage
  have rtoRange : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
    rw [t_rtt]; exact ⟨oldRtoFloor, oldRtoCap⟩
  obtain ⟨persist, persistWake, -, state, nowEq, configEq⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_persist_wake (bufLaw laws) (runsLaw laws) env hmatch0
      timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry hfin hverd hbytes s.clock (hNB.persist_at_una at_ c inc hactive)
  have persistFloor : c'.timers.persist ≠ seq.FAR →
      ∃ t, t ≤ c'.now.val ∧ min (t + 1) seq.FAR.val ≤ c'.timers.persist.val := by
    intro finite
    have kept := persist.resolve_right finite
    have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
    obtain ⟨t, before, floor⟩ := hNB.persist_floor at_ c inc hactive oldFinite
    exact ⟨t, by rw [nowEq]; exact before, by rw [kept]; exact floor⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack
      hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := by
    subst hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, retained, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row
        (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none)
        (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
        timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin
        hgeometry hfin hverd hbytes hnoadv
    exact retained
  have hok : ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc' :=
    same_ack_procRowOk_react (s' := s') hR hRows hNB hDue hslot hcs_nm hmatch0 env hrecv0 hdec hsg
      rfl hrep0 hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      history
      hfin hverd hnoadv hce_back none
      (fun _ _ hs => nomatch hs) m hx hesQ hinc' hl' hmatch_fields
      (fun hui => by
        -- SND.UNA = ISS: `go_snd_sync_open` with SND.UNA and IRS kept
        have hntw : c.state ≠ .TimeWait := by
          rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
        obtain ⟨c5, c6, -, hkeep, -, hpost, tin, tout⟩ :=
          TcpLayerTopDataGeneralGo.goStep_slice_recv_tail hRows hslot hmatch0 env hrecv0 hseg
            hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back
            hbytes hdata none (fun _ _ hs => nomatch hs)
        obtain ⟨-, -, -, -, -, -, urgentPost, -⟩ := hpost
        have hirs : c'.recv.irs = c.recv.irs := by
          rw [TcpLayerTopDataGeneralGo.tail_any_frame tin tout]
          exact urgentPost.2.1.trans (congrArg (fun r => r.irs) hkeep.1)
        obtain ⟨view, -⟩ := TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit
          (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
          (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
        simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
        obtain ⟨net0, -, -, het0⟩ :=
          (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
        have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
          TcpLayerTopSndShift.snd_shift_now hR (by rw [hcs_nm]; simp) hmatch0 hft hnss
            (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized het0.2.2.2.2.1
              hmatch0.not_ended hphase)
            (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hphase) hreads.shift_off
        dsimp only [Fld.holds]
        exact TcpLayerTopCloseArriveClosingGoFields.go_snd_sync_open (bufLaw laws) (runsLaw laws) env
          hmatch0 hft hntw (Or.inr ⟨t_una, hirs⟩) hshift hseg hsyn hack (by rw [hx]; rfl)
          (by rw [hx]; rfl) hgo view.2.1) h_cold_mask_sound
      h_live_no_reset h_live_no_close_report h_rx_shift_eq h_retrans_limits_wf h_ts_offset_sync
      h_receive_shift_sync h_pre_sync_clean rtoRange
      ⟨persistFloor, persistWake, (fun tw => by
        rw [state] at tw
        rcases (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          hest hgo).takesText hest with e | e | e <;> rw [e] at tw <;> cases tw),
        (by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot)⟩
      sendSpace h_slot_wf h_owed_conn_replies hclk hnow'
        (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) keepHold hready
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by rw [he]; omega))))
      (fun hq => Or.inl (Or.inl (t_fin (by rw [hq]; intro hh; cases hh))))
      (fun hq _ _ _ => Or.inl (t_fin (by rw [hq]; intro hh; cases hh)))
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by
        have e : c'.send.una.val = c'.send.max.val := by rw [he]
        omega))))
      h_pending_reset_tracked (fun h0 => False.elim (h0 hnp'))
  have rtoEq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    have hsplit2 : entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es := by simp
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
    show rtoAfter _ inc.agreed _ = _
    rw [hsplit2]
    cases hE : established inc.agreed inc.proto
    · -- SND.UNA = ISS: the log stays unestablished
      have hun1 : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = false := by
        rw [TcpLayerTopDataRfc.proj_append]; exact hestSame.trans hE
      rw [(TcpLayerTopDataGeneralGoSameAckReact.rto_append_quiet_unest _ _ _ _ hun1 hesQ).1,
        TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est _ _ _ _ _ (hestSame.trans hE)]
    · have hestp : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
        rw [TcpLayerTopDataRfc.proj_append]; exact hestSame.trans hE
      rw [(TcpLayerTopDataGeneralGoSameAckReact.rto_append_quiet _ _ _ _ hestp hesQ).1,
        TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hE trivial]
  have hrtt : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    rw [t_rtt, rtoEq]; exact id
  exact ⟨u, hu_none, himp hok (fun _ => hrtt (contained (by rcases hest with e | e | e <;> rw [e] <;> trivial))), hrtt⟩

/-- **Discharged quiet same-ACK `ProcOut` + `ContainsEstimate` producer** for any
`net : Network` from `RowRecords`: discharges `alive_sync`, `ecn_off_quiet`,
`ecn_may_mark`, `old_ack_deadlines`, `w_rtt_contained`, `karn_sync`, `ack_allowance_sync`,
`owed_sync` (when `sg.text = 0`), and `retrans_timer_ge_lastSend`. -/
theorem est_same_ack_quiet_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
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
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hurg : arv.segment.header.flags.urg = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hquietc : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hsentKept : c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- Remaining quiet same-ACK sub-obligations:
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (quietReaction c c' c.now.val (decide (eceCut c sg))))
    (hlatch :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      quietReaction c c' c.now.val (decide (eceCut c sg)) ≠ [] →
        fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
        c.congestion.recovery = .Fast)
    (hretrans :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
      Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
        (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs)))
    (hrtimer_armed : core.num.U64.saturating_add c.now (TcpEffect.rtoMs c) ≠ seq.FAR →
      c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val : Rat)) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    let inc' := procInc inc (Entry.received x m :: rs)
    ProcOut mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      at_ c c' init inc x m (rs.map (reactCall (slotRecordId at_ c))) inc' none ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  intro x rs inc'
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, sameSettings, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept)
      hfin (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun h _ => hce_back h) hbytes hdata none (fun _ _ hs => nomatch hs)
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes sameUna
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    rs.map (reactCall (slotRecordId at_ c))
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer hrtimer_armed
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rw [hest]; intro h0; cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) (rs.map (reactCall (slotRecordId at_ c))) rs
    (fun e he => Or.inl (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) :=
    procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (reactCall (slotRecordId at_ c)) := by simp [l']
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have haor : Fld.ack_owed_read.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_owed_read (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> decide))
      (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
  have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := none) (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes oldSynAcked rfl (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ ⟨a, b, g, _⟩ => hquietc ⟨a, b, g⟩) hrecKept (Or.inl hsentKept)
      (decide (eceCut c sg)) hlatch
  have hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := none) (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ _ ⟨a, b, g, _⟩ => hquietc ⟨a, b, g⟩) ⟨sameUna, sameMax⟩ (by rw [t_agr])
      (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := t_est
  have hecn : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) oldSynAcked rfl rfl rfl hestL1
      hrb.ecn_off_quiet (fun _ first => hquietc ⟨first.1, first.2.1, first.2.2.1⟩)
      hrb.ecn_may_mark hrecKept (hrec.2.1.cwnd_le_largest hft).1
  have howed : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl
      (fun e he => quietReact_react (quietReaction_quiet c c' _ _ e he))
  have halive : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    est_proc_alive_sync (l' := l') (x := x) (m := m) (es := rs) hR hRows hslot hcs_nm hmatch0
      hrec.2.1 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes rfl rfl rfl
      (fun e he => quietReact_react (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    (hsettle := fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ _ h => hquietc ⟨h.1, h.2.1, h.2.2.1⟩)
      rw [hka, act] at cleared
      cases cleared) (contained := hrec.1.rto_est_sync)
    (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce (fun h _ => hce_back h)
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
    (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept) (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
    hrun hrb.old_deadlines (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
    (quietReaction_time c c' c.now.val (decide (eceCut c sg))) hstep (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]) hclk hnow'
    (fun u hu => by
      obtain rfl := hu hurg
      have hcubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          l' (slotRecordId at_ c') c' inc' := by
          obtain ⟨epochView, _, _, _, _, _, _⟩ :=
            TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
              timerWf.early_runs recvRoom recvLe (by omega)
              hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
          simp only [ackView, Prod.mk.injEq] at epochView
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_quiet (u := none)
            env hmatch0 (Or.inl hest) oldSynAcked hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo epochView.2.2.2.2.1
            epochView.2.2.2.2.2.1 sameSettings sameIss sameUna t_est
      have hsc : Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws)
          l' (slotRecordId at_ c') c' inc' := by
        obtain ⟨scView, _, _, _, _, _, _⟩ :=
          TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
            timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
        simp only [ackView, Prod.mk.injEq] at scView
        obtain ⟨-, -, -, -, -, -, hcutE, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row
          (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs
          recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest)
          (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
          hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
        have hestL : established inc.agreed inc.proto = true := by
          unfold established
          rw [env.peer_syn, (hmatch0.snd_sync hft
            (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1, decide_eq_true oldSynAcked]
          rfl
        show StreamClosed deviceMtu (network inc.pair) inc.agreed (entries (procInc inc _).log)
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
        exact TcpLayerTopStreamClosedRxCut.sc_same_ack_quiet (t1 := x.t) env hmatch0 hft
          (by rw [hest]; intro h0; cases h0) (by rw [hest]; intro h0; cases h0) hestL oldSynAcked
          (hrec.2.1.cwnd_le_largest hft).1 hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
          scView.2.2.2.2.1 hrecKept (fun _ ht _ hl hg => hquietc ⟨ht, hl, hg⟩)
          (fun hc => (hcutE hc).2.1) none
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  obtain rfl := hu hurg
  exact ⟨hout, hcont hrb.w_rtt_contained⟩

/-- **Discharged third-duplicate-ACK `ProcOut` + `ContainsEstimate` producer** for any
`net : Network` from `RowRecords`: unconditionally discharges `ReactionStep`
(`go_slice_third_duplicate_step`), `newreno`, `limited_sync`, `smss_le_smssCap`,
`alive_sync`, `ecn_off_quiet`, `old_ack_deadlines`, `w_rtt_contained`, `karn_sync`,
`ack_allowance_sync`, `owed_sync`, and `retrans_timer_ge_lastSend`, leaving only
`hbudget`, `hretrans`, and `hrtimer_armed`. -/
theorem est_same_ack_third_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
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
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hurg : arv.segment.header.flags.urg = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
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
    -- Remaining third-duplicate-ACK sub-obligations:
    (hbudget :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      c'.send_cold.ep_seg_budget.val ≤
        max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    (hretrans :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      let rs := lossSuffix c c' c.now.val (ecnOn c)
      Fld.retrans_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
        (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs)))
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)).val : Rat)) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
    let rs := lossSuffix c c' c.now.val (ecnOn c)
    let inc' := procInc inc (Entry.received x m :: rs)
    ProcOut mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      at_ c c' init inc x m (rs.map (reactCall (slotRecordId at_ c))) inc' none ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  intro x rs inc'
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept)
      hfin (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun h _ => hce_back h) hbytes hdata none (fun _ _ hs => nomatch hs)
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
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
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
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
      net (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) oldSynAcked hrfin
      timerWf.early_runs hgo hseg rfl (Or.inl hverd) hack hsyn hfin0 hak hthird.1 hthird.2.1
      hthird.2.2 htime (ecnOn c) optUrg hnewreno hlimited (hsmssCap q0)
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes sameUna
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    rs.map (reactCall (slotRecordId at_ c))
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer (fun _ => hrtimer_armed)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rw [hest]; intro h0; cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hkept := react_kept (deviceMtu := deviceMtu) (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) (rs.map (reactCall (slotRecordId at_ c))) rs
    (fun e he => Or.inl (lossSuffix_quiet c c' c.now.val (ecnOn c) e he))
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) :=
    procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (reactCall (slotRecordId at_ c)) := by simp [l']
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have haor : Fld.ack_owed_read.holds deviceMtu (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_owed_read (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> decide))
      (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
  have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (u := none) (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin0 (Or.inl hverd) hbytes oldSynAcked rfl hak hthird (ecnOn c)
      hbudget
  have hkarn : Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    show Fld.karn_sync.holds _ _ _ _ _ _ (procInc inc (Entry.received x m :: lossSuffix c c' c.now.val (ecnOn c)))
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := none) (reduced := ecnOn c)
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
      (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin0 (Or.inl hverd) hbytes hak oldSynAcked
      hthird.1 hthird.2.1 hthird.2.2
  have hecn : Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_loss (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hak oldSynAcked rfl rfl rfl t_est
      hrb.ecn_off_quiet (Or.inl ⟨hthird.1, hthird.2.1, hthird.2.2, oldSynAcked,
        (by rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hseg.flags]; exact hfin0)]; rfl)⟩)
  have howed : Fld.owed_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl (fun e he => quietReact_react (lossSuffix_quiet c c' _ _ e he))
  have halive : Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    est_proc_alive_sync (l' := l') (x := x) (m := m) (es := rs) hR hRows hslot hcs_nm hmatch0
      hrec.2.1 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes rfl rfl rfl
      (fun e he => quietReact_react (lossSuffix_quiet c c' c.now.val (ecnOn c) e he))
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun _ _ h => by
      rw [sameUna]
      exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c' _ _ h)
    (hsettle := fun _ _ _ => ⟨Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
      by show Entry.lossDetected _ _ ∈ TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)
         simp [TcpLayerTopDataGeneralGoReact.lossSuffix], Or.inr ⟨_, _, rfl⟩⟩) (contained := hrec.1.rto_est_sync)
    (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce (fun h _ => hce_back h)
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
    (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes deviceMtu key) hnoKept) (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
    hrun hrb.old_deadlines (lossSuffix_quiet c c' c.now.val (ecnOn c))
    (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val (ecnOn c)) e he).2)
    hstep (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]) hclk hnow'
    (fun u hu => by
      obtain rfl := hu hurg
      have hcubic : Fld.cubic_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
          l' (slotRecordId at_ c') c' inc' := by
          have fast := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
            (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs
            recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin0
            (Or.inl hverd) hbytes hak oldSynAcked hthird).1
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_loss (x := x)
            env hmatch0 (Or.inl hest) oldSynAcked hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.2.1 fast
      have hsc : Fld.stream_closed.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
        show StreamClosed deviceMtu (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: rs)).log)
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
        have hne : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
        by_cases hcut : eceCut c sg
        · exact TcpLayerTopStreamClosedRxCut.sc_same_ack_cut env hmatch0 hft hne hestL hseg
            (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.1 hcut none
        · exact TcpLayerTopStreamClosedRx.sc_rx_lossSuffix hmatch0 hft hne rfl none
            (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg oldSynAcked
              hcut rfl _)
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  obtain rfl := hu hurg
  exact ⟨hout, hcont hrb.w_rtt_contained⟩

end EstablishedProcOut

section Producers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Residual inputs for `DataQuietGoInputs` over plain `TcpTopRel`:
`open_go_ack_lift`, `open_go_rtt_bundle` (`sampOf`, `rttOf`, timestamp witness,
`ReceiveRttWitness`, `w_rtt_native`), and `open_go_settled_of_not_finWait1` are
already discharged and supplied to the caller. -/
def DataQuietGoInputsResidual (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (ce = true → arv.ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    rxVerd c arv.segment ≠ .rejectSendAck →
    rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack →
    c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c') →
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (q : List UInt32) (optUrg : Option Nat)
      (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ReceiveQueueOk inc.agreed inc.proto x ∧
      (c.state = .FinWait1 → c.send.una = c.send.iss →
        crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) ∧
      (∀ n, optUrg = some n →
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
          ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) net inc.agreed (entries inc.log)
        x m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep deviceMtu config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      (optUrg = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c.reports c'.reports n) ∧
      ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ c' inc' ∧
      TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)

/-- Drop-in adapter discharging `DataQuietGoInputs` from `DataQuietGoInputsResidual` via
`open_go_ack_lift`, `open_rtt_inputs`, and `open_go_settled_of_not_finWait1`. -/
theorem dataQuietGoInputs_of_inputsResidual (res : (DataQuietGoInputsResidual cookieKey deviceMtu)) :
    (DataQuietGoInputs cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hclk howed hstart
    hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, _, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  obtain ⟨q, optUrg, optCong, emitCwndRed, rs, hrq, hsettled_fw1, hurg_ok, hurg_new, hreact,
    hrs, hstep, hrow_rest⟩ :=
    res hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hseg
      hdisc hce hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hlift
      hlo hhi htv hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  refine ⟨q, sampOf c sg.stamps ack tv, rttOf c sg.stamps ack tv, optUrg, optCong, emitCwndRed, rs,
    fun ack' tv' hl ht => by
      obtain rfl : ack' = ack := TcpLayerArrive.ok_inj (hl.symm.trans hlift)
      obtain rfl : tv' = tv := TcpLayerArrive.ok_inj (ht.symm.trans htv)
      rfl,
    hrq, fun sample hs => hsamp bts (arv.ce && ecnOn c) q sample hs, ?_,
    hurg_ok, hurg_new, hreact, hrs, hstep, hrow_rest⟩
  intro hu
  by_cases hfw1 : c.state = .FinWait1
  · exact hsettled_fw1 hfw1 hu
  · exact open_go_settled_of_not_finWait1 hRows hslot hst hfw1 hu

end Producers

#print axioms est_same_ack_procOut_react
#print axioms est_same_ack_quiet_procOut
#print axioms est_same_ack_third_procOut
#print axioms dataQuietGoInputs_of_inputsResidual
end TcpLayerTopDataArriveQuietInputs
