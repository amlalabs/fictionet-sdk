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
import TcpLayer.Lemmas.Timers.ProbeOwedLate
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PublicTake
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PeerFinDueTickPlus
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.Open.DueClose.OpenAfterClosingTickLookup
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Due.PeerFinKeptArm
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.PreludeStep
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.DataQuietEstLive
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.CloseDueCompose.ArriveOpenSyncTotalEstData
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Predicted.Step.SynAckedOfRows
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Take.Predicted
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.OpenGo.Retry.Go
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveNonProcessStepRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ClassifyGeneralPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRtoOk (TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusArrive
open TcpLayerTopRowsInvPlusProc TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx TcpLayerTopDataRfcReact
open TcpLayerTopDataArrivePrep TcpLayerTopDataArriveRfcCore TcpLayerTopDataArriveRst
open TcpLayerTopDataArriveQuiet (effNow_route_eq fin_bit_u8_false_of_nat flags_fin_false_of_u8
  arrive_open_with_open_data_reduce_and_total)
open TcpLayerTopDataArriveQuietInputs (DataQuietGoPlusStep sackUsed_ce_back recordsInv_of_now_bump
  tcpTopInvPlus_of_obsEq tcpTopInvPlus_clock_step)
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (arrive_ready_of_take decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (take_general_open_after_kept_tick_row)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoPlusStep)
open TcpLayerTopCloseArriveDuePlus (peerFin_due_tick_plus IsCloseOrOpenState)
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeConnOps TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeListenSynTrace
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopCloseArriveTwListener (listener_dispatch ends_pair OfferTimestampsRead)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveOpenData

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Unified open-data arrival step carrying `RecordsStep` across all three classifier outcomes
(`reset`, `nonProc`, and `ackStage/.Go`), for both `hasFin = false` and `hasFin = true`,
and both quiet and post-kept-tick hosts.** -/
theorem openData_classified_step_records
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now1 : U64) (b : Bl)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {sy : Syns}
    {at_ : Usize} {row0 final : conn.Conn Bf Rn} {hasFin : Bool}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hRec : RecordsInv deviceMtu laws s cs)
    (hslot : SlotSome mem s at_ row0)
    (hopen : IsOpenDataState row0.state)
    (hclk_s : s.clock = now1)
    (hnow_row : row0.now = now1)
    (hrto_far : now1 = seq.FAR → row0.timers.retransmit = seq.FAR)
    (hb : b = .Upward (.Transport proto dg))
    (ha : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hn : network_of src dst = ok (some net))
    (hd : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hdp_eq : row0.ends.local_port = decoded.fields.destination_port)
    (hsp_eq : row0.ends.remote_port = decoded.fields.source_port)
    (hnet_m : NetMatches row0.ends.network net)
    (hfin_match : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hrun : arrive.Conn.arrive_open_general_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes (runSack row0 decoded sg (TcpEffect.ceOf dg.traffic_class))
      (runSackLen row0 decoded sg (TcpEffect.ceOf dg.traffic_class))
      (if sackUsed row0 decoded sg (TcpEffect.ceOf dg.traffic_class) then TcpEffect.ceOf dg.traffic_class else false) =
        ok (arrive.Reply.None, final))
    (quietGo : (DataQuietGoPlusStep cookieKey deviceMtu))
    (peerFinGo : (PeerFinGoPlusStep cookieKey deviceMtu))
    (goRecords : (OpenGoRowRecords cookieKey deviceMtu)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ (rows_final : Rw) (es : List (CallsEv Msg)),
      let s' : Tcp M Bf Rn Rw Ow := { s with
        rows := rows_final
        reports_owed := final.reports.pending || s.reports_owed }
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final at_ = ok (some (TcpEffect.waitedRow final)) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      (final.state = .Closed ∨ (final.state ≠ .Closed ∧ final.state ≠ .Listen)) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
      r.At now1.val es ∧
      OnTime r l es now1.val now1.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
  intro r
  have h4t0 : HasFourTuple row0.state := open_data_has_four_tuple hopen
  have hne0 := open_data_state_ne hopen
  have hL : r.clock l now1 = now1.val := by
    unfold r Machines.Rfc.clock
    rw [← hrel.clock_inv.clock_eq, hclk_s]; clock_max
  have hnow0 : row0.now.val = r.clock l now1 := by rw [hL, hnow_row]
  have hwf0 := slotWf_of_rowsInv hRows hslot
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf at_ row0 hslot).connected h4t0).matched
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hrec0 : LiveRecords deviceMtu (runsLaw laws) row0 inc := (hRec.records at_ row0 hslot).live hlast
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    (config.receive_bytes (slotRecordId at_ row0)) key hrec0.records.2.1 h4t0
  have hst6 := open_data_state6 (st := row0.state) hopen
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hlast hmatch hco)
    (Nat.lt_of_le_of_lt (hrel.clock_inv.row_now_le at_ row0 hslot) hrel.clock_inv.clock_lt_far)
    (TcpLayerTopTimersWaits.probe_owed_late_of_slot hrel.clock_inv hR hRows hDue hslot hst6 hlast hmatch
      (by rw [hclk_s, hnow_row]))
  have hnet_m_sym : NetMatches net row0.ends.network := by
    cases h1 : net <;> cases h2 : row0.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [ha] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hn] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row0.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg', hseg', -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  rw [hseg] at hseg'; obtain rfl := ok_inj hseg'
  have hbytes : sg.at.val + sg.text.val ≤ bytes.length := by omega
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨hunicast, hdis_f⟩
  have hce' : (if sackUsed row0 decoded sg (TcpEffect.ceOf dg.traffic_class) = true then TcpEffect.ceOf dg.traffic_class
      else false) = true →
      arv.ce = true := by
    intro hc; change TcpEffect.ceOf dg.traffic_class = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have hce_back' : arv.ce = true → row0.agreed.ecn = .On →
      (if sackUsed row0 decoded sg (TcpEffect.ceOf dg.traffic_class) = true then TcpEffect.ceOf dg.traffic_class else
          false) = true :=
    fun hc hecn => sackUsed_ce_back row0 decoded sg (TcpEffect.ceOf dg.traffic_class) hc hecn
  -- Prepare row-table update on `s.rows` at slot `at_` with `final`.
  obtain ⟨_, back, erow, emut⟩ := laws.rows.1 s.rows at_
  have hread0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row0) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  rw [hread0] at erow; obtain rfl := ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows at_ row0 back emut (TcpEffect.waitedRow final)
  let rows_final : Rw := back (some (TcpEffect.waitedRow final))
  have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hj => by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some (TcpEffect.waitedRow final))) j = _
    rw [eread]; simp [hj]
  have hat' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final at_ = ok (some (TcpEffect.waitedRow final)) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some (TcpEffect.waitedRow final))) at_ = _
    rw [eread]; simp
  let s' : Tcp M Bf Rn Rw Ow := { s with
    rows := rows_final
    reports_owed := final.reports.pending || s.reports_owed }
  have hrep_s' : s'.reports_owed = (s.reports_owed || row0.reports.pending || final.reports.pending) := by
    change (final.reports.pending || s.reports_owed) =
      (s.reports_owed || row0.reports.pending || final.reports.pending)
    cases hp : row0.reports.pending with
    | false => cases final.reports.pending <;> cases s.reports_owed <;> rfl
    | true =>
      cases hro : s.reports_owed with
      | true => cases final.reports.pending <;> rfl
      | false =>
        have := hrel.host_queue.reports_owed_sound hro at_ row0 hslot
        rw [hp] at this; cases this
  have hclk_s' : s'.clock.val = max (Machines.callTime now1) s.clock.val := by
    rw [hclk_s]; exact (TcpLayerStepClock.max_callTime_self _).symm
  have hrow0_far : row0.now.val < seq.FAR.val :=
    Nat.lt_of_le_of_lt (hrel.clock_inv.row_now_le at_ row0 hslot) hrel.clock_inv.clock_lt_far
  have outcome := classify_general_plus (config.receive_bytes (slotRecordId at_ row0)) key (netSwap (TcpSegmentRfc.netOf net))
    (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val) arv hsr
    (congrArg UScalar.val hnow_row).symm hrecv hdisc hrun hrow0_far
  cases outcome with
  | reset _ hrecvR hseq hrst =>
    have hrst' : (Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := aogw_rst mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 sg bytes _ _ _ _ final hrun hrst'
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hne0.2.2.2.1 (TcpLayerReset.closeReport_aborted hne0.2.2.2.1 hne0.2.1)
      env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := ok_inj hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = rxRcvNxt row0 := hseq
      rw [hsr.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq] at e; exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      obtain ⟨p0, hp0, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp0; obtain rfl := ok_inj hp0
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    have idle : TcpEffect.waitedRow final = final := TcpEffect.waitedRow_idle (by subst hc'; rfl)
      (TcpEffect.finUnsent_none final (by subst hc'; rfl))
    have at_final := hat'
    rw [idle] at at_final
    subst hc'
    let xR : Rx := openRx row0 now1.val (tcpOcts bytes.val) arv .reset false rs.queued none
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb]; exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true) (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow_row] at hchallenge
    have hwf := hRows.slot_wf at_ row0 hslot
    have hnr0 : row0.reset = conn.Reset.None := hRows.live_no_reset at_ row0 hslot hne0.1
    obtain ⟨hRel', hAt', hOT', hStep'⟩ := arrive_reset_step_records (x := xR) (m := m) (s' := s')
      (now := now1) (b := b) hrel hR hRows hNB hDue hslot (.of_open hopen) hcs_eq hmatch rfl hL.symm hb_read
      ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, openRx]))
      ⟨hnd, rfl, (mem_held_tcbs_iff hR hRows inc.pair).mpr ⟨at_, row0, hslot, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      hclk_s' rfl rfl rfl rfl rfl rfl rfl rfl rfl ecount hother' at_final
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr0]; rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.recv_ring (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change row0.now.val ≤ s.clock.val; rw [hnow_row, hclk_s])
      ⟨rfl, rfl, rfl, rfl⟩ (fun _ read => by rw [env.rcv] at read; cases read; rfl)
    rw [hL] at hRel' hAt' hOT' hStep'
    exact ⟨rows_final, _, ecount, hat', hother', Or.inl rfl, hRel', hAt', hOT', hStep'⟩
  | nonProc act throttled _ hact hrecvN hrowN hece_eq hchal_sync hreply hthrottle hinv_at =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
        final = owing row0 ak ow ch ece cm invAt := ⟨_, _, _, _, _, _, hrowN.eq⟩
    let xN : Rx := openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv act false rs.queued none throttled
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb]; exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act false rs.queued throttled
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hcnt_bound
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced _ _ inc.proto _ = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced hmatch.invalid_ack_sync h4t0 hrow0_far
          (config.receive_bytes (slotRecordId at_ row0)) key rfl]
        exact hp)
      (fun ht => (hthrottle ht).2)
    rw [hnow_row] at hchallenge
    have hon_of : row0.agreed.stamps = conn.Stamps.On → rxTsOn row0 = true := by
      intro hst; show (match row0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hts' : row0.agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat row0.ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat row0.last_ack_sent.val ∧
          tc.lastRecordMs = row0.recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs < row0.now.val - row0.recv_cold.ts_recent_at.val) ∧
          row0.last_ack_sent.val ≤ row0.recv.next.val ∧
          row0.recv.edge.val - row0.last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := tsState_snoc_open_stay inc.agreed inc.proto row0 (owing row0 ak ow ch ece cm invAt) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl
        (Nat.le_refl _) (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hne0.2.2.2.2)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : row0.agreed.ecn = .On ∨ row0.state = .SynSent →
        (eceOn (inc.proto ++ [.received xN]) = true ↔ ece = true) := by
      intro on
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, openRxWithThrottle, openRx, Bool.false_eq_true, ↓reduceIte,
        show (act == .process) = false by simpa using hne, Bool.and_false]
      rw [show ece = row0.ecn.ece_owed from hece_eq]
      exact (hmatch.ecn_sync h4t0).2.2.2.1 on
    obtain ⟨hRel', hAt', hOT', hStep'⟩ := arrive_nonProcess_step_records (x := xN) (m := m) (s' := s')
      (now := now1) (b := b) hrel hR hRows hNB hDue hslot (.of_open hopen) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL.symm (congrArg UScalar.val hnow_row).symm hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, openRxWithThrottle, openRx]))
      ⟨hnd, rfl, (mem_held_tcbs_iff hR hRows inc.pair).mpr ⟨at_, row0, hslot, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      hclk_s' rfl rfl rfl rfl rfl hrep_s' rfl rfl rfl ecount hother' hat'
      hece_eq hrowN.challenge_le hchal_sync
      (by change row0.now.val = s.clock.val; rw [hnow_row, hclk_s])
      hrowN.deferred hrowN.cold hrowN.owes_mono hrowN.ack_mono
      (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece' hrowN.limited hrowN.iw
      (TcpLayerTopInv.invalidAckSync_snoc_received_proto hmatch.invalid_ack_sync h4t0 hrow0_far
        (congrArg UScalar.val hnow_row).symm hinv_at)
    rw [hL] at hAt' hOT'
    exact ⟨rows_final, _, ecount, hat', hother', Or.inr ⟨hne0.1, hne0.2.2.1⟩, hRel', hAt', hOT', hStep'⟩
  | ackStage hverd hflags hact hstep hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) hopen hwf0 (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    have hclk_eq' : s'.clock.val = r.clock l now1 := by rw [hL]; exact congrArg UScalar.val hclk_s
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :
        ∃ ceHon q samp rest inc' urg,
          ProcOut mem laws config key cookieKey deviceMtu s' cs l (r.clock l now1) at_ row0 final init inc
            (openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m rest inc' urg := by
      cases hasFin with
      | false =>
        have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
          rw [hseg_fl]; exact fin_bit_u8_false_of_nat decoded.fields.flags hfin_match.symm
        have hfin_arv : arv.segment.header.flags.fin = false := by
          change segSpec.header.flags.fin = false; rw [hfl]; exact flags_fin_false_of_u8 sg.flags hfin_u8
        exact quietGo (m := m) hrel hR hRows hNB hDue hslot hopen hcs_eq hmatch hrec0 env hnow0
          hrecv hdec hseg rfl rfl hrep hdisc hce' hce_back' hnet_pair hloc_a.symm hloc_port hrem_port
          rfl hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd (by rw [hnow_row]; exact hact) hgo hrun
          (TcpLayerTopDataArriveQuietInputs.runSack_arg_of_take _ _ hdec hseg hflags.2.2)
          hclk_eq' rfl rfl rfl rfl rfl hrep_s' rfl rfl rfl ecount hother' hat'
      | true =>
        have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
          rw [hseg_fl]; exact fin_bit_u8_of_nat decoded.fields.flags hfin_match.symm
        have hfin_arv : arv.segment.header.flags.fin = true := by
          change segSpec.header.flags.fin = true; rw [hfl]; exact flags_fin_of_u8 sg.flags hfin_u8
        exact peerFinGo (m := m) hrel hR hRows hNB hDue hslot hopen hcs_eq hmatch hrec0 env hco hnow0
          hrecv hdec hseg rfl rfl hrep hdisc hnc hnet_pair hloc_a.symm hloc_port hrem_port
          (by simp [arv, dgArrival])
          hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd (by rw [hnow_row]; exact hact) hgo hrun
          hclk_eq' rfl rfl rfl rfl rfl hrep_s' rfl rfl rfl ecount hother' hat'
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp).input m)) := by
      rw [hb]; exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hrec_go : RowRecords deviceMtu (runsLaw laws) row0 inc →
        RowRecords deviceMtu (runsLaw laws) final inc' ∧ OrphanDeadlineStep row0 final inc inc' :=
      fun oldRec => goRecords (net := netSwap (TcpSegmentRfc.netOf net)) (netR := net)
        (decoded := decoded) hrel hR hRows hNB hDue hslot (.of_open hopen) hcs_eq hmatch
        ⟨oldRec, hrec0.retry⟩
        (fun hn _ => hrto_far (hnow_row.symm.trans hn)) env hgo hrun
        hsr hflags hverd (by rw [hnow_row]; exact hact) hbytes hrep
        (TcpLayerTopCloseArriveClosingGo.runSack_arg row0 decoded sg (TcpEffect.ceOf dg.traffic_class) (by
          have h1 := TcpLayerArrive.has_ack sg.flags
          rw [TcpLayerHas.has_eq] at h1
          exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hsr.flags]; exact hflags.2.2))) hout
    obtain ⟨hRel', hAt', hOT', hStep'⟩ := TcpLayerTopRowsInvPlusProc.arrive_process_step_records_of_out
      (hss := Or.inl hne0.2.2.2.2) (handoffIssued := Or.inl hne0.2.2.2.1) hrel hR hRows hNB hDue
      hslot h4t0 hcs_eq hmatch hb_read hout hclk_s' rfl rfl rfl rfl rfl hrep_s'
      rfl rfl rfl ecount hother' hat' hrec_go
      (TcpLayerTopOpenGoRetry.open_go_retry hRows hslot h4t0 hmatch hrec0.records env hgo hrun hsr hflags
        hverd (by rw [hnow_row]; exact hact) hbytes hout)
    rw [hL] at hAt' hOT'
    exact ⟨rows_final, _, ecount, hat', hother', Or.inr ⟨hout.not_closed, hout.not_listen⟩,
      hRel', hAt', hOT', hStep'⟩

#print axioms openData_classified_step_records

end TcpLayerTopRowsInvPlusArriveOpenData
