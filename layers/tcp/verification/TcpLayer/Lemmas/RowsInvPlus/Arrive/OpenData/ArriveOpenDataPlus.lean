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
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Close.ClosingTickClosesIff
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.DuePlus.LastRecordsCloseOpenRtoBackoff
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PeerFinDueTickPlus
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Open.DueClose.OpenAfterClosingTickLookup
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Due.PeerFinKeptArm
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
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
import TcpLayer.Lemmas.Data.Take.Fast
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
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
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveNonProcessStepRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ClassifyGeneralPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.RecordsPreservedArriveOfLeaves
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
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.Flow.WithFlowsPlus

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
open TcpLayerTopCloseArriveUntaken (takes_arrive_of_take_with_ce decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue ClosingTickCloses idle_close_control_guard)
open TcpLayerTopCloseArriveOpenDueClose (open_due_controlOnly open_after_closing_tick_lookup open_tick_closes)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked take_general_open_ticked_closed fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (take_general_open_after_kept_tick_row
  take_general_open_after_kept_tick_closed)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoPlusStep)
open TcpLayerTopCloseArriveDuePlus (TickDeferredPlusReceipt peerFin_due_tick_plus IsCloseOrOpenState)
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeConnOps TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeListenSynTrace
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopCloseArriveTwListener (listener_dispatch ends_pair listener_row_reads OfferTimestampsRead)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveOpenData

section UnifiedOpenStep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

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
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hRec : RecordsInv laws s cs)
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
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hdp_eq : row0.ends.local_port = decoded.fields.destination_port)
    (hsp_eq : row0.ends.remote_port = decoded.fields.source_port)
    (hnet_m : NetMatches row0.ends.network net)
    (hfin_match : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hrun : arrive.Conn.arrive_open_general_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes (runSack row0 decoded sg (dgCeBit dg))
      (runSackLen row0 decoded sg (dgCeBit dg))
      (if sackUsed row0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
        ok (arrive.Reply.None, final))
    (quietGo : DataQuietGoPlusStep)
    (peerFinGo : PeerFinGoPlusStep)
    (goRecords : OpenGoRowRecords) :
    let r := tcpHostForm config.receive_bytes key
    ∃ (rows_final : Rw) (es : List (CallsEv Msg)),
      let s' : Tcp M Bf Rn Rw Ow := { s with
        rows := rows_final
        reports_owed := final.reports.pending || s.reports_owed }
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final at_ = ok (some final) ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
      (final.state = .Closed ∨ (final.state ≠ .Closed ∧ final.state ≠ .Listen)) ∧
      TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      r.At now1.val es ∧
      OnTime r l es now1.val now1.val ∧
      RecordsStep mem laws config key s cs s' (l ++ es) := by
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
  have hrec0 : RowRecords (runsLaw laws) row0 inc := (hRec at_ row0 hslot).last inc hlast
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    config.receive_bytes key hrec0.2.1 h4t0
  have hst6 := open_data_state6 (st := row0.state) hopen
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hlast hmatch hco)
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
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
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
  have hce' : (if sackUsed row0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have hce_back' : arv.ce = true → row0.agreed.ecn = .On →
      (if sackUsed row0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true :=
    fun hc hecn => sackUsed_ce_back row0 decoded sg (dgCeBit dg) hc hecn
  -- Prepare row-table update on `s.rows` at slot `at_` with `final`.
  obtain ⟨_, back, erow, emut⟩ := laws.rows.1 s.rows at_
  have hread0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row0) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  rw [hread0] at erow; obtain rfl := ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows at_ row0 back emut final
  let rows_final : Rw := back (some final)
  have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hj => by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some final)) j = _
    rw [eread]; simp [hj]
  have hat' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final at_ = ok (some final) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some final)) at_ = _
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
  have outcome := classify_general_plus config.receive_bytes key (netSwap (TcpSegmentRfc.netOf net))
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
      row0 sg.seq hne0.2.2.2.1 env.next_lim env.wnd_le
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
    subst hc'
    let xR : Rx := openRx row0 now1.val (tcpOcts bytes.val) arv .reset false rs.queued none
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb]; exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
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
      hclk_s' rfl rfl rfl rfl rfl rfl rfl rfl rfl ecount hother' hat'
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr0]; rfl)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hwf.challenge_le rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.recv_ring) (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change row0.now.val ≤ s.clock.val; rw [hnow_row, hclk_s])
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
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hcnt_bound
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced _ _ inc.proto _ = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced hmatch.invalid_ack_sync h4t0 hrow0_far
          config.receive_bytes key rfl]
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
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔ ece = true := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, openRxWithThrottle, openRx, Bool.false_eq_true, ↓reduceIte,
        show (act == .process) = false by simpa using hne, Bool.and_false]
      rw [show ece = row0.ecn.ece_owed from hece_eq]
      exact (hmatch.ecn_sync h4t0).2.2.2.1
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
      (by change row0.now.val ≤ s.clock.val; rw [hnow_row, hclk_s])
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
          ProcOut mem laws config key s' cs l (r.clock l now1) at_ row0 final init inc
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
    have hrec_go : RowRecords (runsLaw laws) row0 inc →
        RowRecords (runsLaw laws) final inc' ∧ OrphanDeadlineStep row0 final inc inc' :=
      fun oldRec => goRecords (net := netSwap (TcpSegmentRfc.netOf net)) (netR := net)
        (decoded := decoded) hrel hR hRows hNB hDue hslot (.of_open hopen) hcs_eq hmatch oldRec
        (fun hn _ => hrto_far (hnow_row.symm.trans hn)) env hgo hrun
        hsr hflags hverd (by rw [hnow_row]; exact hact) hbytes hrep
        (TcpLayerTopCloseArriveClosingGo.runSack_arg row0 decoded sg (dgCeBit dg) (by
          have h1 := TcpLayerArrive.has_ack sg.flags
          rw [TcpLayerHas.has_eq] at h1
          exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hsr.flags]; exact hflags.2.2))) hout
    obtain ⟨hRel', hAt', hOT', hStep'⟩ := TcpLayerTopRowsInvPlusProc.arrive_process_step_records_of_out
      (hss := Or.inl hne0.2.2.2.2) hrel hR hRows hNB hDue
      hslot h4t0 hcs_eq hmatch hb_read hout hclk_s' rfl rfl rfl rfl rfl hrep_s'
      rfl rfl rfl ecount hother' hat' hrec_go
    rw [hL] at hAt' hOT'
    exact ⟨rows_final, _, ecount, hat', hother', Or.inr ⟨hout.not_closed, hout.not_listen⟩,
      hRel', hAt', hOT', hStep'⟩

end UnifiedOpenStep

section ClosingTickSecondLookup

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Closed-port non-`<RST>` second-lookup arm with reset-ring room over `TcpTopInvPlus`. -/
theorem finish_open_due_closed_plus
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (syns : syns_of dg = ok sy)
    (keepsSyn : syn_ignored decoded.fields.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (resume : ∀ r next, Tcp.take_general mem after net bytes sy ce clock = ok (r, next) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := next.flows } next) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', sy', _, input, addresses', network', data', syns', _,
    inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  rw [syns] at syns'; obtain rfl := ok_inj syns'
  have localAddress : input.facts.broadcastDestination = false := broadcast.trans unicast
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨gseq, gack, gfl, _, _, gtxt, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireRst : wireSegment.header.flags.rst = false := by
    have nativeRst := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq, noRst] at nativeRst
    rw [header, ← gfl]; exact (ok_inj nativeRst).symm
  have hseg_data_len : seg.text.val = wireSegment.data.length := by
    rw [wire.2.2.2.2.2.2.1, gtxt, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]; simp only [tcpOcts, List.length_map, Slice.length]
  have hseg_txt_lt : seg.text.val < 4294967296 := by
    have longest := wire.2.1
    have bound : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
      cases net <;> exact Nat.le_of_ble_eq_true rfl
    simp only [tcpOcts, List.length_map] at longest
    rw [gtxt, Slice.len_val, Slice.length]; omega
  obtain ⟨ends, hends, hel, her, hen⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨rep, hrep, _, hrf_ack, hrf_noack⟩ :=
    TcpLayerDispatch.reset_for_spec seg wireSegment (by rw [header, gseq]) (by rw [header, gfl])
      hseg_data_len hseg_txt_lt
  have hrep_ne : rep ≠ .None := by
    cases ha : wireSegment.header.flags.ack with
    | true => rw [hrf_ack wireRst ha]; simp
    | false => obtain ⟨a, heq, -⟩ := hrf_noack wireRst ha; rw [heq]; simp
  obtain ⟨s2, howe, hs2_rows, hs2_key, hs2_turn, _, _, hs2_rep, hs2_adv, hs2_dm, hs2_da, hs2_st,
    hs2_cap, _, hs2_some⟩ :=
    owe_with_ts_spec laws after prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends rep 0#u8 none seg.stamps.isSome 0#u32
      (TcpLayerTakeGeneral.stampEcr seg)
  have hs2_clk : s2.clock = clock := (owe_with_ts_clock howe).trans clockAfter
  have hstepAfter : Tcp.step_clock mem after clock = ok (clock, after) :=
    TcpLayerStepClock.step_clock_at_clock mem clockAfter
  have howed_len_ne : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro heq; have h1 := congrArg UScalar.val heq; rw [Slice.len_val] at h1; omega
  have htake : Tcp.take_general mem after net bytes sy ce clock = ok (.Closed, s2) := by
    have hign_sg : syn_ignored seg.flags sy net = ok false := by rw [gfl]; exact keepsSyn
    exact TcpLayerTakeGeneral.of_run mem (.kept hstepAfter decode segment hign_sg
      (.closed unmatched ((owedLaw laws).as_ref _) howed_len_ne hends hrep howe))
  obtain ⟨sf, arrived, obs⟩ := resume .Closed s2 htake
  obtain ⟨hs2_len, hs2_old, item, hs2_new, hitem_ends, hitem_tos, hitem_hop, -, -, -, hitem_rep⟩ :=
    hs2_some hrep_ne
  let arr : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have hpair_eq : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, header]
  have hacc : arr.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [hpair_eq]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  obtain ⟨syns'', hsyns'', hign_rfc⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment (by rw [header, gfl])
  rw [syns] at hsyns''; obtain rfl := ok_inj hsyns''
  rw [gfl, keepsSyn] at hign_rfc
  have hdisc_false : discardsSyn arr.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arr]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj hign_rfc).symm
  have hitem_pair : endsToPair item.ends = arr.pair := by
    rw [hitem_ends, hpair_eq]; exact ends_pair network hends
  obtain ⟨r_seg, bs, hrep_ok, hmatch, hsp, hdp, hsq, hak, hfl_r, -, -⟩ :=
    build_owed_reset_seg arr (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [hpair_eq]; exact pairNet _ _) hitem_pair hitem_tos hitem_hop
  have hrst_ok : RstFormOk arr.seg r_seg :=
    rstFormOk_of_reset_for seg wireSegment rep item r_seg (by rw [header, gseq]) (by rw [header, gack])
      (by rw [header, gfl]) hseg_data_len hseg_txt_lt wireRst hrep
      (by cases rep <;> exact hitem_rep) hsp hdp hsq hak hfl_r
  have hno_match : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs0 →
      RowsInv mem laws config key after cs0 (l ++ events) →
      arr.pair ∉ (held cs0 (toHostLog (l ++ events))).tcbs ∧
      ∀ w ∈ (held cs0 (toHostLog (l ++ events))).listening, ¬ w.takes arr.pair := by
    intro cs0 hreads0 hrows0
    obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows after n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [unmatched] at hres; obtain rfl := ok_inj hres
    refine ⟨fun hmem => ?_, fun w hw htk => ?_⟩
    · obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1 ((matchesPeerConn_iff_endsToPair rj src dst net _ _ network).mpr ⟨hft, hpeq⟩)
    · obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads0 hrows0 w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2 ((matchesPeerListen_iff_takes rj src dst net _ _ network).mpr ⟨hlis, htk⟩)
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let ev : CallsEv Msg := .closedOwe t arr r_seg bs
  let he : HostEv Msg := .closed t arr (some (r_seg, bs))
  have hclosed_ok : ClosedOk arr.arrival (some r_seg) := by
    unfold ClosedOk discardsBroadcast
    rw [hdisc_false]
    simp only [HostForm.Arriving.arrival, arr, localAddress, wireRst, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨r_seg, rfl, hrst_ok⟩
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  obtain ⟨rel2, atTime, onTime, reads2, rows2, nb2, due2⟩ := step_host_reply_owe_with
    (s' := s2) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    (hs'_gen := TcpLayerGeneration.owe_with_ts_generation howe)
    clock clock ev he arr r_seg bs item prior.toRel effective
    rfl (fun _ _ hc => by simp [he] at hc) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ hc => by simp [ev] at hc)
    (fun cs1 reads1 rows1 => by
      obtain ⟨hnt, hnl⟩ := hno_match cs1 reads1 rows1
      exact ⟨inputLocal, hacc, hrep_ok, hnt, hnl, hclosed_ok⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [ev, arr, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    hs2_rows hs2_key hs2_turn hs2_rep hs2_adv hs2_dm hs2_da hs2_clk hs2_st hs2_cap hs2_len room
    hs2_old hs2_new hmatch reads0 rows0 nb0 due0
  have hplus2 : TcpTopInvPlus mem laws config key s2 (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads2, ⟨rows2, recordsInv_of_rows_eq rec0 hs2_rows⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.no_rtt_cleared, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Closed-port `<RST>` drop second-lookup arm over `TcpTopInvPlus`. -/
theorem finish_open_due_closed_rst_plus
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {owed : Ow}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (rstFlag : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (view : (owedLaw laws).view owed = (owedLaw laws).view after.owed)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    {sf : Tcp M Bf Rn Rw Ow}
    (arrived : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf))
    (obs : TcpObsEq mem { sf with flows := ({ after with owed := owed } : Tcp M Bf Rn Rw Ow).flows }
      { after with owed := owed }) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, gfl, _, _, _, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireRst : wireSegment.header.flags.rst = true := by
    have nativeRst := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq, rstFlag] at nativeRst
    rw [header, ← gfl]; exact (ok_inj nativeRst).symm
  let arr : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have hpair_eq : arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arr, header]
  have hacc : arr.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [hpair_eq]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  have hno_match : ∀ cs0,
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs0 →
      RowsInv mem laws config key after cs0 (l ++ events) →
      arr.pair ∉ (held cs0 (toHostLog (l ++ events))).tcbs ∧
      ∀ w ∈ (held cs0 (toHostLog (l ++ events))).listening, ¬ w.takes arr.pair := by
    intro cs0 hreads0 hrows0
    obtain ⟨n_cnt, hcnt, -⟩ := hrows0.count_ok
    obtain ⟨res, hres, -, hnone⟩ := find_for_spec laws.rows after n_cnt hcnt net
      decoded.fields.source_port decoded.fields.destination_port
    rw [unmatched] at hres; obtain rfl := ok_inj hres
    refine ⟨fun hmem => ?_, fun w hw htk => ?_⟩
    · obtain ⟨j, rj, hsj, hft, hpeq⟩ := (mem_held_tcbs_iff hreads0 hrows0 arr.pair).mp hmem
      rw [hpair_eq] at hpeq
      exact (hnone rfl j rj hsj).1 ((matchesPeerConn_iff_endsToPair rj src dst net _ _ network).mpr ⟨hft, hpeq⟩)
    · obtain ⟨j, rj, hsj, hlis, hweq⟩ := (mem_held_listening_iff hreads0 hrows0 w).mp hw
      rw [← hweq, hpair_eq] at htk
      exact (hnone rfl j rj hsj).2 ((matchesPeerListen_iff_takes rj src dst net _ _ network).mpr ⟨hlis, htk⟩)
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let he : HostEv Msg := .closed t arr none
  have hclosed_ok : ClosedOk arr.arrival none := by
    simp [ClosedOk, HostForm.Arriving.arrival, arr, wireRst]
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  obtain ⟨rel1, atTime, onTime, reads1, rows1, nb1, due1⟩ := step_host_non_conn_with_rec_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock he prior.toRel effective (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun cs1 reads1 rows1 => by
      obtain ⟨hnt, hnl⟩ := hno_match cs1 reads1 rows1
      exact ⟨inputLocal, hacc, trivial, hnt, hnl, hclosed_ok⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arr, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    reads0 rows0 nb0 due0
  obtain ⟨rel2, rows2, nb2, due2⟩ := tcpTopRel_of_owed_view_eq_with
    (s0 := { after with owed := owed }) (s := { after with clock := clock })
    view rfl rfl rfl rfl rfl rfl rfl rfl clockAfter rfl (fun _ => rfl) rel1 rows1 nb1 due1
  have hplus2 : TcpTopInvPlus mem laws config key { after with owed := owed } (log ++ [.host he])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec0⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.no_rtt_cleared, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Second-lookup listener ignored-segment arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_ignored_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧
      ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8)))
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, flags, _, _, _, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have accepted : arriving.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by simp [HostForm.Arriving.pair, arriving, header]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode; obtain rfl := ok_inj readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have ignores (offer : Bool) : ListenOk offer arriving.arrival .ignore true := by
    rcases ignore with reset | ⟨notReset, notAck, hdrop⟩
    · refine .inr (.inr (.inl ?_))
      change wireSegment.header.flags.rst = true
      rw [wireFlags, resetBit]; exact bne_iff_ne.mpr reset
    · refine .inr (.inr (.inr ?_))
      refine ⟨by change wireSegment.header.flags.rst = false; rw [wireFlags, resetBit, notReset]; rfl,
        by change wireSegment.header.flags.ack = false; rw [wireFlags, ackBit, notAck]; rfl, ?_⟩
      rcases hdrop with notSyn | hasFin
      · left; change wireSegment.header.flags.syn = false; rw [wireFlags, synBit, notSyn]; rfl
      · right; refine ⟨rfl, ?_⟩
        change wireSegment.header.flags.fin = true; rw [wireFlags, finBit]; exact bne_iff_ne.mpr hasFin
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨back, mutate, raw⟩ := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_ignore
    mem laws starting clocked after net bytes sy ce startNow clock decoded seg initial index row ends
    advance decode segment admitted find tick next readEnds slot listens wakeFar localTime ignore
  let final : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some { row with now := clock }),
                 reports_owed := row.reports.pending || after.reports_owed }
  obtain ⟨sf, arrived, obs⟩ := publicRun _ final raw
  have reportsKeep : (row.reports.pending || after.reports_owed) = after.reports_owed := by
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let he : HostEv Msg := .listen t (slotRecordId index row) arriving none
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_non_conn_with_rec_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock he prior.toRel effective (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun cs1 reads1 rows1 => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads1 rows1 slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)
      obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      exact ⟨inputLocal, accepted, trivial, awaits, routes, holds, ignores _⟩)
    (fun _ _ _ hc => by simp [he] at hc)
    (by simp [he, arriving, CallsEv.below, HostEv.below, hostBelowToCalls, tookBelow, answer, below])
    (by simp [he, CallsEv.above, HostEv.above, tookAbove, answer])
    (by simp [he, CallsEv.up, HostEv.up, ups, answer])
    (by simp [he, CallsEv.down, HostEv.down, downs, answer])
    reads0 rows0 nb0 due0
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate { row with now := clock }
  have hother : ∀ j, j ≠ index → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j := fun j hj => by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some { row with now := clock })) j = _
    rw [rowReads j, ite_eq_right hj]
  have hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows index =
      ok (some { row with now := clock }) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some { row with now := clock })) index = _
    rw [rowReads index, ite_eq_left rfl]
  obtain ⟨rel2, rows2, nb2, due2⟩ := replace_listen_row_now_with
    (s := after) (s_a := final) (s_b := { after with clock := clock })
    index clock row listens rfl rfl rfl rfl rfl reportsKeep rfl rfl rfl clockAfter rfl
    sameCount rfl hother hat slot baseRel reads1 rowsBase nbBase dueBase
  have rec2 : RecordsInv laws final cs0 :=
    recordsInv_step rec0 sameCount hother (fun _ _ => rfl) slot hat
      (fun _ => LastRecords.of_not_four (by change ¬ HasFourTuple row.state; rw [listens]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key final (log ++ [.host he])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.no_rtt_cleared, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Second-lookup listener non-reset ACK reset arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_reset_ack_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, ackField, flags, _, _, _, _, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  have accepted : arriving.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [pair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode; obtain rfl := ok_inj readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have wireRst : wireSegment.header.flags.rst = false := by rw [wireFlags, resetBit, noRst]; rfl
  have wireAck : wireSegment.header.flags.ack = true := by rw [wireFlags, ackBit]; exact bne_iff_ne.mpr ackSet
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot; exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
  obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro full; have lengths := congrArg UScalar.val full; rw [Slice.len_val] at lengths
    exact (Nat.ne_of_lt room) lengths
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_room_spec mem laws
    starting net bytes sy ce startNow clock decoded seg initial index clocked after row back ends
    present echo advance decode segment admitted stamps find tick next mutate readEnds true roomNe
  let ready : conn.Conn Bf Rn := { row with now := clock }
  have answered : arrive_row_with bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.Reset seg.ack, ready) := by
    rw [listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime]
    exact (listen_spec bR bM eR eM ready after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock).2.1 noRst (bne_iff_ne.mpr ackSet)
  have reportsKeep : (ready.reports.pending || after.reports_owed) = after.reports_owed := by
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some ready), reports_owed := ready.reports.pending || after.reports_owed }
  obtain ⟨final, enqueue, finalRows, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queued⟩ :=
    owe_with_ts_spec laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.Reset seg.ack) 0#u8 none present 0#u32 echo
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun state => absurd listens state.2⟩
  have run : Tcp.take_general mem starting net bytes sy ce startNow = ok (.Row index, final) :=
    (take.2 (fun full => roomNe full.1) (.Reset seg.ack) ready 0#u8 none answered marks).2 final
      (by intro impossible; cases impossible)
      (by unfold TcpLayerTopCloseSpec.resetTimestampValue
          rw [show ready.incarnation.state = .Listen from listens]
          exact enqueue)
  obtain ⟨sf, arrived, obs⟩ := publicRun _ _ run
  have finalClock : final.clock = clock := (owe_with_ts_clock enqueue).trans clockAfter
  obtain ⟨finalLen, finalOld, item, finalNew, itemEnds, itemTos, itemHop, _, _, _, itemReply⟩ :=
    queued (by intro impossible; cases impossible)
  have itemPair : endsToPair item.ends = arriving.pair := by
    rw [itemEnds, pair]; exact ends_pair network readEnds
  obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, _, replyFlags, _, _⟩ :=
    build_owed_reset_seg arriving (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [pair]; exact pairNet _ _) itemPair itemTos itemHop
  have resetForm : RstFormOk arriving.seg reply :=
    rstFormOk_of_listen_ack seg wireSegment item reply (by rw [header, ackField]) wireAck
      itemReply.1 itemReply.2.2 sp dp sq replyFlags
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue :))
    clock clock ev he arriving reply replyBytes item prior.toRel effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs1 reads1 rows1 => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads1 rows1 slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)
      obtain ⟨listener, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      exact ⟨inputLocal, accepted, replyOk, listener, routes, holds,
        ⟨noSynDiscard, notGroup, wireRst, Or.inl wireAck, resetForm⟩⟩)
    (fun _ _ _ impossible => by simp [he] at impossible)
    (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    rfl finalKey finalTurn (finalReports.trans reportsKeep) finalAdvice finalMask finalDeferred
    finalClock finalStart finalCap finalLen room finalOld finalNew itemMatches
    reads0 rows0 nb0 due0
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate ready
  have hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows := by rw [finalRows]; exact sameCount
  have hother : ∀ j, j ≠ index → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j := fun j hj => by
    rw [finalRows, rowReads j, ite_eq_right hj]
  have hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows index = ok (some ready) := by
    rw [finalRows, rowReads index, ite_eq_left rfl]
  obtain ⟨rel2, rows2, nb2, due2⟩ := replace_listen_row_now_with (s := after) (s_a := final) (s_b := base)
    index clock row listens rfl rfl rfl rfl rfl rfl rfl rfl rfl finalClock finalClock
    hcnt rfl hother hat slot baseRel reads1 rowsBase nbBase dueBase
  have rec2 : RecordsInv laws final cs0 :=
    recordsInv_step rec0 hcnt hother (fun _ _ => rfl) slot hat
      (fun _ => LastRecords.of_not_four (by change ¬ HasFourTuple row.state; rw [listens]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key final (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.no_rtt_cleared, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Second-lookup listener zero-MSS SYN reset arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_zero_mss_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (offerRead : OfferTimestampsRead laws)
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (rejected : ¬ ListenSynMssUsable row decoded)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  obtain ⟨wireSegment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨sequence, acknowledgment, flags, _, _, text, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  have sequenceWire : wireSegment.header.seq = UInt32.ofNat seg.seq.val := by rw [header, sequence]
  have ackWire : wireSegment.header.ack = UInt32.ofNat seg.ack.val := by rw [header, acknowledgment]
  have textWire : seg.text.val = wireSegment.data.length := by
    rw [wire.2.2.2.2.2.2.1, text, Slice.len_val]
    unfold TcpProtoSpec.payload TcpProtoSpec.headerLen
    have offset := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader] at offset
    rw [List.length_drop, offset]; simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : seg.text.val < 4294967296 := by
    have longest := wire.2.1
    have bound : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
      cases net <;> exact Nat.le_of_ble_eq_true rfl
    simp only [tcpOcts, List.length_map] at longest
    rw [text, Slice.len_val, Slice.length]; omega
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  have accepted : arriving.Accepted := ⟨netSwap (TcpSegmentRfc.netOf net),
    by rw [pair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept wireSegment); rw [inputBytes]; exact received_netSwap wire⟩
  obtain ⟨mode, readMode, guard⟩ := TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode; obtain rfl := ok_inj readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival; dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn; cases net <;> exact (ok_inj guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have wireRst : wireSegment.header.flags.rst = false := by rw [wireFlags, resetBit, noRst]; rfl
  have wireNoAck : wireSegment.header.flags.ack = false := by rw [wireFlags, ackBit, noAck]; rfl
  have wireSyn : wireSegment.header.flags.syn = true := by rw [wireFlags, synBit]; exact bne_iff_ne.mpr synSet
  have wireNoFin : wireSegment.header.flags.fin = false := by rw [wireFlags, finBit, noFin]; rfl
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
  obtain ⟨wakeFar, inc, latest, matched, _⟩ :=
    (rows0.slot_wf index row slot).listener listens
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listens).2.1
    unfold listening at logListens; simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively; rw [logListens.1.1.1]; rfl
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with | Active => rw [mode] at native; cases native | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := rows0.reopen_saved_sync index row inc
        ⟨slot, by rw [listens]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listens] at conflicting; cases conflicting.1
  obtain ⟨ends, readEnds, endsLocal, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot; exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro full; have lengths := congrArg UScalar.val full; rw [Slice.len_val] at lengths
    exact (Nat.ne_of_lt room) lengths
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_room_spec mem laws
    starting net bytes sy ce startNow clock decoded seg initial index clocked after row back ends
    present echo advance decode segment admitted stampMarks find tick next mutate readEnds
    false roomNe
  obtain ⟨final, listener, answerAck, item, taken, finalRows, _, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    acceptedRow, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws starting after net bytes
      sy ce startNow clock decoded seg wireSegment index row back ends false present echo take readEnds room
      prior.clock_inv.owed_cap_ok prior.clock_inv.owed_start_lt localTime wakeFar listens rowOpen
      ordinary rejected stamps wireFlags sequenceWire textWire textBound wireRst wireNoAck wireSyn wireNoFin
  obtain ⟨sf, arrived, obs⟩ := publicRun _ _ taken
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some listener), reports_owed := listener.reports.pending || after.reports_owed }
  obtain ⟨queued, enqueueRun, _, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queuedMarks⟩ :=
    owe_with_ts_spec laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨finalLen, finalOld, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, _⟩ :=
    queuedMarks (by intro impossible; cases impossible)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = arriving.pair := by
    rw [itemEnds, pair]; exact ends_pair network readEnds
  obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg arriving (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [pair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk wireSegment reply :=
    rstFormOk_of_reset_for seg wireSegment (.ResetAck answerAck) item reply sequenceWire ackWire wireFlags
      textWire textBound wireRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  have finalClock : final.clock = clock := (owe_with_ts_clock enqueue).trans clockAfter
  have reportsKeep : final.reports_owed = after.reports_owed := by
    rw [finalReports]; change (listener.reports.pending || after.reports_owed) = after.reports_owed
    rw [sameReports]
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes key).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes key).clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue :))
    clock clock ev he arriving reply replyBytes item prior.toRel effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs1 reads1 rows1 => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads1 rows1 slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)
      obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      have offer : row.settings.offer_timestamps = tsForNewAt cs1 (toHostLog log) (slotRecordId index row) :=
        listener_timestamp_of_row_readback index row slot listens reads1 rows1 (fun inc m => offerRead _ _ _ inc m)
      exact ⟨inputLocal, accepted, replyOk, awaits, routes, holds,
        listen_zero_mss_reply_ok row decoded arriving.arrival reply _ rejected options offer
          noSynDiscard notGroup wireSyn wireRst wireNoFin exactReset⟩)
    (fun _ _ _ impossible => by simp [he] at impossible)
    (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    rfl finalKey finalTurn reportsKeep finalAdvice finalMask finalDeferred finalClock finalStart
    finalCap finalLen room finalOld stored itemMatches reads0 rows0 nb0 due0
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base final index listener :=
    { clock := rfl
      owed := rfl
      owed_start := rfl
      owed_len := rfl
      key_eq := rfl
      turn := rfl
      deferred_mask := rfl
      deferred_at := rfl
      count := by rw [finalRows]; exact sameCount
      other := fun j different => by rw [finalRows, rowReads j, ite_eq_right different]
      at_row := by rw [finalRows, rowReads index, ite_eq_left rfl] }
  have port : ends.local_port = row.ends.local_port :=
    endsLocal.trans (listener_dispatch reads0 rows0 slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)).1.symm
  obtain ⟨rel2, rows2, nb2, due2⟩ := replace_listener_after_zero_mss_with baseRel reads1 rowsBase nbBase dueBase
    (show SlotSome mem base index row from slot) listens port finalClock accepts restore shape cold clear
    replaced rfl rfl
  have listenerSt : listener.state = .Listen := by
    obtain ⟨_, actual, _, actualRestore, layout, -⟩ := TcpLayerTopTimersTickRto.listen_again_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { acceptedRow with incarnation.send_cold := { acceptedRow.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset acceptedRow offset } }
    rw [restore] at actualRestore; obtain rfl := ok_inj actualRestore
    rw [shape, layout]
  have rec2 : RecordsInv laws final cs0 :=
    recordsInv_step rec0 replaced.count replaced.other (fun _ _ => rfl) slot replaced.at_row
      (fun _ => LastRecords.of_not_four (by rw [listenerSt]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key final (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.no_wire_close, rel2.no_rtt_cleared, rel2.open_first⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime

/-- Second-lookup listener usable-MSS SYN accept arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_accept_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (usable : ListenSynMssUsable row decoded)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨_, _, flags, _, _, _, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
  have flRst : (Flags.ofNat decoded.fields.flags.val).rst = false := by rw [← flags, resetBit, noRst]; rfl
  have flAck : (Flags.ofNat decoded.fields.flags.val).ack = false := by rw [← flags, ackBit, noAck]; rfl
  have flSyn : (Flags.ofNat decoded.fields.flags.val).syn = true := by rw [← flags, synBit]; exact bne_iff_ne.mpr synSet
  have flFin : (Flags.ofNat decoded.fields.flags.val).fin = false := by rw [← flags, finBit, noFin]; rfl
  have admitSyn : syn_ignored decoded.fields.flags sy net = ok false := by rw [← flags]; exact admitted
  have localTime : row.now.val ≤ clock.val := by rw [← clockAfter]; exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, _, rows0, nb0, _⟩ := prior.toRel.witness
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot; exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
  let row1 : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨offset, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec after.key ends
  obtain ⟨accepted, acceptRun, acceptedState, _, _, _, _, _, _, _, _, _, _, acceptedReports, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock
  let stamped : conn.Conn Bf Rn :=
    { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by rw [stamps, Option.isSome_map]
  have usableStampMss : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome))) = false := by
    rw [stampsPresent]; exact usable
  have nonzeroMss : accepted.agreed.send_mss ≠ 0#u64 := by
    intro zero
    obtain ⟨m, decodedMss, small⟩ :=
      TcpLayerDispatch.accept_syn_zero _ _ _ _ row1 accepted _ _ _ seg ends clock acceptRun zero
    rw [decodedMss] at usableStampMss
    have rejectedMss : m.val + 20 ≤ synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome) := by
      rcases small with atZero | ⟨under, offer, stamp⟩
      · rw [atZero]; cases row.settings.offer_timestamps && seg.stamps.isSome <;> decide
      · change row.settings.offer_timestamps = true at offer
        rw [offer, stamp]; simpa [synHdrSize, fixedHeaderLen] using under
    simp [rejectedMss] at usableStampMss
  have listened : listen bR bM eR eM row1 after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock = ok (.None, stamped) := by
    rw [(listen_spec bR bM eR eM row1 after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock).2.2.1 offset offsetRun noRst noAck
      (bne_iff_ne.mpr synSet) noFin, acceptRun, bind_ok]
    simp only [nonzeroMss, ↓reduceIte]; rfl
  have answered : arrive_row_with bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.None, stamped) :=
    (listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime).trans listened
  have quietReset : Tcp.row_would_owe_reset mem after index seg = ok false := by
    rw [TcpLayerRowWouldOweReset.listen_eq mem readRow listens noRst, noAck]; simp
  have quietOpening : Tcp.listen_syn_would_owe_reset mem after index seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index row seg decoded.options.mss
      readRow listens, usableStampMss, Bool.and_false, Bool.false_and]
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
    starting net bytes sy ce startNow clock decoded seg initial index clocked after row back ends
    present echo advance decode segment admitted stampMarks find tick next mutate readEnds
    false false (fun _ => quietReset) (fun _ => quietOpening)
  obtain ⟨tos, tosRun⟩ : ∃ tos : U8, conn.Conn.tx_tos bR bM eR eM stamped 0#u64 0#u64 arrive.RST = ok tos := by
    rewrite [conn.Conn.tx_tos_eq]
    cases stamped.agreed.ecn <;> simp [arrive.RST_eq, arrive.SYN_eq, lift]
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM stamped tos stamped.hop_limit := by
    have state : stamped.incarnation.state = .SynReceived := acceptedState
    refine ⟨fun closed => ?_, fun _ => ⟨tosRun, rfl⟩⟩
    rw [state] at closed; rcases closed with impossible | impossible <;> cases impossible
  have run := (take.2 (fun impossible => by cases impossible.2) .None stamped tos stamped.hop_limit
    answered marks).1 rfl
  have reportsKeep : (stamped.reports.pending || after.reports_owed) = after.reports_owed := by
    change (accepted.reports.pending || after.reports_owed) = after.reports_owed
    rw [acceptedReports]
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  rw [reportsKeep] at run
  let final : Tcp M Bf Rn Rw Ow := { after with rows := back (some stamped) }
  obtain ⟨sf, arrived, obs⟩ := publicRun _ final run
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate stamped
  -- Match the direct arrival on `(after, clock)` with `final` up to `TcpObsEq`, then carry the accepted record.
  obtain ⟨base2, obsBase2, fold2⟩ :
      ∃ base2 : Tcp M Bf Rn Rw Ow,
        TcpObsEq mem base2 after ∧
        ∀ arr sg, Tcp.take_general mem base2 net bytes sy ce clock = ok (arr, sg) →
          ∃ sf2, (tcpTakes mem).arrive after clock (.Upward (.Transport proto dg)) = ok (.Done, sf2) ∧
            TcpObsEq mem { sf2 with flows := sg.flows } sg := by
    cases ce with
    | true =>
      refine ⟨after, TcpObsEq.refl mem after, fun arr sg htk => ⟨sg, ?_, TcpObsEq.refl mem sg⟩⟩
      exact takes_arrive_of_take_with_ce mem after sg clock proto dg addresses network data syns hce
        (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, ↓reduceIte] using htk) unicast
    | false =>
      obtain ⟨base2, obsB, foldB⟩ := TcpLayerTopDataTakeFast.take_route rows0 nb0 prior.host_queue
        net bytes sy clock decoded decode
      rw [clockAfter] at obsB foldB
      have hng : ¬ (TcpLayerStepClock.clockAt clock > clock) := fun hc => by
        have hv : clock.val < (TcpLayerStepClock.clockAt clock).val := hc
        rw [TcpLayerStepClock.clockAt_val] at hv
        have := TcpLayerStepClock.callTime_le clock
        omega
      simp only [hng, ↓reduceIte] at obsB foldB
      refine ⟨base2, obsB, fun arr sg htk => ?_⟩
      obtain ⟨sf2, htk2, obsSf2⟩ := foldB arr sg htk
      exact ⟨sf2, takes_arrive_of_take_with_ce mem after sf2 clock proto dg addresses network data
        syns hce (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using htk2)
        unicast, obsSf2⟩
  have hclkB : base2.clock = clock := (congrArg (·.clock) obsBase2.1).trans clockAfter
  have hsameClkB : ({ base2 with clock := clock } : Tcp M Bf Rn Rw Ow) = base2 := by
    cases base2; subst hclkB; rfl
  have hstepB : Tcp.step_clock mem base2 clock = ok (clock, { base2 with clock := clock }) := by
    rw [hsameClkB]; exact TcpLayerStepClock.step_clock_at_clock mem hclkB
  have hfindB : Tcp.find_for mem { base2 with clock := clock } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some index) := by
    rw [hsameClkB]
    exact TcpLayerTopDataTake.find_for_congr mem after base2 net _ _
      obsBase2.2.1 obsBase2.2.2 _ next
  have hrowB : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base2.rows index = ok (some row) :=
    (obsBase2.2.2 index).trans readRow
  obtain ⟨_, back1, hrB1, mut1⟩ := laws.rows.1 base2.rows index
  rw [hrowB] at hrB1; obtain rfl := ok_inj hrB1
  have htwFar : row.incarnation.tw_at_far = false :=
    (nb0.time_wait_only index row slot (by unfold ClosingTimerInactive; rw [listens]; simp)).2
  have htickRun : TickRun bR bM eR eM row clock row1 := by
    unfold TickRun
    have hnd : ¬ ((row.timers.wake.val ≤ clock.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (clock = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
      rw [wakeFar, htwFar]; simp
    simp only [hnd, ↓reduceIte]
    dsimp only [row1]
    congr 1
    apply UScalar.eq_of_val_eq
    by_cases hgt : clock > row.now
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      change ¬ (row.now.val < clock.val) at hgt
      omega
  have htickRaw := tick_row_for_take_spec mem base2 index clock row row1 back1 mut1 htickRun
  simp only [stateClosed, show row1.state = .Listen from listens, raiseFlags] at htickRaw
  change Tcp.tick_row_for_take mem base2 index clock =
      ok (false, { base2 with
        rows := back1 (some row1)
        reports_owed := row.reports.pending || base2.reports_owed
        advice_owed := row.retrans.negative_advice_owed || base2.advice_owed }) at htickRaw
  have hrepB : (row.reports.pending || base2.reports_owed) = base2.reports_owed := by
    have hr := congrArg (·.reports_owed) obsBase2.1
    rw [hr]
    cases hr0 : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound hr0 index row slot]; rfl
    · exact Bool.or_true _
  have hadvB : (row.retrans.negative_advice_owed || base2.advice_owed) = base2.advice_owed := by
    have ha := congrArg (·.advice_owed) obsBase2.1
    rw [ha]
    cases ha0 : after.advice_owed
    · rw [prior.host_queue.advice_owed_sound ha0 index row slot]; rfl
    · exact Bool.or_true _
  rw [hrepB, hadvB] at htickRaw
  let base2_ticked : Tcp M Bf Rn Rw Ow := { base2 with rows := back1 (some row1) }
  have htickB : Tcp.tick_row_for_take mem { base2 with clock := clock } index clock =
      ok (false, base2_ticked) := by
    rw [hsameClkB]; exact htickRaw
  obtain ⟨hcnt1, hread1⟩ := laws.rows.2.1 base2.rows index row back1 mut1 row1
  have hrowT : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base2_ticked.rows index = ok (some row1) := by
    simpa only [base2_ticked] using (hread1 index).trans (ite_eq_left rfl)
  obtain ⟨_, back2, hrB2, mut2⟩ := laws.rows.1 base2_ticked.rows index
  rw [hrowT] at hrB2; obtain rfl := ok_inj hrB2
  have hquietR2 : Tcp.row_would_owe_reset mem base2_ticked index seg = ok false := by
    rw [TcpLayerRowWouldOweReset.listen_eq mem hrowT listens noRst, noAck]; simp
  have hquietO2 : Tcp.listen_syn_would_owe_reset mem base2_ticked index seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem base2_ticked index row1 seg decoded.options.mss
      hrowT listens, usableStampMss, Bool.and_false, Bool.false_and]
  have hkeyB : base2_ticked.key = after.key := congrArg (·.key) obsBase2.1
  have hans2 : arrive_row_with bR bM eR eM row1 base2_ticked.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.None, stamped) := by
    rw [hkeyB]
    exact (listener_row_reads bR bM eR eM row1 after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar (Nat.le_refl _)).trans listened
  have htakeB := TcpLayerTopHandshakeTakeRow.take_general_listen_spec mem laws base2 net bytes sy ce
    clock clock decoded seg index base2_ticked row1 back2 ends false present echo
    hstepB decode segment admitted stampMarks hfindB htickB mut2 readEnds
    (fun _ => hquietR2) (fun _ => hquietO2)
  have hrun2 := (htakeB.2 (fun impossible => by cases impossible.2) .None stamped tos stamped.hop_limit
    hans2 marks).1 rfl
  have hrepKeep2 : (stamped.reports.pending || base2_ticked.reports_owed) = base2_ticked.reports_owed := by
    have hr := congrArg (·.reports_owed) obsBase2.1
    change (stamped.reports.pending || base2.reports_owed) = base2.reports_owed
    rw [hr]; exact reportsKeep
  rw [hrepKeep2] at hrun2
  let sg2 : Tcp M Bf Rn Rw Ow := { base2_ticked with rows := back2 (some stamped) }
  obtain ⟨hcnt2, hread2⟩ := laws.rows.2.1 base2_ticked.rows index row1 back2 mut2 stamped
  have hobs_sg2_final : TcpObsEq mem sg2 final := by
    refine ⟨?_, hcnt2.trans (hcnt1.trans (obsBase2.2.1.trans sameCount.symm)), fun j => ?_⟩
    · have h1 := obsBase2.1
      dsimp only [sg2, base2_ticked, final]
      cases base2; cases after
      injection h1 with _ e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15
      subst e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15; rfl
    · by_cases hj : j = index
      · subst hj
        rw [show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sg2.rows j = ok (some stamped) by
              simpa only [sg2] using (hread2 j).trans (ite_eq_left rfl),
            show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j = ok (some stamped) by
              simpa only [final] using (rowReads j).trans (ite_eq_left rfl)]
      · rw [show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sg2.rows j =
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base2.rows j by
              simpa only [sg2, base2_ticked] using
                ((hread2 j).trans (ite_eq_right hj)).trans ((hread1 j).trans (ite_eq_right hj)),
            show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j by
              simpa only [final] using (rowReads j).trans (ite_eq_right hj)]
        exact obsBase2.2.2 j
  obtain ⟨sf2, harr2, obsSf2⟩ := fold2 (.Row index) sg2 hrun2
  obtain ⟨sf2', suffix, harr2', related, atTime, onTime⟩ :=
    listenSynAcceptPlus clock proto dg src dst net bytes decoded sy index row prior addresses network data
      decode unicast syns admitSyn next slot listens flRst flAck flSyn flFin usable
  rw [harr2] at harr2'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr2')
  have obsTotal :=
    tcpObsEq_trans obs (tcpObsEq_trans (tcpObsEq_symm hobs_sg2_final) (tcpObsEq_symm obsSf2))
  have suffixClock : (tcpHostForm config.receive_bytes key).clock (l ++ events) clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obsTotal (TcpLayerFlow.tcpTopInvPlus_with_flows related _) atTime onTime

/-- Second-lookup listener after a closing tick, over `TcpTopInvPlus`: every listener arm
(ignored, full-queue untaken, ACK reset, zero-MSS SYN reset, usable-MSS SYN accept).
`starting` / `clocked` / `startNow` are the host the closing tick ran on, so it serves any
four-tuple row whose tick closed it (open-data, `SYN-SENT`). -/
theorem finish_after_closing_tick_listener_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {listener : conn.Conn Bf Rn}
    (now clock startNow : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {sy : Syns} {ce : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : OfferTimestampsRead laws)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting startNow = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index listener) (listens : listener.state = .Listen)
    (sameOwed : after.owed = s.owed) (sameLen : after.owed_len = s.owed_len)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final)
    (offeredControl : s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have atNow : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by
    rw [← clockBefore]; exact priorAt
  have onNow : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← clockBefore]; exact priorOnTime
  by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧
      ((seg.flags &&& arrive.SYN) = 0#u8 ∨ (seg.flags &&& arrive.FIN) ≠ 0#u8))
  · exact finish_open_due_listener_ignored_plus now clock startNow proto dg
      addresses network data syns decode segment admitted unicast advance find tick
      next slot listens ignore clockAfter clockBefore prior priorAt priorOnTime publicRun
  · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := by by_contra set; exact ignore (.inl set)
    have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨
        ((seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8) := by
      by_contra none; simp only [not_or, not_and, not_not] at none
      by_cases synSet : (seg.flags &&& arrive.SYN) = 0#u8
      · exact ignore (.inr ⟨noRst, none.1, .inl synSet⟩)
      · exact ignore (.inr ⟨noRst, none.1, .inr (none.2 synSet)⟩)
    have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some listener) := by
      obtain ⟨_, _, _, read⟩ := slot; exact read
    have wouldReset : Tcp.row_would_owe_reset mem after index seg = ok ((seg.flags &&& arrive.ACK) != 0#u8) :=
        TcpLayerRowWouldOweReset.listen_eq mem readRow listens noRst
    have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
      decoded.options.mss readRow listens
    let open_ := (Flags.ofNat seg.flags.val).syn && !(Flags.ofNat seg.flags.val).rst &&
      decoded.options.mss.any (fun m => decide (m.val + 20 ≤
        synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) &&
      !(Flags.ofNat seg.flags.val).fin
    by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
        (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
    · obtain ⟨ends, readEnds, _, _, _⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
      obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
      obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
      rw [readRow] at readAgain; obtain rfl := ok_inj readAgain
      have take := (TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
        starting net bytes sy ce startNow clock decoded seg initial index clocked after
        listener back ends present echo advance decode segment admitted stamps find tick next
        mutate readEnds ((seg.flags &&& arrive.ACK) != 0#u8) open_
        (fun _ => wouldReset) (fun _ => opening)).1 offered
      obtain ⟨sf, arrived, obs⟩ := publicRun _ _ take
      have control := offeredControl (fullBefore offered.1) (by simp [noRst])
      exact finish_open_due_untaken_plus now _ rel (fullBefore offered.1) prepare control
        arrived obs prior atNow onNow
    · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
          after.owed_len.val < ((owedLaw laws).view after.owed).length := by
        have le := prior.clock_inv.owed_len_le
        have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
          intro same; apply offered; refine ⟨UScalar.eq_of_val_eq ?_, owes⟩; rw [Slice.len_val]; exact same
        omega
      by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
      · exact finish_open_due_listener_reset_ack_plus now clock startNow proto dg
          addresses network data syns decode segment admitted unicast advance find tick
          next slot listens noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
          clockAfter clockBefore prior priorAt priorOnTime publicRun
      · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
        have ⟨synSet, noFin⟩ : (seg.flags &&& arrive.SYN) ≠ 0#u8 ∧ (seg.flags &&& arrive.FIN) = 0#u8 := by
          rcases flagged with ack | syn
          · exact absurd ack ackSet
          · exact syn
        obtain ⟨_, _, _, _, _, _, _, stamps⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
        have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
          rw [stamps, Option.isSome_map]
        by_cases usable : ListenSynMssUsable listener decoded
        · exact finish_open_due_listener_accept_plus now clock startNow proto dg
            addresses network data syns hce decode segment admitted unicast advance find tick
            next slot listens noRst noAck synSet noFin usable clockAfter clockBefore prior priorAt priorOnTime publicRun
        · have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
            have test := TcpLayerArrive.has_rst seg.flags
            rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
          have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
            have test := TcpLayerArrive.has_syn seg.flags
            rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
          have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
            have test := TcpLayerArrive.has_fin seg.flags
            rw [TcpLayerHas.has_eq] at test; exact (ok_inj test).symm
          have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
              synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
            rw [stampsPresent]; unfold ListenSynMssUsable at usable
            by_contra no; exact usable (Bool.eq_false_iff.mpr no)
          have opens : open_ = true := by
            simp only [open_, resetBit, synBit, finBit, noRst, noFin, small, bne_iff_ne.mpr synSet]; rfl
          exact finish_open_due_listener_zero_mss_plus offerRead now clock startNow
            proto dg addresses network data syns decode segment admitted unicast advance find tick
            next slot listens noRst noAck synSet noFin usable (roomOf (by rw [opens, Bool.or_true]))
            clockAfter clockBefore prior priorAt priorOnTime publicRun

/-- Complete post-closing-tick `ArriveOblPlus` dispatcher covering all 8 second-lookup arms
(listener ignored, listener full-queue untaken, listener ACK reset, listener zero-MSS SYN reset,
listener usable-MSS SYN accept, closed-port full-queue untaken, closed-port `<RST>` drop, and
closed-port non-`<RST>` reset), generalized over `start` / `startNow` / `TcpObsEq` and the start
log so it serves both `ce = true` and `ce = false` (`take_route` + `fold`) identically and any
four-tuple row whose tick closed it (open-data, `CLOSING`, `LAST-ACK`). -/
theorem finish_open_after_closing_tick_plus
    {s start after : Tcp M Bf Rn Rw Ow} {l events L0 : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : OfferTimestampsRead laws)
    (four : HasFourTuple row.state)
    (unicast : DestinationUnicast b)
    (sameOwedStart : start.owed = s.owed ∧ start.owed_len = s.owed_len)
    (startRel : TcpTopRel mem laws config key start L0 h)
    (clockMatch : (effNow start startNow).val = (tcpHostForm config.receive_bytes key).clock l now)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem start i row ∧ ce_of net dg = ok ce)
    (startTarget : TargetsRow mem start b i row hasFin)
    (publicRun : ∀ r final, Tcp.take_general mem start net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now b = ok (.Done, sf) ∧ TcpObsEq mem { sf with flows := final.flows } final)
    (step : Tcp.step_clock mem start startNow = ok (effNow start startNow, stepped start startNow))
    (tick : Tcp.tick_row_for_take mem (stepped start startNow) i (effNow start startNow) = ok (true, after))
    (frame : TickFrame mem (stepped start startNow) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key).At (effNow start startNow).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow start startNow).val (effNow start startNow).val)
    (controlOf : ∀ proto dg src dst decoded seg,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok seg →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, _, _, hce⟩ := observed
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', keepSeg, findStepped, lookup⟩ :=
      open_after_closing_tick_lookup startNow b startRel startTarget four step tick frame currentSlot closed
  have consistent := input.symm.trans transport
  injection consistent with upwardEq; injection upwardEq with _ _
  subst p; subst d
  rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addresses')
  rw [network] at network'; obtain rfl := Option.some.inj (ok_inj network')
  rw [data] at data'; obtain rfl := ok_inj data'
  rw [decode] at decode'; injection (ok_inj decode') with _; subst decoded'
  rw [syns] at syns'; obtain rfl := ok_inj syns'
  have inputEq : b = .Upward (.Transport proto dg) := input
  subst input
  have broadcastFree := unicast _ _ _ _ _ rfl addresses network
  have clockAfter : after.clock = effNow start startNow := frame.clock.trans (stepped_clock start startNow)
  have sameLen : after.owed_len = s.owed_len := by
    rw [frame.owed_len]; unfold stepped; split <;> exact sameOwedStart.2
  have sameOwed : after.owed = s.owed := by
    rw [frame.owed]; unfold stepped; split <;> exact sameOwedStart.1
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have atTime' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by
    rw [← clockMatch]; exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← clockMatch]; exact onTime
  rcases lookup with ⟨index, listener, _, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset, untaken⟩
  · exact finish_after_closing_tick_listener_plus now (effNow start startNow) startNow proto dg
      rel prepare offerRead addresses network data syns hce decode segment keepSeg broadcastFree
      step findStepped tick found slot listening sameOwed sameLen clockAfter clockMatch kept
      atTime onTime publicRun
      (fun full noRst => controlOf proto dg src dst decoded seg inputEq addresses network data
        decode segment full noRst)
  · cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · obtain ⟨sf, arrived, obs⟩ := publicRun .Untaken after (untaken ce full resetFlag)
        have control := controlOf proto dg src dst decoded seg inputEq addresses network data decode
          segment (fullBefore full) resetFlag
        exact finish_open_due_untaken_plus now _ rel (fullBefore full) prepare control
          arrived obs kept atTime' onTime'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same; apply full; apply UScalar.eq_of_val_eq; rw [Slice.len_val]; exact same
          omega
        have resume (r next) (run : Tcp.take_general mem after net bytes sy ce (effNow start startNow) =
            ok (r, next)) :
            ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
              TcpObsEq mem { sf with flows := next.flows } next := by
          apply publicRun r next; rw [restart ce (.inr full)]; exact run
        exact finish_open_due_closed_plus now (effNow start startNow) proto dg addresses network data
          decode segment syns keep broadcastFree resetFlag unmatched roomAfter clockAfter clockMatch
          kept atTime onTime resume
    · obtain ⟨owed, view, raw⟩ := receiveReset ce resetFlag
      obtain ⟨sf, arrived, obs⟩ := publicRun .Closed { after with owed := owed } raw
      exact finish_open_due_closed_rst_plus now (effNow start startNow) proto dg addresses network data
        decode segment broadcastFree resetFlag unmatched view clockAfter clockMatch kept atTime onTime
        arrived obs

/-- **`ArriveOblPlus` for a due open-data arrival whose `tick_row_for_take` closed slot `i`.**
Discharges `controlOnly` for idle closes and outstanding-R2 aborts via `open_due_controlOnly`,
delegating only deferred-R2 aborts on a full reset ring to `deferredControl`. -/
theorem arrive_open_tick_closed_plus
    {s start after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (offerRead : OfferTimestampsRead laws)
    (openRow : IsOpenDataState row.state)
    (unicast : DestinationUnicast b)
    (sameOwedStart : start.owed = s.owed ∧ start.owed_len = s.owed_len)
    (sFind : ∀ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (sSlot : SlotSome mem s i row)
    (startRel : TcpTopRel mem laws config key start (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)])) h)
    (effEq : effNow start startNow = effNow s now)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem start i row ∧ ce_of net dg = ok ce)
    (startTarget : TargetsRow mem start b i row hasFin)
    (publicRun : ∀ r final, Tcp.take_general mem start net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now b = ok (.Done, sf) ∧ TcpObsEq mem { sf with flows := final.flows } final)
    (step : Tcp.step_clock mem start startNow = ok (effNow start startNow, stepped start startNow))
    (tick : Tcp.tick_row_for_take mem (stepped start startNow) i (effNow start startNow) = ok (true, after))
    (frame : TickFrame mem (stepped start startNow) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopInvPlus mem laws config key after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes key).At (effNow start startNow).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow start startNow).val (effNow start startNow).val)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))) :
    ArriveOblPlus mem laws config key s l h now b := by
  have four : HasFourTuple row.state := open_data_has_four_tuple openRow
  have ⟨_, _, _, _, dec_obs, _, _, _, _, dec0, _, _, _, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  obtain ⟨_, sameRows, _, _, steppedRel, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads startNow startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start startNow) i row := by
    unfold SlotSome; rw [show (stepped start startNow).rows = start.rows from sameRows]; exact startSlot
  have closes := open_tick_closes steppedRel steppedSlot openRow tick rfl
  rw [effEq] at closes
  have clockMatch : (effNow start startNow).val = (tcpHostForm config.receive_bytes key).clock l now := by
    rw [effEq]; exact TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  refine finish_open_after_closing_tick_plus rel prepare offerRead four unicast sameOwedStart
    startRel clockMatch observed startTarget publicRun step tick frame currentSlot closed kept
    atTime onTime ?_
  intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' full noRst'
  have sameDecoded : dec_obs = decoded' := by
    injection (ok_inj (dec0.symm.trans dec'))
  subst decoded'
  have control := fun guard => open_due_controlOnly (h := h) (proto := proto') rel four guard
    addr' net' data' dec0 segOf'
    (sFind proto' dg' src' dst' dec_obs input' addr' net' data' dec0) sSlot noRst'
  rcases closes with orphan | ⟨_, idle | ⟨_, _, outstanding, _⟩ | ⟨defDue, reached⟩⟩
  · obtain ⟨owner, waiting, _⟩ := TcpEffect.isFinWait2Due_iff.mp orphan
    exact control (Or.inr ⟨owner, waiting⟩)
  · exact control (Or.inl (idle_close_control_guard rel sSlot idle))
  · exact control (Or.inl (Or.inl outstanding))
  · exact deferredControl defDue reached full proto' dg' net bytes dec_obs seg' input' data' dec' segOf' noRst'

end ClosingTickSecondLookup

section QuietAndDueOpenData

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 4: Quiet and due open-data arrival over `TcpTopInvPlus` -/

/-- **Carried quiet open-data arrival (`ArriveOblPlus`):**
handles BOTH `hasFin = false` and `hasFin = true`, BOTH `ce = false` and `ce = true`,
via `TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records`
and `openData_classified_step_records`. -/
theorem openData_quiet_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (H : TcpTopInvPlus mem laws config key s l h)
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b at_ row hasFin)
    (openRow : IsOpenDataState row.state)
    (quiet : TcpEffect.tickWakeDue row (arrivalClock s now) ≠ true)
    (quietGo : DataQuietGoPlusStep)
    (peerFinGo : PeerFinGoPlusStep)
    (goRecords : OpenGoRowRecords) :
    ArriveOblPlus mem laws config key s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have hrecObl : ArriveOblRecords mem laws config key s cs l h now b := by
    refine TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records
      H.toRel reads rows notBefore due target ?_
    intro proto dg src dst net bytes sy ce base effective r t prelude hb ha hn hd hunicast hsy hce hroute
      baseRel baseReads baseRows baseNb baseDue baseRec baseClock baseTarget
    let L0 : List (CallsEv Msg) := l ++ prelude
    let now1 : U64 := arrivalClock base effective
    have hnow1_eq : now1 = arrivalClock s now := by
      dsimp only [now1]
      rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow base effective,
        TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow s now]
      exact effNow_route_eq mem s base now effective ce hroute
    have hnow1_t : now1.val = t := by
      rw [hnow1_eq]
      show (arrivalClock s now).val = (tcpHostForm config.receive_bytes key).clock l now
      rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow, effNow_val]
      unfold Machines.Rfc.clock
      rw [← H.toRel.clock_inv.clock_eq]
    obtain ⟨p', d', src', dst', net', bytes', decoded, sy', hb', ha', hn', hd', hdec, hsy', hign,
      hfind, hslot, hfin_eq⟩ := baseTarget
    have hpd : p' = proto ∧ d' = dg := by
      have heq := hb'.symm.trans hb
      injection heq with hu; injection hu with h1 h2; exact ⟨h1, h2⟩
    obtain ⟨hp', hd'⟩ := hpd; subst p'; subst d'
    rw [ha] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hn] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    rw [hd] at hd'; obtain rfl := ok_inj hd'
    rw [hsy] at hsy'; obtain rfl := ok_inj hsy'
    have hce_eq : ce = dgCeBit dg := ok_inj (hce.symm.trans (ce_of_eq_dgCeBit ha hn))
    subst hce_eq
    obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
    obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ :=
      TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
    have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
    have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
    -- 1. Advance `base` clock to `now1` (`s1`), keeping `cs` and `RecordsInv`.
    obtain ⟨relC0, atC0, onC0, hRC0, hRowsC0, hNbC0, hDueC0⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with effective []
        (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs])
        baseRel baseReads baseRows baseNb baseDue
    let s1 : Tcp M Bf Rn Rw Ow := { base with clock := now1 }
    have hs1_eq : s1 = TcpLayerStepClock.stepped base effective := by
      rw [TcpLayerStepClock.stepped_eq, ← TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow base effective]
    let L : List (CallsEv Msg) := L0 ++ [.clockTick t]
    have baseClock' : (tcpHostForm config.receive_bytes key).clock (l ++ prelude) effective = t :=
      baseClock
    have rel1 : TcpTopRel mem laws config key s1 L h := by
      rw [hs1_eq]; simpa only [L, L0, List.append_nil, baseClock'] using relC0
    have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog L) cs := by
      simpa only [L, L0, baseClock'] using hRC0
    have hRows1 : RowsInv mem laws config key s1 cs L := by
      rw [hs1_eq]; simpa only [L, L0, baseClock'] using hRowsC0
    have hNb1 : NotBeforeInv mem laws s1 cs L := by
      rw [hs1_eq]; simpa only [L, L0, baseClock'] using hNbC0
    have hDue1 : DueInv mem laws s1 cs L := by
      rw [hs1_eq]; simpa only [L, L0, baseClock'] using hDueC0
    have hRec1 : RecordsInv laws s1 cs := baseRec records
    have atC : r.At t [.clockTick t] := by dsimp only [r]; simpa only [baseClock'] using atC0
    have onC : OnTime r L0 [.clockTick t] t t := by
      dsimp only [r, L0]; simpa only [baseClock'] using onC0
    -- 2. Bump slot `at_` row clock to `now1` (`s1b`, `row0`), keeping `cs` and `RecordsInv`.
    have hle : row.now.val ≤ now1.val := by
      have h0 := baseRel.clock_inv.row_now_le at_ row hslot
      have h1 : now1.val = max (callTime effective) base.clock.val := by
        dsimp only [now1]
        rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow, effNow_val]
      omega
    let row0 : conn.Conn Bf Rn := { row with now := now1 }
    have hslot1 : SlotSome mem s1 at_ row := hslot
    obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
    obtain ⟨_, back0, erow0, emut0⟩ := laws.rows.1 s1.rows at_
    rw [hread1] at erow0; obtain rfl := ok_inj erow0
    obtain ⟨ecount0, eread0⟩ := laws.rows.2.1 s1.rows at_ row back0 emut0 row0
    let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back0 (some row0) }
    have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b at_ row0 :=
      { clock := rfl
        owed := rfl
        owed_start := rfl
        owed_len := rfl
        key_eq := rfl
        turn := rfl
        deferred_mask := rfl
        deferred_at := rfl
        count := ecount0
        other := fun j hj => by
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row0)) j = _
            rw [eread0]; simp only [hj, ↓reduceIte]
        at_row := by
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row0)) at_ = _
            rw [eread0]; simp }
    obtain ⟨rel1b, hRows1b, hNb1b, hDue1b⟩ :=
      TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records rel1 hR1 hRows1 hNb1 hDue1
        ⟨n1, hcount1, hi1, hread1⟩ hup id id rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
        (fun hsi => TcpLayerTopTimersTickFrame.slotInv_host
          (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle (le_refl _)) hup.clock id id)
    have hRec1b : RecordsInv laws s1b cs :=
      recordsInv_of_now_bump hRec1 ⟨n1, hcount1, hi1, hread1⟩ hle ecount0 hup.other hup.at_row
    have hslot1b : SlotSome mem s1b at_ row0 := ⟨n1, ecount0.trans hcount1, hi1, hup.at_row⟩
    -- 3. Establish `arrive_row_with` and `arrive_open_general_with` totality on `row0`.
    have hwf1b := slotWf_of_rowsInv hRows1b hslot1b
    have hsound1b := hRows1b.cold_mask_sound _ _ hslot1b
    obtain ⟨inc0, hlast0, hmatch0, _⟩ := ((hRows1b.slot_wf at_ row0 hslot1b).connected h4t).matched
    have hst6 := open_data_state6 (st := row0.state) openRow
    have hco0 : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc0.agreed inc0.proto :=
      hmatch0.crossing_offers h4t
    obtain ⟨rs0, env0⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows1b hslot1b hst6 hmatch0
      (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows1b hR1 hslot1b hst6
        hlast0 hmatch0 hco0)
    have hsyn_est := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows1b hslot1b
    have quietNow : TcpEffect.tickWakeDue row now1 ≠ true := by
      rw [hnow1_eq]; exact quiet
    have hquiet_now1 : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) :=
      fun hit => quietNow (TcpEffect.tickWakeDue_iff.mpr (Or.inl hit))
    have htick : TcpLayerTopDataGeneralRowWith.rowTick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row0 now1 = ok row0 := by
      have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
      have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := hquiet_now1
      simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, hwake0]
    obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
      decoded.fields.source_port decoded.fields.destination_port
    have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 row0 base.key decoded sg bytes net decoded.fields.source_port
      decoded.fields.destination_port (dgCeBit dg) now1 ends htick
      (open_data_open_with_state openRow) hends
    obtain ⟨final, hopen_with, hrun⟩ :=
      arrive_open_with_open_data_reduce_and_total row decoded sg bytes ends (dgCeBit dg) now1
        openRow hwf1b hsound1b env0 hsyn_est (by omega) (by omega)
    have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 base.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
          ok (.None, final) := by
      rw [hrow_arr]; exact hopen_with
    -- 4. Run unified classified open-data step on `(s1b, row0)`.
    obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
      decoded.fields.destination_port at_ row hfind hslot h4t
    have hrun_row0 : arrive.Conn.arrive_open_general_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row0 sg bytes (runSack row0 decoded sg (dgCeBit dg))
        (runSackLen row0 decoded sg (dgCeBit dg))
        (if sackUsed row0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
          ok (arrive.Reply.None, final) := hrun
    obtain ⟨rows_final, es, hcnt_f, hat_f, hother_f, hst_disj, hRel', hAt', hOT', hStep'⟩ :=
      openData_classified_step_records (hasFin := hasFin) now1 b rel1b hR1 hRows1b hNb1b hDue1b
        hRec1b hslot1b openRow rfl rfl
        (fun hn => retransmit_far_of_wake hn (baseNb.timers_wake_eq at_ row hslot) hquiet_now1) hb ha hn hd hdec hseg hsy hign hunicast
        hdp_eq hsp_eq hnet_m hfin_eq hrun_row0 quietGo peerFinGo @goRecords
    -- 5. Execute `Tcp.take_general` on `base` and transport `TcpTopRel` + `RecordsStep` via `TcpObsEq`.
    have hclk_step : Tcp.step_clock mem base effective = ok (now1, { base with clock := now1 }) := by
      rw [TcpLayerStepClock.step_clock_ite]; dsimp only [now1, arrivalClock]; split <;> rfl
    have hfind1 : Tcp.find_for mem { base with clock := now1 } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) :=
      TcpLayerTopDataTake.find_for_congr mem base { base with clock := now1 } net _ _
        rfl (fun _ => rfl) _ hfind
    have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) :=
      fun far => quietNow (TcpEffect.tickWakeDue_iff.mpr (Or.inr far))
    have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases he : base.advice_owed with
      | false => rw [baseRel.host_queue.advice_owed_sound he at_ row hslot]; rfl
      | true => exact Bool.or_true _
    have hrep_eq : (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (final.reports.pending || base.reports_owed) := by
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : base.reports_owed with
        | true => cases final.reports.pending <;> rfl
        | false =>
          have := baseRel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this
    have ⟨rows_take, htake, hcount_t, hrow_t, hother_t⟩ :
        ∃ rows_take,
          Tcp.take_general mem base net bytes sy (dgCeBit dg) effective = ok (.Row at_, { base with
            clock := now1
            rows := rows_take
            reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
            advice_owed := row.retrans.negative_advice_owed || base.advice_owed }) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_take =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take at_ = ok (some final) ∧
          (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j) := by
      rcases hst_disj with hcl | hlive
      · exact take_general_open_ticked_closed mem laws base net bytes sy (dgCeBit dg) effective
          now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step hle hquiet_now1 htw harr hcl
      · exact take_general_open_ticked mem laws base net bytes sy (dgCeBit dg) effective
          now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step hle hquiet_now1 htw harr hlive
    let afterT : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_take
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := rows_final
      reports_owed := final.reports.pending || s1b.reports_owed }
    have hobs : TcpObsEq mem afterT s' := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [afterT, s', s1b, s1]
        rw [hrep_eq, hadvice]
      · exact hcount_t.trans (hcnt_f.trans ecount0).symm
      · intro j
        by_cases hj : j = at_
        · subst hj; rw [hrow_t, hat_f]
        · rw [hother_t j hj, hother_f j hj, hup.other j hj]
    obtain ⟨cs', hR', hRows', hNb', hDue', hCarry'⟩ := hStep'
    obtain ⟨relAfter, rowsAfter, nbAfter, dueAfter⟩ :=
      tcpTopRel_of_obsEq_with_records hobs hRel' hR' hRows' hNb' hDue'
    refine ⟨at_, afterT, [.clockTick t] ++ es, htake, ?_, ?_, ?_, ?_⟩
    · simpa only [L, L0, List.append_assoc] using relAfter
    · intro ev0 hev0 at0 t0
      rcases List.mem_append.mp hev0 with hc | he
      · exact atC ev0 hc at0 t0
      · rw [← hnow1_t]; exact hAt' ev0 he at0 t0
    · intro hrec_ok
      have h1 := onC hrec_ok
      rw [hnow1_t] at hOT'
      simpa only [L, L0, List.append_assoc] using hOT' h1
    · refine ⟨cs', by simpa only [L, L0, List.append_assoc] using hR',
        by simpa only [L, L0, List.append_assoc] using rowsAfter,
        by simpa only [L, L0, List.append_assoc] using nbAfter,
        by simpa only [L, L0, List.append_assoc] using dueAfter,
        fun hrecBase => ?_⟩
      have hrec1b_of : RecordsInv laws s1b cs :=
        recordsInv_of_now_bump hrecBase ⟨n1, hcount1, hi1, hread1⟩ hle ecount0 hup.other hup.at_row
      exact recordsInv_of_rows (hCarry' hrec1b_of) hobs.2.1 hobs.2.2
  exact TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ hr => TcpTopInvPlus.of_step hr.1 hr.2 records) hrecObl

/-- **Carried due open-data arrival (`ArriveOblPlus`):**
handles BOTH `hasFin = false` and `hasFin = true`, BOTH `ce = false` and `ce = true`
(via `take_route` + `fold` for `ce = false` and direct `take_with_ce` for `ce = true`),
ticking the selected row with `peerFin_due_tick_plus`, routing closing ticks through
`arrive_open_tick_closed_plus`, and routing kept ticks through `openData_classified_step_records`
+ `take_general_open_after_kept_tick_{closed,row}`. -/
theorem openData_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (at_ : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (H : TcpTopInvPlus mem laws config key s l h)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hopen : IsOpenDataState row.state)
    (hfin : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hdue : TcpEffect.tickWakeDue row (effNow s now) = true)
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ∀ proto' dg' net' bytes' decoded' seg',
        (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
        fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
        arrive.seg_of decoded' (Slice.len bytes') = ok seg' →
        ((seg'.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto' dg')))))
    (quietGo : DataQuietGoPlusStep)
    (peerFinGo : PeerFinGoPlusStep)
    (goRecords : OpenGoRowRecords) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let b : Bl := .Upward (.Transport proto dg)
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let ce : Bool := dgCeBit dg
  have hce : ce_of net dg = ok ce := ce_of_eq_dgCeBit haddr hnet
  have hunicast_fn : DestinationUnicast b := by
    intro p' d' s' t' n' hb' ha' hn'
    injection hb' with hu; injection hu with hp hd; subst hp; subst hd
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    exact hunicast
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  obtain ⟨cs0, reads0, rowsPlus0, nb0, due0⟩ := H.witness
  have hrel0 := H.toRel
  have hrows0 := rowsPlus0.1
  have hrec0 := rowsPlus0.2
  -- 1. Unify `ce = true` (direct) and `ce = false` (`take_route` + `fold`) into a single start state.
  let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
  obtain ⟨start, startNow, startRel, startReads, startRowsPlus, startNb, startDue,
      startFind, startSlot, sameOwedStart, effEq, startAt, startOnTime, publicRun⟩ :
      ∃ (start : Tcp M Bf Rn Rw Ow) (startNow : U64),
        TcpTopRel mem laws config key start (l ++ prelude) h ∧
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ prelude)) cs0 ∧
        RowsInvPlus mem laws config key start cs0 (l ++ prelude) ∧
        NotBeforeInv mem laws start cs0 (l ++ prelude) ∧
        DueInv mem laws start cs0 (l ++ prelude) ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some at_) ∧
        SlotSome mem start at_ row ∧
        (start.owed = s.owed ∧ start.owed_len = s.owed_len) ∧
        effNow start startNow = effNow s now ∧
        r.At t prelude ∧
        OnTime r l prelude t t ∧
        (∀ res final, Tcp.take_general mem start net bytes sy ce startNow = ok (res, final) →
          ∃ sf, (tcpTakes mem).arrive s now b = ok (.Done, sf) ∧ TcpObsEq mem { sf with flows := final.flows } final) := by
    cases hce_val : ce with
    | true =>
      have hce_true : ce_of net dg = ok true := by rw [← hce_val]; exact hce
      refine ⟨s, now,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using hrel0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using reads0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using rowsPlus0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using nb0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using due0,
        hfind, hslot, ⟨rfl, rfl⟩, rfl,
        by simp [prelude, hce_val, Rfc.At],
        by intro hrec; simp [prelude, hce_val, hrec],
        fun res final htake => ⟨final, ?_, TcpObsEq.refl mem final⟩⟩
      exact takes_arrive_of_take_with_ce mem s final now proto dg haddr hnet hbytes hsy hce_true
        (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, ↓reduceIte] using htake) hunicast
    | false =>
      have hce_false : ce_of net dg = ok false := by rw [← hce_val]; exact hce
      obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakeFast.take_route hrows0 nb0 hrel0.host_queue
        net bytes sy now decoded hdec
      let effective : U64 := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
      obtain ⟨clockRel, clockAt, clockOnTime, clockReads, clockRows, clockNb, clockDue⟩ :=
        TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
          (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) hrel0 reads0 hrows0 nb0 due0
      have clockRel' := clockRel; rw [List.append_nil] at clockRel'
      have sameRows : (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s).rows = s.rows := by
        split <;> rfl
      obtain ⟨baseRel, baseRowsPlus, baseNb, baseDue⟩ :=
        TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus baseObs clockRel' clockReads
          ⟨clockRows, recordsInv_of_rows_eq hrec0 sameRows⟩ clockNb clockDue
      have sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
        simpa only [sameRows] using baseObs.2.1
      have sameRow (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
        simpa only [sameRows] using baseObs.2.2 j
      have baseFind : Tcp.find_for mem base net decoded.fields.source_port
          decoded.fields.destination_port = ok (some at_) :=
        TcpLayerTopDataTake.find_for_congr mem s base net _ _ sameCount sameRow _ hfind
      have baseSlot : SlotSome mem base at_ row := by
        simpa only [SlotSome, sameCount, sameRow] using hslot
      have baseOwed : base.owed = s.owed ∧ base.owed_len = s.owed_len := by
        have h1 := congrArg (·.owed) baseObs.1
        have h2 := congrArg (·.owed_len) baseObs.1
        by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp only [hgt, ↓reduceIte] at h1 h2 <;> exact ⟨h1, h2⟩
      have baseEff : effNow base effective = effNow s now :=
        effNow_route_eq mem s base now effective false (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨baseObs, rfl⟩)
      refine ⟨base, effective,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseRel,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockReads,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseRowsPlus,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseNb,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseDue,
        baseFind, baseSlot, baseOwed, baseEff,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockAt,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockOnTime,
        fun res final htake => ?_⟩
      obtain ⟨sf, takeFolded, obsSf⟩ := fold res final htake
      exact ⟨sf, takes_arrive_of_take_with_ce mem s sf now proto dg haddr hnet hbytes hsy hce_false
        (by simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using takeFolded) hunicast,
        obsSf⟩
  -- 2. Tick slot `at_` on `(start, startNow)` via `peerFin_due_tick_plus`.
  have hwakeStart : TcpEffect.tickWakeDue row (effNow start startNow) = true := by
    rw [effEq]; exact hdue
  obtain ⟨closed, after1, cT0, events1, cs1, hstep, htick, frame, curSlot, isClosed, stateOf,
      keptPlus, keptReads, keptRowsPlus, keptNb, keptDue, _, _, atTick, onTick⟩ :=
    peerFin_due_tick_plus startNow startRel startReads startRowsPlus startNb startDue startSlot hopen
      hwakeStart deferred
  let clockEvents1 : List (CallsEv Msg) :=
    if TcpLayerStepClock.clockAt startNow > start.clock then [.clockTick (TcpLayerStepClock.clockAt startNow).val]
    else []
  let fullEvents : List (CallsEv Msg) := prelude ++ (clockEvents1 ++ events1)
  have hnow1_t : (effNow start startNow).val = t := by
    rw [effEq]; exact TcpLayerTopTimersReset.effNow_eq_clock now hrel0.clock_inv
  have keptPlus' : TcpTopInvPlus mem laws config key after1 (l ++ fullEvents) h := by
    simpa only [fullEvents, List.append_assoc] using keptPlus
  have keptReads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ fullEvents)) cs1 := by
    simpa only [fullEvents, List.append_assoc] using keptReads
  have keptRowsPlus' : RowsInvPlus mem laws config key after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptRowsPlus
  have keptNb' : NotBeforeInv mem laws after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptNb
  have keptDue' : DueInv mem laws after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptDue
  have fullAt : r.At (effNow start startNow).val fullEvents := by
    intro ev0 hev0 at0 t0
    rcases List.mem_append.mp hev0 with hpre | htk
    · rw [hnow1_t]; exact startAt ev0 hpre at0 t0
    · exact atTick ev0 htk at0 t0
  have fullOnTime : OnTime r l fullEvents (effNow start startNow).val (effNow start startNow).val := by
    intro hrec_ok
    rw [hnow1_t] at hrec_ok ⊢
    have h1 := startOnTime hrec_ok
    have h2 := onTick (by rw [← hnow1_t] at h1; exact h1)
    rw [hnow1_t] at h2
    simpa only [fullEvents, List.append_assoc] using h2
  have startObserved : ∃ proto' dg' src' dst' decoded',
      b = .Upward (.Transport proto' dg') ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') ∧
      network_of src' dst' = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') ∧
      syns_of dg' = ok sy ∧ syn_ignored decoded'.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded'.fields.source_port decoded'.fields.destination_port = ok (some at_) ∧
      SlotSome mem start at_ row ∧ ce_of net dg' = ok ce :=
    ⟨proto, dg, src, dst, decoded, rfl, haddr, hnet, hbytes, hdec, hsy, hign, startFind, startSlot, hce⟩
  have startTarget : TargetsRow mem start b at_ row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
      startFind, startSlot, hfin⟩
  cases closed with
  | true =>
    have sFind_fn : ∀ proto' dg' src' dst' decoded',
        b = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
        network_of src' dst' = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
        Tcp.find_for mem s net decoded'.fields.source_port decoded'.fields.destination_port = ok (some at_) := by
      intro p' d' s' t' dec' hb' ha' hn' hd' hdec'
      injection hb' with hu; injection hu with hp hd; subst hp; subst hd
      rw [hdec] at hdec'; injection (ok_inj hdec') with hdd; subst hdd
      exact hfind
    exact arrive_open_tick_closed_plus hrel0 prepare offerRead hopen hunicast_fn sameOwedStart sFind_fn
      hslot startRel effEq startObserved startTarget publicRun hstep htick frame curSlot
      (isClosed.mp rfl) keptPlus' fullAt fullOnTime
      (fun defDue reached full proto' dg' net' bytes' decoded' seg' hb' hd' hdec' hseg' hnr' =>
        deferredControl defDue reached full proto' dg' net' bytes' decoded' seg' hb' hd' hdec' hseg' hnr')
  | false =>
    -- 3. Kept tick: derive `cT0.now = now1`, `cT0.ends = row.ends`, and `rowTick cT0 now1 = ok cT0`.
    have notClosed : cT0.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
    have curState : cT0.state = row.state := stateOf.resolve_right notClosed
    have hopen1 : IsOpenDataState cT0.state := by rw [curState]; exact hopen
    have h4tA : HasFourTuple row.state := open_data_has_four_tuple hopen
    have h4t1 : HasFourTuple cT0.state := open_data_has_four_tuple hopen1
    let now1 : U64 := effNow start startNow
    have hstepped : stepped start startNow = { start with clock := now1 } := by
      unfold stepped now1 effNow; split_ifs <;> rfl
    have hclk0 : Tcp.step_clock mem start startNow = ok (now1, { start with clock := now1 }) := by
      rw [hstep, hstepped]
    have htick0 : Tcp.tick_row_for_take mem { start with clock := now1 } at_ now1 = ok (false, after1) := by
      rw [← hstepped]; exact htick
    have hfind0 : Tcp.find_for mem { start with clock := now1 } net
        decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
      TcpLayerTopDataTake.find_for_congr mem start _ net _ _ rfl (fun _ => rfl) _ startFind
    have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
    have slotC : SlotSome mem (stepped start startNow) at_ row := by rw [hstepped]; exact startSlot
    obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start startNow).rows at_
    obtain ⟨-, -, -, hrC⟩ := slotC
    rw [hrC] at hreadC; obtain rfl := ok_inj hreadC
    have hwfA := slotWf_of_rowsInv startRowsPlus.1 startSlot
    have a17 := (hwfA.connected h4tA).config_valid
    have a18 := (hwfA.connected h4tA).estimate_bounded
    have a26 := (hwfA.connected h4tA).congestion_wf
    have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
        ≠ .SynReceived := (open_data_state_ne hopen).2.2.2.1
    have hwakeA := startNb.timers_wake_eq at_ row startSlot
    have hleA : row.now.val ≤ now1.val := by
      have h1 : row.now.val ≤ start.clock.val := startRel.clock_inv.row_now_le at_ row startSlot
      have h2 : now1.val = max (Machines.callTime startNow) start.clock.val := effNow_val start startNow
      omega
    have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
        ≤ now1.val := by
      show (if now1 > row.now then now1 else row.now).val ≤ now1.val
      by_cases hgt : now1 > row.now
      · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hgt, ↓reduceIte]; exact hleA
    have finiteWake : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val :=
      (TcpEffect.tickWakeDue_iff.mp hwakeStart).resolve_right (fun far =>
        Nat.lt_irrefl _ (far.1 ▸ (show now1.val < seq.FAR.val by
          rw [show now1 = effNow start startNow from rfl, effNow_val]
          exact startRel.clock_inv.call_max_lt_far startNow)))
    obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
      TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        now1 hnsA hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
    have ⟨hnow1, hends1, hrowTick1, hrtoFar1⟩ :
        cT0.now = now1 ∧ cT0.ends = row.ends ∧
        TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 ∧
        (now1 = seq.FAR → cT0.timers.retransmit = seq.FAR) := by
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl finiteWake, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start startNow) at_ now1 row cT backC hmutC hrun
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start startNow).rows at_ row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows at_ = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some cT)) at_ = ok (some cT)
        rw [hrdC]; simp
      have hcur : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows at_ = ok (some cT0) := by
        obtain ⟨_, _, _, hr⟩ := curSlot; exact hr
      rw [hrow1] at hcur; obtain rfl := Option.some.inj (ok_inj hcur)
      have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs startRel.clock_inv startRel.host_queue startRowsPlus.1 startNb startDue startSlot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs keptPlus'.toRel.clock_inv keptPlus'.toRel.host_queue keptRowsPlus'.1 keptNb' keptDue' curSlot) h4t1
      obtain ⟨hnow1', hset1, hka1⟩ := TcpLayerTopDataArriveDueKeep.tick_settles_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        cT now1 premA hopen hstepA hwakeA finiteWake htc curState
      have hfixed := TcpLayerTopDataArriveDueKeep.tick_fixed_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT now1 prem1 hopen1 hnow1' hset1 hka1
      exact ⟨hnow1', hendsT, TcpLayerTopDataCloseDueCompose.rowTick_of_tickRun_fixed
        _ _ _ _ cT now1 hnow1' hfixed, fun hn => far_of_not_reached hn hset1.2.2.2.1⟩
    -- 4. Establish `arrive_row_with` and `arrive_open_general_with` totality on `cT0`.
    obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
    obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ :=
      TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
    have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
    have hwf1 := slotWf_of_rowsInv keptRowsPlus'.1 curSlot
    have hsound1 := keptRowsPlus'.1.cold_mask_sound _ _ curSlot
    obtain ⟨inc1, hlast1, hmatch1, _⟩ := ((keptRowsPlus'.1.slot_wf at_ cT0 curSlot).connected h4t1).matched
    have hst6 := open_data_state6 (st := cT0.state) hopen1
    have hco1 : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc1.agreed inc1.proto :=
      hmatch1.crossing_offers h4t1
    obtain ⟨rs1, env1⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot keptRowsPlus'.1 curSlot hst6 hmatch1
      (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers keptRowsPlus'.1 keptReads'
        curSlot hst6 hlast1 hmatch1 hco1)
    have hsyn_est1 := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows keptRowsPlus'.1 curSlot
    have hcT0_now_eq : ({ cT0 with now := now1 } : conn.Conn Bf Rn) = cT0 := by
      cases cT0; subst hnow1; rfl
    obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
      decoded.fields.source_port decoded.fields.destination_port
    have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 cT0 after1.key decoded sg bytes net decoded.fields.source_port
      decoded.fields.destination_port ce now1 ends hrowTick1
      (open_data_open_with_state hopen1) hends
    obtain ⟨final, hopen_with, hrun⟩ :=
      arrive_open_with_open_data_reduce_and_total cT0 decoded sg bytes ends ce now1
        hopen1 (by rw [hcT0_now_eq]; exact hwf1) (by rw [hcT0_now_eq]; exact hsound1)
        (by rw [hcT0_now_eq]; exact env1) (by rw [hcT0_now_eq]; exact hsyn_est1)
        (by omega) (by omega)
    rw [hcT0_now_eq] at hopen_with
    have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce now1 =
          ok (.None, final) := by
      rw [hrow_arr]; exact hopen_with
    have hrun_cT0 : arrive.Conn.arrive_open_general_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT0 sg bytes (runSack cT0 decoded sg (dgCeBit dg))
        (runSackLen cT0 decoded sg (dgCeBit dg))
        (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
          ok (arrive.Reply.None, final) := by
      simpa only [TcpLayerTopCloseArriveClosingGo.CloseRun, hcT0_now_eq, ce] using hrun
    -- 5. Run unified classified open-data step on `(after1, cT0)`.
    obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem start net decoded.fields.source_port
      decoded.fields.destination_port at_ row startFind startSlot h4tA
    rw [← hends1] at hdp_eq hsp_eq hnet_m
    obtain ⟨rows_final, es, hcnt_f, hat_f, hother_f, hst_disj, hRel', hAt', hOT', hStep'⟩ :=
      openData_classified_step_records (hasFin := hasFin) now1 b keptPlus'.toRel keptReads'
        keptRowsPlus'.1 keptNb' keptDue' keptRowsPlus'.2 curSlot hopen1 hclk1 hnow1 hrtoFar1 rfl
        haddr hnet hbytes hdec hseg hsy hign hunicast hdp_eq hsp_eq hnet_m hfin hrun_cT0
        quietGo peerFinGo @goRecords
    -- 6. Execute `Tcp.take_general` after kept tick, compose via `publicRun` + `compose_arriveOblPlus_after_events`.
    have ⟨rows_take, htake, hcount_t, hrow_t, hother_t⟩ :
        ∃ rows_take,
          Tcp.take_general mem start net bytes sy ce startNow = ok (.Row at_, { after1 with
            rows := rows_take
            reports_owed := final.reports.pending || after1.reports_owed }) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_take =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after1.rows ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take at_ = ok (some final) ∧
          (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows j) := by
      rcases hst_disj with hcl | hlive
      · exact take_general_open_after_kept_tick_closed mem laws start net bytes sy ce startNow now1
          hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr hcl
      · exact take_general_open_after_kept_tick_row mem laws start net bytes sy ce startNow now1
          hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr hlive
    let afterP : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_take
      reports_owed := final.reports.pending || after1.reports_owed }
    let s' : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := final.reports.pending || after1.reports_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount_t.trans hcnt_f.symm, fun j => ?_⟩
      by_cases hj : j = at_
      · subst hj; rw [hrow_t, hat_f]
      · rw [hother_t j hj, hother_f j hj]
    obtain ⟨sf, arrived, obsSf⟩ := publicRun _ afterP htake
    have obsTotal :=
      tcpObsEq_trans obsSf hobs'
    have hplusS' : TcpTopInvPlus mem laws config key s' ((l ++ fullEvents) ++ es)
        (h ++ .below b :: answer .Done) :=
      TcpTopInvPlus.of_step hRel' hStep' keptRowsPlus'.2
    exact compose_arriveOblPlus_after_events now now1 b hnow1_t fullAt fullOnTime
      arrived obsTotal hplusS' hAt' hOT'

end QuietAndDueOpenData

section ResidualsAndEntry

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Drop-in `openData` matched-arrival leaf over `TcpTopInvPlus`:**
the open-data leaf of `TcpLayerTopRowsInvPlusArrive.recordsPreserved_arrive_of_leaves`. -/
theorem arrive_openData_plus
    (res : OpenDataArriveResidual mem laws config key)
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (deferred : TickDeferredPlusReceipt laws config key)
    (quietGo : DataQuietGoPlusStep)
    (peerFinGo : PeerFinGoPlusStep)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key s l h)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (hslot : SlotSome mem s slot row)
    (hopen : IsOpenDataState row.state) :
    ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let hasFin : Bool := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  by_cases hq : TcpEffect.tickWakeDue row (arrivalClock s now) ≠ true
  · have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind, hslot, rfl⟩
    exact openData_quiet_arrive_plus now (.Upward (.Transport proto dg)) H target hopen hq
      quietGo peerFinGo (@OpenDataArriveResidual.goRecords M Bf Rn Rw Ow mem laws config key res)
  · have hdue : TcpEffect.tickWakeDue row (effNow s now) = true := by
      rw [← TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow]
      exact Classical.not_not.mp hq
    obtain ⟨cs, reads, rowsPlus, _, _⟩ := H.witness
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind, hslot, rfl⟩
    have four : HasFourTuple row.state := by
      cases hs : row.state <;> rw [hs] at hopen <;> trivial
    have live : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait := by
      refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;> rw [h0] at hopen <;> exact hopen
    have unheldDeferred : SlotSome mem s slot row → ∀ inc,
        (cs (slotRecordId slot row)).getLast? = some inc →
        HasFourTuple row.state → row.send.una = row.send.max →
        row.timers.retransmit ≠ seq.FAR → row.ecn.timer_hold = false →
        row.retrans.first_handoff = .Deferred :=
      fun slot0 _ last four0 idle armed hold =>
        ((rowsPlus.recovery slot0 last).deferred_origin four0).unheld_deferred live.1 live.2.1
          live.2.2 idle armed hold
    exact openData_due_arrive_plus now proto dg src dst net bytes decoded sy slot row hasFin
      H haddr hnet hbytes hdec hunicast hsy hign hfind hslot hopen rfl hdue
      (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
        now H.toRel pos (prepareTotal now H))
      (fun _ => deferred)
      (fun defDue _ _ =>
        TcpLayerTopCloseArriveDeferredControl.fourTuple_deferred_controlOnly_of_plus reads rowsPlus
          unheldDeferred target four defDue)
      quietGo peerFinGo (@OpenDataArriveResidual.goRecords M Bf Rn Rw Ow mem laws config key res)

end ResidualsAndEntry

#print axioms openData_classified_step_records
#print axioms finish_open_due_listener_accept_plus
#print axioms finish_after_closing_tick_listener_plus
#print axioms finish_open_after_closing_tick_plus
#print axioms arrive_open_tick_closed_plus
#print axioms openData_quiet_arrive_plus
#print axioms openData_due_arrive_plus
#print axioms arrive_openData_plus

end TcpLayerTopRowsInvPlusArriveOpenData
