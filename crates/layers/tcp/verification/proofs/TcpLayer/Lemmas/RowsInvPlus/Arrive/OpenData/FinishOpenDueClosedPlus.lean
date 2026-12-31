import TcpLayer.Top.Join.WaitersHeld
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
import TcpLayer.Lemmas.Handshake.Listen.Still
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
import TcpLayer.Lemmas.Data.Take.Predicted
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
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
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.NoKey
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
open TcpLayerTopCloseArriveUntaken (arrive_ready_of_take_with_ce decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked take_general_open_ticked_closed fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (take_general_open_after_kept_tick_row
  take_general_open_after_kept_tick_closed)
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
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (rstFlag : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (view : (owedLaw laws).view owed = (owedLaw laws).view after.owed)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    {sf : Tcp M Bf Rn Rw Ow}
    (arrived : Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf))
    (obs : TcpObsEq mem { sf with flows := ({ after with owed := owed } : Tcp M Bf Rn Rw Ow).flows }
      { after with owed := owed }) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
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
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs0 (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu after cs0 (l ++ events) →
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
  have suffixClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock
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
  have hplus2 : TcpTopInvPlus mem laws config key cookieKey deviceMtu { after with owed := owed } (log ++ [.host he])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec0⟩, nb2, due2⟩,
     rel2.only_logged, rel2.opened⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events_with now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime
    ⟨keep_observed_rows (.of_rows (before := after) (after := { after with owed := owed }) rfl) obs,
      retiresWaits_of_observed_markers
        (.of_rows (before := after) (after := { after with owed := owed }) (fun _ _ => rfl) rfl) obs⟩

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
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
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
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce startNow deviceMtu =
        ok (r, final) →
      ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final ∧ TcpLayerTopJoin.RowsKept mem after sf) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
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
  have ignores (mmsS : Nat) (offer : Bool) : ListenOk mmsS offer arriving.arrival .ignore true := by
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
    mem laws starting clocked after net bytes sy ce startNow clock deviceMtu decoded seg initial index row ends
    advance decode segment admitted find tick next readEnds slot listens wakeFar localTime
    (TcpLayerListenMtu.listener_still rows0 slot listens) ignore
  let final : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some { row with now := clock }),
                 reports_owed := row.reports.pending || after.reports_owed }
  obtain ⟨sf, arrived, obs, rowsKept⟩ := publicRun _ final raw
  have reportsKeep : (row.reports.pending || after.reports_owed) = after.reports_owed := by
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let log := l ++ events
  have suffixClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock
  let he : HostEv Msg := .listen t (slotRecordId index row) arriving none
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_non_conn_with_rec_with
    (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock he prior.toRel effective (fun _ _ hc => by simp [he] at hc) rfl rfl
    (fun cs1 reads1 rows1 => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads1 rows1 slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)
      obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      exact ⟨inputLocal, accepted, trivial, awaits, routes, holds, ignores _ _⟩)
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
  have rec2 : RecordsInv deviceMtu laws final cs0 :=
    recordsInv_step rec0 sameCount hother (fun _ _ => rfl) slot hat
      (fun _ => LastRecords.of_not_four (by change ¬ HasFourTuple row.state; rw [listens]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key cookieKey deviceMtu final (log ++ [.host he])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.only_logged, rel2.opened⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events_with now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime
    ⟨rowsKept, TcpLayerTopJoin.RetiresWaits.of_slot_stable slot (obs.2.1.trans sameCount) ((obs.2.2 index).trans hat)
      (fun j other => (obs.2.2 j).trans (hother j other)) rfl⟩

#print axioms finish_open_due_closed_rst_plus
#print axioms finish_open_due_listener_ignored_plus

end TcpLayerTopRowsInvPlusArriveOpenData
