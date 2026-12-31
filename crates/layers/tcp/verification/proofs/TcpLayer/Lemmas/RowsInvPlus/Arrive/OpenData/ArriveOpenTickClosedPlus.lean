import TcpLayer.Top.Join.SegmentRoute
import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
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
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueListenerResetPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueListenerAcceptPlus
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import TcpLayer.Lemmas.Handshake.Cookie.Path2.WrapPlus
import TcpLayer.Lemmas.Close.Arrive.Tw.Leaves.DispatchListenerAfterTimeout
import TcpLayer.Lemmas.RowsInvPlus.Arrive.AfterTickNoRowObs
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Effect.Conn.V6Arrival
import TcpLayer.Lemmas.Dispatch.FreeKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRtoOk (TickHeldDeferred DeferredDeadlineDue)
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
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue idle_close_control_guard tick_closes)
open TcpLayerTopCloseArriveOpenDueClose (due_controlOnly open_after_closing_tick_lookup)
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
    {seg : arrive.Seg} {sy : Syns} {traffic : U8}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (offerRead : OfferTimestampsRead deviceMtu laws)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (mark : dg.traffic_class = traffic)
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
    (slot : SlotSome mem after index listener) (listens : listener.state = .Listen)
    (sameOwed : after.owed = s.owed) (sameLen : after.owed_len = s.owed_len)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, TcpEffect.takeGeneral mem starting net bytes sy traffic startNow deviceMtu = ok (r, final) →
      ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final)
    (offeredControl : s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem starting clock (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
  have resume (r native) (run : TcpEffect.takeGeneral mem starting net bytes sy traffic startNow deviceMtu = ok (r, native)) :
      ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := native.flows } native ∧ TcpLayerTopJoin.RowsKept mem after sf fun _ => True := by
    obtain ⟨sf, arrived, obs⟩ := publicRun r native run
    exact ⟨sf, arrived, obs, keep_observed_rows
      (TcpLayerTopJoin.rowsKept_after_take_tick laws advance decode segment admitted find tick run) obs⟩
  have seat : TcpLayerCookieListenSplit.CookieSeatStep cookieKey deviceMtu := TcpLayerCookieCompose.cookieSeatStep
  -- The confirm hook on the listener the second lookup named, before any arm
  -- (`lib.rs` runs it before the owed-ring check): seated, or quiet.
  rcases TcpLayerCookieListenSplit.confirm_cases laws (mtu := deviceMtu) (net := net) (decoded := decoded) (sg := seg) (syns := sy)
      (eff := clock) (by obtain ⟨_, _, _, read⟩ := slot; exact read) with quiet | seated
  rotate_left
  · obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
    exact TcpLayerCookieListenSplit.arriveOblPlus_of_seatOut
      (TcpLayerCookieListenSplit.seatOut_of_datagram (v6ev := v6ev) (traffic := traffic) seat addresses network data syns
        decode segment admitted unicast advance (.moved find tick next) slot listens
        (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next) clockAfter
        prior.toRel reads0 rows0 nb0 due0 seated)
      rec0 clockBefore priorAt priorOnTime resume
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]; exact full
  have atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events := by
    rw [← clockBefore]; exact priorAt
  have onNow : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← clockBefore]; exact priorOnTime
  have answers : FreeToAnswer mem after (.Upward (.Transport proto dg)) := by
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((step_clock_eq mem starting startNow).symm.trans advance)
    exact free.after_step laws tick
  exact TcpLayerTopCloseArriveTwLeaves.dispatch_listener_after_timeout (deviceMtu := deviceMtu)
    startNow clock sy traffic advance decode segment admitted find tick next slot listens
    prior.clock_inv.owed_len_le
    (fun ignore => finish_open_due_listener_ignored_plus now clock startNow proto dg
        addresses network data syns decode segment admitted unicast advance find tick
        next slot listens ignore clockAfter clockBefore prior priorAt priorOnTime resume)
    (fun noRst full take => by
      obtain ⟨sf, arrived, obs, _⟩ := resume _ _ take
      exact finish_open_due_untaken_plus now _ rel (fullBefore full) prepare
        (offeredControl (fullBefore full) (by simp [noRst])) arrived obs prior atNow onNow)
    (fun noRst ackSet room => finish_open_due_listener_reset_ack_plus (v6ev := v6ev) now clock startNow proto dg
        addresses network data syns mark decode segment admitted unicast advance find tick
        next slot listens noRst ackSet room clockAfter clockBefore prior priorAt priorOnTime resume)
    (fun noRst noAck synSet noFin usable => finish_open_due_listener_accept_plus (v6ev := v6ev) now clock startNow
          proto dg addresses network data syns decode segment admitted unicast advance find tick
          next slot listens noRst noAck synSet noFin usable clockAfter clockBefore prior priorAt
          priorOnTime resume)
    (fun noRst noAck synSet noFin rejected room => finish_open_due_listener_zero_mss_plus (v6ev := v6ev) offerRead
      now clock startNow proto dg addresses network data syns mark decode segment admitted unicast
      advance find tick next slot listens noRst noAck synSet noFin rejected room clockAfter
      clockBefore prior priorAt priorOnTime resume)
    quiet

/-- Complete post-closing-tick `ArriveOblPlus` dispatcher covering all 8 second-lookup arms
(listener ignored, listener full-queue untaken, listener ACK reset, listener zero-MSS SYN reset,
listener usable-MSS SYN accept, closed-port full-queue untaken, closed-port `<RST>` drop, and
closed-port non-`<RST>` reset), generalized over `start` / `startNow` / `TcpObsEq` and the start
log so it serves both `TcpEffect.ceOf traffic = true` and `TcpEffect.ceOf traffic = false` (`take_route` + `fold`)
identically and any
four-tuple row whose tick closed it (open-data, `CLOSING`, `LAST-ACK`). -/
theorem finish_open_after_closing_tick_plus
    {s start after : Tcp M Bf Rn Rw Ow} {l events L0 : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow : U64} {b : Bl}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {traffic : U8}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (offerRead : OfferTimestampsRead deviceMtu laws)
    (four : HasFourTuple row.state)
    (unicast : DestinationUnicast b)
    (sameOwedStart : start.owed = s.owed ∧ start.owed_len = s.owed_len)
    (startRel : TcpTopRel mem laws config key cookieKey deviceMtu start L0 h)
    (clockMatch : (effNow start startNow).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem start i row ∧ dg.traffic_class = traffic)
    (startTarget : TargetsRow mem start b i row hasFin)
    (publicRun : ∀ r final, TcpEffect.takeGeneral mem start net bytes sy traffic startNow deviceMtu = ok (r, final) →
      ∃ sf, Tcp.arrive_ready mem s now b = ok (.Done, sf) ∧ TcpObsEq mem { sf with flows := final.flows } final)
    (step : Tcp.step_clock mem start startNow = ok (effNow start startNow, stepped start startNow))
    (tick : Tcp.tick_row_for_take mem (stepped start startNow) i (effNow start startNow) = ok (true, after))
    (frame : TickFrame mem (stepped start startNow) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow start startNow).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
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
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem start (effNow start startNow) b := by assumption) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length)) s l h now b := by
  have v6b := v6ev
  clear v6ev
  have v6ev : TcpEffect.V6Device net deviceMtu := by
    obtain ⟨proto, dg, src, dst, _, input, addresses, network, _⟩ := observed
    subst input
    exact TcpEffect.v6Device_of_arrival v6b addresses network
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
  have atTime' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events := by
    rw [← clockMatch]; exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← clockMatch]; exact onTime
  rcases lookup with ⟨index, listener, _, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset⟩
  · exact finish_after_closing_tick_listener_plus (v6ev := v6ev) now (effNow start startNow) startNow proto dg
      rel prepare offerRead addresses network data syns hce decode segment keepSeg broadcastFree
      step findStepped tick found slot listening sameOwed sameLen clockAfter clockMatch kept
      atTime onTime publicRun
      (fun full noRst => controlOf proto dg src dst decoded seg inputEq addresses network data
        decode segment full noRst)
  · have answers := free.after_step laws tick
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · have resume (r next) (run : TcpEffect.takeGeneral mem after net bytes sy traffic (effNow start startNow)
          deviceMtu = ok (r, next)) :
          ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
            TcpObsEq mem { sf with flows := next.flows } next := by
        apply publicRun r next; rw [restart traffic (.inl resetFlag)]; exact run
      refine TcpLayerTopRowsInvPlusArrive.finish_after_tick_no_row_plus_obs now (effNow start startNow)
        proto dg addresses network data decode syns hce keep broadcastFree unmatched clockAfter
        clockMatch kept atTime onTime resume fun full => ?_
      have fs := fullBefore (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact full))
      refine ⟨prepare ?_, controlOf proto dg src dst decoded seg inputEq addresses network data
        decode segment fs resetFlag⟩
      rw [fs, Slice.len_val]; exact rel.clock_inv.owed_cap_pos
    · obtain ⟨owed, view, raw⟩ := receiveReset traffic resetFlag
      obtain ⟨sf, arrived, obs⟩ := publicRun .Closed { after with owed := owed } raw
      exact finish_open_due_closed_rst_plus now (effNow start startNow) proto dg addresses network data
        decode segment broadcastFree resetFlag unmatched view clockAfter clockMatch kept atTime onTime
        arrived obs

/-- **`ArriveOblPlus` for a due open-data arrival whose `tick_row_for_take` closed slot `i`.**
Discharges `controlOnly` for idle closes and outstanding-R2 aborts via `due_controlOnly`,
delegating only deferred-R2 aborts on a full reset ring to `deferredControl`. -/
theorem arrive_open_tick_closed_plus
    {s start after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {now startNow : U64} {b : Bl} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row current : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {traffic : U8}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (offerRead : OfferTimestampsRead deviceMtu laws)
    (openRow : IsOpenDataState row.state)
    (unicast : DestinationUnicast b)
    (sameOwedStart : start.owed = s.owed ∧ start.owed_len = s.owed_len)
    (startFrame : TcpLayerTopJoin.ReadsAs mem s.rows start.rows)
    (sFind : ∀ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (sSlot : SlotSome mem s i row)
    (sReads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (sRecords : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (sTarget : TargetsRow mem s b i row hasFin)
    (startRel : TcpTopRel mem laws config key cookieKey deviceMtu start
        (l ++ (if TcpEffect.ceOf traffic then [] else
        [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)])) h)
    (effEq : effNow start startNow = effNow s now)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem start i row ∧ dg.traffic_class = traffic)
    (startTarget : TargetsRow mem start b i row hasFin)
    (publicRun : ∀ r final, TcpEffect.takeGeneral mem start net bytes sy traffic startNow deviceMtu = ok (r, final) →
      ∃ sf, Tcp.arrive_ready mem s now b = ok (.Done, sf) ∧ TcpObsEq mem { sf with flows := final.flows } final)
    (step : Tcp.step_clock mem start startNow = ok (effNow start startNow, stepped start startNow))
    (tick : Tcp.tick_row_for_take mem (stepped start startNow) i (effNow start startNow) = ok (true, after))
    (frame : TickFrame mem (stepped start startNow) after i)
    (currentSlot : SlotSome mem after i current)
    (closed : current.state = .Closed)
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (atTime : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow start startNow).val events)
    (onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow start startNow).val (effNow start startNow).val)
    (finPast : TcpLayerTopRowReads.FinPastIss row)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))))
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem start (effNow start startNow) b := by assumption) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  have v6b := v6ev
  clear v6ev
  have v6ev : TcpEffect.V6Device net deviceMtu := by
    obtain ⟨proto, dg, src, dst, _, input, addresses, network, _⟩ := observed
    subst input
    exact TcpEffect.v6Device_of_arrival v6b addresses network
  have four : HasFourTuple row.state := open_data_has_four_tuple openRow
  have ⟨_, _, _, _, dec_obs, _, _, _, _, dec0, _, _, _, startSlot, _⟩ := observed
  obtain ⟨_, reads, startRows, notBefore, dueBefore⟩ := startRel.witness
  obtain ⟨_, sameRows, _, _, steppedRel, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads startNow startRel reads startRows notBefore dueBefore
  have steppedSlot : SlotSome mem (stepped start startNow) i row := by
    unfold SlotSome; rw [show (stepped start startNow).rows = start.rows from sameRows]; exact startSlot
  have notTw : row.state ≠ .TimeWait := fun waiting => by rw [waiting] at openRow; exact openRow
  have closes := tick_closes steppedRel (stepped_clock start startNow) steppedSlot four notTw tick
  rw [effEq] at closes
  have clockMatch : (effNow start startNow).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    rw [effEq]; exact TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have untouched j old (other : j ≠ i) (earlier : SlotSome mem s j old) : SlotSome mem after j old := by
    apply (frame.slotSome_iff_of_ne other).2
    simpa only [SlotSome, sameRows, startFrame.1, startFrame.2] using earlier
  refine TcpLayerTopArriveOver.ArriveOblOver.mono
    (fun _ _ _ step => ⟨step.1, step.2.after_closed_tick currentSlot closed untouched⟩)
    (finish_open_after_closing_tick_plus (v6ev := v6b) rel prepare offerRead four unicast sameOwedStart
      startRel clockMatch observed startTarget publicRun step tick frame currentSlot closed kept
      atTime onTime ?_)
  intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' full noRst'
  have sameDecoded : dec_obs = decoded' := by
    injection (ok_inj (dec0.symm.trans dec'))
  subst decoded'
  have control := fun guard => due_controlOnly (h := h) (proto := proto') rel four guard
    addr' net' data' dec0 segOf'
    (sFind proto' dg' src' dst' dec_obs input' addr' net' data' dec0) sSlot noRst'
  rcases closes with orphan | idle | outstanding | defDue | unanswered
  · obtain ⟨owner, waiting, _⟩ := TcpEffect.isFinWait2Due_iff.mp orphan
    exact control (.inr (.inl ⟨owner, waiting⟩))
  · rcases idle_close_control_guard rel sSlot four notTw idle with
      outstanding | waiting | keepAlive | unanswered
    · exact control (.inl (.inl outstanding))
    · exact TcpLayerTopCloseArriveDeferredControl.fourTuple_handoff_controlOnly
        sReads sRecords sTarget four waiting proto' dg' net bytes dec_obs seg'
        input' data' dec' segOf' noRst'
    · exact control (.inl (.inr keepAlive))
    · exact control (.inr (.inr ⟨unanswered, notTw, finPast⟩))
  · exact control (Or.inl (Or.inl outstanding))
  · exact deferredControl defDue full proto' dg' net bytes dec_obs seg' input' data' dec' segOf' noRst'
  · exact control (Or.inr (Or.inr ⟨unanswered, notTw, finPast⟩))

#print axioms finish_after_closing_tick_listener_plus
#print axioms finish_open_after_closing_tick_plus
#print axioms arrive_open_tick_closed_plus

end TcpLayerTopRowsInvPlusArriveOpenData
