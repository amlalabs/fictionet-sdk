import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Lemmas.Handshake.Listen.Still
import TcpLayer.Lemmas.Handshake.Listen.RowReadsMtu
import TcpLayer.Lemmas.Handshake.Listen.MappedAfterTimeout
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
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.ConfirmQuiet
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take
import TcpLayer.Lemmas.Handshake.Cookie.Path2.WrapPlus
import TcpLayer.Lemmas.Handshake.Listen.UntakenMtu
import TcpLayer.Lemmas.Handshake.Listen.TakeOutMtu
import TcpLayer.Lemmas.Handshake.Cookie.ListenMtu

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
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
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
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce startNow deviceMtu = ok (r, final) →
      ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final ∧ TcpLayerTopJoin.RowsKept mem after sf)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
  have seat : TcpLayerCookieListenSplit.CookieSeatStep cookieKey deviceMtu := TcpLayerCookieCompose.cookieSeatStep
  -- The confirm hook on the listener the second lookup named: seated, or quiet.
  rcases TcpLayerCookieListenSplit.confirm_cases_with_mtu laws (mtu := deviceMtu) (net := net) (decoded := decoded) (sg := seg) (syns := sy)
      (eff := clock) (by obtain ⟨_, _, _, read⟩ := slot; exact read) with quiet | seated
  rotate_left
  · obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
    exact TcpLayerCookieListenSplit.arriveOblPlus_of_seatOut
      (TcpLayerCookieListenSplit.seatOut_of_datagram (v6ev := v6ev) (ce := ce) seat addresses network data syns
        decode segment admitted unicast advance (.moved find tick next) slot listens
        (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next) clockAfter
        prior.toRel reads0 rows0 nb0 due0 seated)
      rec0 clockBefore priorAt priorOnTime publicRun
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
  -- The run at the device MTU: the listener's reset to an ACK reads no MTU.
  have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (sy := sy) (ce := ce)
    (wr := true) advance decode segment admitted (.moved find tick next) quiet stamps mutate
    (by rw [show row.incarnation.state = .Listen from listens]; exact conn.State.noConfusion) readEnds
    (fun full => (roomNe full).elim) (fun full => (roomNe full).elim)
  let ready : conn.Conn Bf Rn := { row with now := clock }
  have answered : arrive_row_with bR bM eR eM row after.key after.micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock =
        ok (.Reset seg.ack, ready) := by
    exact TcpLayerListenMtu.listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime (TcpLayerListenMtu.listener_still (row := row) rows0 slot listens)
      ((listen_spec bR bM eR eM ready after.key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted seg ends clock).2.1 noRst (bne_iff_ne.mpr ackSet))
  have reportsKeep : (ready.reports.pending || after.reports_owed) = after.reports_owed := by
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]; rfl
    · exact Bool.or_true _
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some ready), reports_owed := ready.reports.pending || after.reports_owed }
  obtain ⟨final, enqueue, finalRows, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queued⟩ :=
    owe_with_ts_spec_full laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.Reset seg.ack) 0#u8 none present 0#u32 echo
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun state => absurd listens state.2⟩
  have answeredMtu : arrive_row_with_mtu bR bM eR eM row after.key after.micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock
      deviceMtu = ok (.Reset seg.ack, ready) := by
    rw [TcpLayerCookieListenMtu.arrive_row_with_mtu_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ deviceMtu 0#u32
      (.inr (.inl (bne_iff_ne.mpr ackSet)))]
    exact answered
  have run : Tcp.take_general_with_mtu mem starting net bytes sy ce startNow deviceMtu = ok (.Row index, final) :=
    (take.2 (fun full => roomNe full.1) (.Reset seg.ack) ready ready 0#u8 none answeredMtu
      (TcpEffect.settle_taken_syn_same (.inr (TcpEffect.synUnsent_listen listens))) marks).2 final
      (by intro impossible; cases impossible)
      (by unfold TcpLayerTopCloseSpec.resetTimestampValue
          rw [show ready.incarnation.state = .Listen from listens]
          exact enqueue)
  obtain ⟨sf, arrived, obs, rowsKept⟩ := publicRun _ _ run
  have finalClock : final.clock = clock := (owe_with_ts_clock enqueue).trans clockAfter
  obtain ⟨finalLen, finalOld, item, finalNew, itemEnds, itemTos, itemHop, _, _, _, itemMss, itemReply⟩ :=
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
  have suffixClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue :))
    (hs'_ck := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show final.cookies = after.cookies
      rw [h])
    (hs'_am := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show final.cookie_ack_mtu = after.cookie_ack_mtu
      rw [h]) (hs'_dev := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show final.device_mtu = after.device_mtu
      rw [h])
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
  have rec2 : RecordsInv deviceMtu laws final cs0 :=
    recordsInv_step rec0 hcnt hother (fun _ _ => rfl) slot hat
      (fun _ => LastRecords.of_not_four (by change ¬ HasFourTuple row.state; rw [listens]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key cookieKey deviceMtu final (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.only_logged, rel2.opened⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events_with now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime
    ⟨rowsKept, TcpLayerTopJoin.RetiresWaits.of_slot_stable slot (obs.2.1.trans hcnt) ((obs.2.2 index).trans hat)
      (fun j other => (obs.2.2 j).trans (hother j other)) rfl⟩

/-- Second-lookup listener zero-MSS SYN reset arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_zero_mss_plus
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (offerRead : OfferTimestampsRead deviceMtu laws)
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
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce startNow deviceMtu = ok (r, final) →
      ∃ sf, Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final ∧ TcpLayerTopJoin.RowsKept mem after sf)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
  by_cases hmap : TcpEffect.mappedOf net = true
  · obtain ⟨cs0, reads0, rows0, nb0, due0, rec0⟩ := prior.witness_records
    obtain ⟨final, suffix, run, related, atTime, onTime, records, stable⟩ :=
      TcpLayerListenMappedAfterTimeout.listener_mapped_run_after_timeout startNow clock proto dg addresses network
        data syns decode segment admitted unicast advance find tick next slot listens noRst noAck synSet noFin
        hmap (.inl room) clockAfter prior.toRel reads0 rows0 nb0 due0
    obtain ⟨final', arrived, obs, rowsKept⟩ := publicRun _ final run
    exact compose_arriveOblPlus_after_events_with now clock _ clockBefore priorAt priorOnTime
      arrived obs (TcpTopInvPlus.of_step related records rec0) atTime onTime
      ⟨rowsKept, retiresWaits_of_observed_markers stable obs⟩
  have unmapped : TcpEffect.mappedOf net = false := by simpa using hmap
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
      unfold openedPassively
      exact beq_iff_eq.mpr logListens.1.1.1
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
  have quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after index net decoded seg sy clock deviceMtu = ok after :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem readRow
      (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck)))
  obtain ⟨final, listener, answerAck, item, taken, finalRows, _, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    acceptedRow, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    take_listener_zero_mss_with_room laws starting after net unmapped bytes
      sy ce startNow clock decoded seg wireSegment index row back ends present echo
      (fun _ _ atRow => TcpLayerListenMtu.run_of_lookup_with_mtu mem advance decode segment admitted
        (.moved find tick next) quiet atRow) stampMarks mutate readEnds room
      prior.clock_inv.owed_cap_ok prior.clock_inv.owed_start_lt localTime wakeFar listens rowOpen
      ordinary rejected stamps wireFlags sequenceWire textWire textBound wireRst wireNoAck wireSyn wireNoFin
  obtain ⟨sf, arrived, obs, rowsKept⟩ := publicRun _ _ taken
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some listener), reports_owed := listener.reports.pending || after.reports_owed }
  obtain ⟨queued, enqueueRun, _, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queuedMarks⟩ :=
    owe_with_ts_spec_full laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have queuedEq := ok_inj (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨finalLen, finalOld, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, itemMss, _⟩ :=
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
  have suffixClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; clock_max
  obtain ⟨baseRel, atTime, onTime, reads1, rowsBase, nbBase, dueBase⟩ := step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    (hs'_gen := (TcpLayerGeneration.owe_with_ts_generation enqueue :))
    (hs'_ck := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show final.cookies = after.cookies
      rw [h])
    (hs'_am := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show final.cookie_ack_mtu = after.cookie_ack_mtu
      rw [h]) (hs'_dev := by
      obtain ⟨_, _, _, h⟩ := TcpEffect.owe_with_ts_frame mem enqueue
      show final.device_mtu = after.device_mtu
      rw [h])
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
          noSynDiscard notGroup wireSyn wireRst wireNoFin exactReset
          (TcpLayerTopHandshakeArriveListenSyn.mmsSAtOpen_of_network _ _ _ network)⟩)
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
  have rec2 : RecordsInv deviceMtu laws final cs0 :=
    recordsInv_step rec0 replaced.count replaced.other (fun _ _ => rfl) slot replaced.at_row
      (fun _ => LastRecords.of_not_four (by rw [listenerSt]; exact id))
  have hplus2 : TcpTopInvPlus mem laws config key cookieKey deviceMtu final (log ++ [ev])
      (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
    ⟨rel2.kept, rel2.clock_inv, rel2.host_queue,
     ⟨cs0, reads1, ⟨rows2, rec2⟩, nb2, due2⟩,
     rel2.only_logged, rel2.opened⟩
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events_with now clock _ clockBefore priorAt priorOnTime
    arrived obs hplus2 atTime onTime
    ⟨rowsKept, TcpLayerTopJoin.RetiresWaits.of_listener_action slot
      (fun j other => (obs.2.2 j).trans (replaced.other j other))
      (.inl ⟨t, arriving, reply, replyBytes, List.mem_append_right _ List.mem_cons_self⟩)⟩

#print axioms finish_open_due_listener_reset_ack_plus
#print axioms finish_open_due_listener_zero_mss_plus

end TcpLayerTopRowsInvPlusArriveOpenData
