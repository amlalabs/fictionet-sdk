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
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.ConfirmQuiet
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take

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

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Second-lookup listener usable-MSS SYN accept arm over `TcpTopInvPlus`. -/
theorem finish_open_due_listener_accept_plus [noCookie : NoCookieKey cookieKey]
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
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopInvPlus mem laws config key cookieKey after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce startNow = ok (r, final) →
      ∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
        TcpObsEq mem { sf with flows := final.flows } final) :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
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
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock =
        ok (.None, stamped) :=
    (listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime).trans listened
  have quietReset : Tcp.row_would_owe_reset mem after index seg = ok false := by
    rw [TcpLayerRowWouldOweReset.listen_eq mem readRow listens noRst, noAck]; simp
  have quietOpening : Tcp.listen_syn_would_owe_reset mem after index seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index row seg decoded.options.mss
      readRow listens, usableStampMss, Bool.and_false, Bool.false_and]
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have quiet : cookie.Tcp.open_cookie_listener mem after index net decoded seg sy clock 0#u32 = ok after :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem readRow
      (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck)))
  have take := TcpLayerCookieListenSplit.takeOut_of_lookup mem laws (sy := sy) (ce := ce)
    (wr := false) advance decode segment admitted (.moved find tick next) quiet stampMarks mutate
    (fun tw => by cases listens.symm.trans tw) readEnds (fun _ => quietReset) (fun _ => quietOpening)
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
      obtain ⟨base2, obsB, foldB⟩ := TcpLayerTopDataTakeFast.take_route
        (noKey := (TcpLayerTopInv.ClockInv.cookies_none_of prior.toRel.clock_inv rfl :)) rows0 nb0 prior.host_queue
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
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row1 seg) clock =
        ok (.None, stamped) := by
    rw [hkeyB]
    exact (listener_row_reads bR bM eR eM row1 after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar (Nat.le_refl _)).trans listened
  have quietB : cookie.Tcp.open_cookie_listener mem base2_ticked index net decoded seg sy clock 0#u32 =
      ok base2_ticked :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem hrowT
      (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck)))
  have htakeB := TcpLayerCookieListenSplit.takeOut_of_lookup mem laws (sy := sy) (ce := ce)
    (wr := false) hstepB decode segment admitted (.kept hfindB htickB) quietB stampMarks mut2
    (fun tw => by cases listens.symm.trans tw) readEnds (fun _ => hquietR2) (fun _ => hquietO2)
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
      injection h1 with _ e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
      subst e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18; rfl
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
  have suffixClock : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) clock = clock.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, clockAfter]; clock_max
  rw [suffixClock] at atTime onTime
  exact compose_arriveOblPlus_after_events now clock _ clockBefore priorAt priorOnTime
    arrived obsTotal (TcpLayerFlow.tcpTopInvPlus_with_flows related _) atTime onTime

#print axioms finish_open_due_listener_accept_plus

end TcpLayerTopRowsInvPlusArriveOpenData
