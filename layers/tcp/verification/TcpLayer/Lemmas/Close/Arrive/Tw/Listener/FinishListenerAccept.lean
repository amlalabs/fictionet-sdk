import TcpLayer.Lemmas.Handshake.Cookie.Compose.Seat
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Accept.ListenSynAcceptRel
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.Listen.UntakenMtu
import TcpLayer.Lemmas.Handshake.Listen.TakeOutMtu
import TcpLayer.Lemmas.Handshake.Listen.RowReadsMtu
import TcpLayer.Lemmas.Handshake.Listen.ListenWithMtuAccept
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero
import TcpLayer.Lemmas.Handshake.Cookie.ListenMtu
import TcpLayer.Lemmas.Cookie.ConfirmQuiet
import TcpLayer.Lemmas.Handshake.Cookie.Path2.ConfirmCases
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Front
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwListener

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The selected listener's reset writeback and records after TIME-WAIT expiry. -/
theorem listener_reset_ack_after_timeout {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (notBefore : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (due : DueInv deviceMtu mem laws after cs (l ++ events)) :
    ∃ final suffix, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu after cs final (l ++ events ++ suffix) := by
  have seat : TcpLayerCookieListenSplit.CookieSeatStep cookieKey deviceMtu := TcpLayerCookieCompose.cookieSeatStep
  -- The confirm hook on the listener the second lookup named: seated, or quiet.
  rcases TcpLayerCookieListenSplit.confirm_cases_with_mtu laws (mtu := deviceMtu) (net := net) (decoded := decoded) (sg := seg) (syns := sy)
      (eff := clock) (by obtain ⟨_, _, _, read⟩ := slot; exact read) with quiet | seated
  rotate_left
  · obtain ⟨r, final, suffix, run, related, atTime, onTime, records⟩ :=
      TcpLayerCookieListenSplit.seatOut_of_datagram (ce := ce) seat addresses network data syns
        decode segment admitted unicast advance (.moved find tick next) slot listens
        (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next) clockAfter prior
        reads rows notBefore due seated
    exact ⟨final, suffix, publicRun r final run, related, atTime, onTime, records⟩
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts decode
  obtain ⟨observed, read, _, ackField, flags, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [header, flags]
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have accepted : arriving.Accepted := by
    refine ⟨netSwap (TcpSegmentRfc.netOf net), pairNet _ _, ?_⟩
    change Received (netSwap (TcpSegmentRfc.netOf net)) input.bytes (.accept wireSegment)
    rw [inputBytes]
    exact TcpLayerTopCloseArriveCommon.received_netSwap wire
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  obtain ⟨mode, readMode, guard⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode
  obtain rfl := Result.ok_injective readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival
    dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn
    cases net <;> exact (Result.ok_injective guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have wireRst : wireSegment.header.flags.rst = false := by
    rw [wireFlags, resetBit, noRst]
    rfl
  have wireAck : wireSegment.header.flags.ack = true := by
    rw [wireFlags, ackBit]
    exact bne_iff_ne.mpr ackSet
  -- The actual native run.
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]
    exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, _, rows0, _, _⟩ := prior.witness
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot
    exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain
  obtain rfl := Result.ok_injective readAgain
  obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro full
    have lengths := congrArg UScalar.val full
    rw [Slice.len_val] at lengths
    exact (Nat.ne_of_lt room) lengths
  let ready : conn.Conn Bf Rn := { row with now := clock }
  have answered : arrive_row_with bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock = ok (.Reset seg.ack, ready) := by
    rw [listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime]
    exact (listen_spec bR bM eR eM ready after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock).2.1 noRst (bne_iff_ne.mpr ackSet)
  have reportsKeep : (ready.reports.pending || after.reports_owed) = after.reports_owed := by
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]
      rfl
    · exact Bool.or_true _
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some ready), reports_owed := ready.reports.pending || after.reports_owed }
  obtain ⟨final, enqueue, finalRows, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queued⟩ :=
    owe_with_ts_spec_full laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.Reset seg.ack) 0#u8 none present 0#u32 echo
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun state => absurd listens state.2⟩
  -- The run at the device MTU: the listener's reset to an ACK reads no MTU.
  have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (ce := ce) (wr := true) advance decode
    segment admitted (.moved find tick next) quiet stamps mutate
    (by rw [show row.incarnation.state = .Listen from listens]; exact conn.State.noConfusion) readEnds
    (fun full => (roomNe full).elim) (fun full => (roomNe full).elim)
  have answeredMtu : arrive_row_with_mtu bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock
      deviceMtu = ok (.Reset seg.ack, ready) := by
    rw [TcpLayerCookieListenMtu.arrive_row_with_mtu_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ deviceMtu 0#u32
      (.inr (.inl (bne_iff_ne.mpr ackSet)))]
    exact answered
  have listenZero : TcpLayerTopCloseSpec.resetTimestampValue ready = 0#u32 := by
    unfold TcpLayerTopCloseSpec.resetTimestampValue
    rw [show ready.incarnation.state = .Listen from listens]
  have run : Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu = ok (.Row index, final) :=
    (take.2 (fun full => roomNe full.1) (.Reset seg.ack) ready 0#u8 none answeredMtu marks).2 final
      (fun impossible => by cases impossible) (by rw [listenZero]; exact enqueue)
  have arrived := publicRun _ _ run
  have finalClock : final.clock = clock :=
    (owe_with_ts_clock enqueue).trans clockAfter
  obtain ⟨finalLen, finalOld, item, finalNew, itemEnds, itemTos, itemHop, _, _, _, itemMss, itemReply⟩ :=
    queued (by intro impossible; cases impossible)
  have itemPair : endsToPair item.ends = arriving.pair := by
    rw [itemEnds, pair]
    exact ends_pair network readEnds
  obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, _, replyFlags, _, _⟩ :=
    build_owed_reset_seg arriving (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [pair]; exact pairNet _ _) itemPair itemTos itemHop
  have resetForm : RstFormOk arriving.seg reply :=
    rstFormOk_of_listen_ack seg wireSegment item reply (by rw [header, ackField]) wireAck
      itemReply.1 itemReply.2.2 sp dp sq replyFlags
  -- The host record, at the effective clock after the timeout.
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let log := l ++ events
  have suffixClock : form.clock log clock = clock.val := by
    unfold form Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter]
    exact max_eq_right (TcpLayerStepClock.callTime_le clock)
  let t := form.clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; exact (max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨baseRel, atTime, onTime, nextReads, baseRows, baseNotBefore, baseDue⟩ :=
    TcpLayerTopRowsInvPlusArrive.step_host_reply_owe_with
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
    clock clock ev he arriving reply replyBytes item prior effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs reads rows => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads rows slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)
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
    reads rows notBefore due
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate ready
  have finalCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows := by
    rw [finalRows]; exact sameCount
  have otherRows : ∀ j, j ≠ index → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j := by
    intro j other
    rw [finalRows, rowReads j, ite_eq_right other]
  have atRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows index = ok (some ready) := by
    rw [finalRows, rowReads index, ite_eq_left rfl]
  obtain ⟨related, finalRowsInv, finalNotBefore, finalDue⟩ :=
    TcpLayerTopRowsInvPlusArrive.replace_listen_row_now_with (s := after) (s_a := final) (s_b := base)
      index clock row listens rfl rfl rfl rfl rfl rfl rfl rfl rfl finalClock finalClock
      finalCount rfl otherRows atRow slot baseRel nextReads baseRows baseNotBefore baseDue
  rw [suffixClock] at atTime onTime
  refine ⟨final, [ev], arrived, related, atTime, onTime,
    cs, nextReads, finalRowsInv, finalNotBefore, finalDue, fun old => ?_⟩
  exact recordsInv_gone old finalCount otherRows slot atRow
    (by change ¬ HasFourTuple row.state; rw [listens]; exact id) (fun _ _ => rfl)

/-- A listener selected after the timeout answers a non-reset ACK with a reset. -/
theorem finish_listener_reset_ack {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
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
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨_, reads, rows, notBefore, due⟩ := prior.witness
  obtain ⟨_, _, arrived, related, atTime, onTime, _⟩ :=
    listener_reset_ack_after_timeout now clock proto dg addresses network data syns decode segment admitted
      unicast advance find tick next slot listens noRst ackSet room clockAfter prior publicRun
      reads rows notBefore due
  exact finish_after_listener now clock _ clockBefore priorAt priorOnTime arrived related atTime onTime

#print axioms finish_listener_reset_ack

/-- The listener's zero-MSS reset writeback keeps its records after TIME-WAIT expiry. -/
theorem listener_zero_mss_after_timeout {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (offerRead : OfferTimestampsRead deviceMtu laws)
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (rejected : ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (notBefore : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (due : DueInv deviceMtu mem laws after cs (l ++ events)) :
    ∃ final suffix, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu after cs final (l ++ events ++ suffix) := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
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
    rw [List.length_drop, offset]
    simp only [tcpOcts, List.length_map, Slice.length]
  have textBound : seg.text.val < 4294967296 := by
    have longest := wire.2.1
    have bound : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
      cases net <;> exact Nat.le_of_ble_eq_true rfl
    simp only [tcpOcts, List.length_map] at longest
    rw [text, Slice.len_val, Slice.length]
    omega
  let arriving : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, wireSegment⟩
  have accepted : arriving.Accepted := by
    refine ⟨netSwap (TcpSegmentRfc.netOf net), pairNet _ _, ?_⟩
    change Received (netSwap (TcpSegmentRfc.netOf net)) input.bytes (.accept wireSegment)
    rw [inputBytes]
    exact TcpLayerTopCloseArriveCommon.received_netSwap wire
  have pair : arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
      ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [HostForm.Arriving.pair, arriving, header]
  obtain ⟨mode, readMode, guard⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net seg.flags wireSegment wireFlags
  rw [syns] at readMode
  obtain rfl := Result.ok_injective readMode
  rw [admitted] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival
    dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn
    cases net <;> exact (Result.ok_injective guard).symm
  have notGroup : discardsBroadcast arriving.arrival = false := broadcast.trans unicast
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have wireRst : wireSegment.header.flags.rst = false := by
    rw [wireFlags, resetBit, noRst]
    rfl
  have wireNoAck : wireSegment.header.flags.ack = false := by
    rw [wireFlags, ackBit, noAck]
    rfl
  have wireSyn : wireSegment.header.flags.syn = true := by
    rw [wireFlags, synBit]
    exact bne_iff_ne.mpr synSet
  have wireNoFin : wireSegment.header.flags.fin = false := by
    rw [wireFlags, finBit, noFin]
    rfl
  -- The actual native run.
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]
    exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, _, rows0, notBefore0, _⟩ := prior.witness
  obtain ⟨wakeFar, inc, latest, matched, _⟩ :=
    (rows0.slot_wf index row slot).listener listens
  have rowOpen : row.opened = .Passive := by
    have logListens := (matched.listen_sync listens).2.1
    unfold listening at logListens
    simp only [Bool.and_eq_true, beq_iff_eq] at logListens
    have passive : openedPassively (entries inc.log) = true := by
      unfold openedPassively
      rw [logListens.1.1.1]
      rfl
    have native := matched.settings_sync.2.2.2.2.2.2.2.2.2
    rw [passive] at native
    cases mode : row.opened with
    | Active => rw [mode] at native; cases native
    | Passive => rfl
  have ordinary : row.reopen.from_tw = false := by
    cases read : row.reopen.from_tw
    · rfl
    · have conflicting := rows0.reopen_saved_sync index row inc
        ⟨slot, by rw [listens]; exact conn.State.noConfusion, latest, matched⟩ read
      rw [listens] at conflicting
      cases conflicting.1
  obtain ⟨ends, readEnds, endsLocal, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot
    exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain
  obtain rfl := Result.ok_injective readAgain
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have roomNe : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
    intro full
    have lengths := congrArg UScalar.val full
    rw [Slice.len_val] at lengths
    exact (Nat.ne_of_lt room) lengths
  have quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after index net decoded seg sy clock deviceMtu = ok after :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem readRow
      (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck)))
  obtain ⟨final, listener, answerAck, item, taken, finalRows, _, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    acceptedRow, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    TcpLayerTopHandshakeArriveListenSyn.take_listener_zero_mss_with_room laws starting after net bytes
      sy ce now clock decoded seg wireSegment index row back ends present echo
      (fun _ _ atRow => TcpLayerListenMtu.run_of_lookup_with_mtu mem advance decode segment admitted
        (.moved find tick next) quiet atRow) stampMarks mutate readEnds room
      prior.clock_inv.owed_cap_ok prior.clock_inv.owed_start_lt localTime wakeFar listens rowOpen
      ordinary rejected stamps wireFlags sequenceWire textWire textBound wireRst wireNoAck wireSyn wireNoFin
  have arrived := publicRun _ _ taken
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some listener), reports_owed := listener.reports.pending || after.reports_owed }
  obtain ⟨queued, enqueueRun, _, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queuedMarks⟩ :=
    owe_with_ts_spec_full laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have queuedEq := Result.ok_injective (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨finalLen, finalOld, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, itemMss, _⟩ :=
    queuedMarks (by intro impossible; cases impossible)
  have itemEq := Option.some.inj (itemStored.symm.trans stored)
  subst queuedItem
  have itemPair : endsToPair item.ends = arriving.pair := by
    rw [itemEnds, pair]
    exact ends_pair network readEnds
  obtain ⟨reply, replyBytes, replyOk, itemMatches, sp, dp, sq, ak, replyFlags, _, _⟩ :=
    build_owed_reset_seg arriving (netSwap (TcpSegmentRfc.netOf net)) item
      (by rw [pair]; exact pairNet _ _) itemPair itemTos itemHop
  have exactReset : RstFormOk wireSegment reply :=
    rstFormOk_of_reset_for seg wireSegment (.ResetAck answerAck) item reply sequenceWire ackWire wireFlags
      textWire textBound wireRst resetRun ⟨itemSeq, itemAck, itemFlags⟩ sp dp sq ak replyFlags
  have finalClock : final.clock = clock :=
    (owe_with_ts_clock enqueue).trans clockAfter
  have reportsKeep : final.reports_owed = after.reports_owed := by
    rw [finalReports]
    change (listener.reports.pending || after.reports_owed) = after.reports_owed
    rw [sameReports]
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]
      rfl
    · exact Bool.or_true _
  -- The host record, at the effective clock after the timeout.
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let log := l ++ events
  have suffixClock : form.clock log clock = clock.val := by
    unfold form Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter]
    exact max_eq_right (TcpLayerStepClock.callTime_le clock)
  let t := form.clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; exact (max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨baseRel, atTime, onTime, nextReads, baseRows, baseNotBefore, baseDue⟩ :=
    TcpLayerTopRowsInvPlusArrive.step_host_reply_owe_with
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
    clock clock ev he arriving reply replyBytes item prior effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs reads rows => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads rows slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)
      obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      have offer : row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId index row) :=
        TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback index row slot listens
          reads rows (fun inc matched => offerRead _ _ _ inc matched)
      exact ⟨inputLocal, accepted, replyOk, awaits, routes, holds,
        TcpLayerTopHandshakeArriveListenSyn.listen_zero_mss_reply_ok row decoded arriving.arrival reply _
          rejected options offer noSynDiscard notGroup wireSyn wireRst wireNoFin exactReset
          (TcpLayerTopHandshakeArriveListenSyn.mmsSAtOpen_of_network _ _ _ network)⟩)
    (fun _ _ _ impossible => by simp [he] at impossible)
    (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    rfl finalKey finalTurn reportsKeep finalAdvice finalMask finalDeferred finalClock finalStart
    finalCap finalLen room finalOld stored itemMatches reads rows notBefore due
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base final index listener := by
    refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
             deferred_mask := rfl, deferred_at := rfl, count := ?_, other := ?_,
             at_row := ?_ }
    · rw [finalRows]; exact sameCount
    · intro j different
      rw [finalRows, rowReads j, ite_eq_right different]
    · rw [finalRows, rowReads index, ite_eq_left rfl]
  have port : ends.local_port = row.ends.local_port := by
    obtain ⟨cs1, reads1, rows1, _, _⟩ := prior.witness
    exact endsLocal.trans (listener_dispatch reads1 rows1 slot listens network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next)).1.symm
  obtain ⟨related, finalRowsInv, finalNotBefore, finalDue⟩ :=
    TcpLayerTopRowsInvPlusArrive.replace_listener_after_zero_mss_with baseRel
      nextReads baseRows baseNotBefore baseDue (show SlotSome mem base index row from slot)
      listens port finalClock accepts restore shape cold clear replaced rfl rfl
  rw [suffixClock] at atTime onTime
  refine ⟨final, [ev], arrived, related, atTime, onTime,
    cs, nextReads, finalRowsInv, finalNotBefore, finalDue, fun old => ?_⟩
  have state : listener.state = .Listen := by
    rw [shape]
    exact (TcpLayerArrive.listen_again_state _ _ _ _ _ _ restore :)
  exact recordsInv_gone old replaced.count replaced.other slot replaced.at_row
    (by rw [state]; exact id) (fun _ _ => rfl)

/-- A listener selected after the timeout resets a SYN with no send room. -/
theorem finish_listener_zero_mss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (offerRead : OfferTimestampsRead deviceMtu laws)
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (rejected : ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨_, reads, rows, notBefore, due⟩ := prior.witness
  obtain ⟨_, _, arrived, related, atTime, onTime, _⟩ :=
    listener_zero_mss_after_timeout offerRead now clock proto dg addresses network data syns decode
      segment admitted unicast advance find tick next slot listens noRst noAck synSet noFin rejected room
      clockAfter prior publicRun reads rows notBefore due
  exact finish_after_listener now clock _ clockBefore priorAt priorOnTime arrived related atTime onTime

#print axioms finish_listener_zero_mss

/-- The selected listener installs the child and its records after TIME-WAIT expiry. -/
theorem listener_accept_after_timeout {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (notBefore : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (due : DueInv deviceMtu mem laws after cs (l ++ events)) :
    ∃ final suffix, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu after cs final (l ++ events ++ suffix) := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, _, read, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  obtain ⟨wireSegment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  obtain ⟨sequence, _, flags, window, _, _, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have decodedFlags : wireSegment.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [TcpLayerHas.has_eq] at test
    exact (Result.ok_injective test).symm
  have wireRst : wireSegment.header.flags.rst = false := by
    rw [decodedFlags, ← flags, resetBit, noRst]
    rfl
  have wireNoAck : wireSegment.header.flags.ack = false := by
    rw [decodedFlags, ← flags, ackBit, noAck]
    rfl
  have wireSyn : wireSegment.header.flags.syn = true := by
    rw [decodedFlags, ← flags, synBit]
    exact bne_iff_ne.mpr synSet
  have wireNoFin : wireSegment.header.flags.fin = false := by
    rw [decodedFlags, ← flags, finBit, noFin]
    rfl
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice wireSegment.mssValues (decoded.options.mss.map (·.val)) := by
    rw [options.mss]
    exact choice wireSegment.mssValues
  have scaleChoice : OptionChoice wireSegment.wsValues (decoded.options.window_scale.map (·.val)) := by
    rw [options.ws]
    exact choice wireSegment.wsValues
  have timestampChoice : OptionChoice wireSegment.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice wireSegment.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [options.ts]
    exact choice wireSegment.tsValues
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) => item.ip.ipOptions = [] ∧ item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← read]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨ipOptions, returnRoute, sourceMatch⟩ := inputMetadata
  have admitSyn : syn_ignored decoded.fields.flags sy net = ok false := by rw [← flags]; exact admitted
  obtain ⟨mode, readMode, validate⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags wireSegment decodedFlags
  rw [syns] at readMode
  obtain rfl := Result.ok_injective readMode
  rw [admitSyn] at validate
  have nativeAdmitted : discardsSyn
      ({ segment := wireSegment
         broadcastDestination :=
           (match dg.delivery with | .Unicast => false | _ => true) ||
             (netSwap (TcpSegmentRfc.netOf net)).localGroup
         sourceValid := (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
           !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup
         sourceUnspecified := unspecifiedSource (TcpSegmentRfc.netOf net).localAddress } : Arrival) = false := by
    cases net <;> exact (Result.ok_injective validate).symm
  have inputAdmitted : discardsSyn
      ({ segment := wireSegment
         broadcastDestination := input.facts.broadcastDestination
         sourceValid := input.facts.sourceValid
         more := input.facts.more
         ce := input.facts.ce
         returnRoute := input.facts.returnRoute,
         sourceUnspecified := unspecifiedSource (tcpToAddr src) } : Arrival) = false := by
    change (wireSegment.header.flags.syn &&
      (input.facts.broadcastDestination || !input.facts.sourceValid ||
        unspecifiedSource (tcpToAddr src))) = false
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    exact nativeAdmitted
  have localUnicast : (netSwap (TcpSegmentRfc.netOf net)).localGroup = false :=
    (Bool.or_eq_false_iff.mp unicast).2
  -- The actual native run.
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]
    exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, _, rows0, _, _⟩ := prior.witness
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows0.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, endsLocal, endsRemote, endsNet⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot
    exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain
  obtain rfl := Result.ok_injective readAgain
  let row1 : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨offset, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec after.key ends
  obtain ⟨accepted, acceptRun, acceptedState, _, _, _, _, _, _, _, _, _, _, acceptedReports, _⟩ :=
    accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock deviceMtu
  let stamped : conn.Conn Bf Rn :=
    { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
  have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
    rw [stamps, Option.isSome_map]
  -- RFC 9293 section 3.7.1: the device MSS at `deviceMtu` leaves the SYN,ACK room.
  have roomNet : (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss net deviceMtu).val := by
    rw [stampsPresent]
    exact usable
  have roomEnds : (if row1.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss ends.network deviceMtu).val := by
    have sameNet : ends.network = TcpLayerTopHandshakeArriveListenSyn.swapNet net := by cases net <;> exact endsNet
    show (if row.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) < _
    rw [sameNet]; revert roomNet; generalize net = n; cases n <;> exact id
  have nonzeroMss : accepted.agreed.send_mss ≠ 0#u64 :=
    TcpLayerListenMtu.accept_syn_with_mtu_ne_zero _ _ _ _ _ _ _ _ _ seg ends clock deviceMtu acceptRun
      roomEnds
  have listened : listen_with_mtu bR bM eR eM row1 after.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends clock deviceMtu =
        ok (.None, stamped) :=
    TcpLayerListenMtu.listen_with_mtu_initial_syn_of_accept _ _ _ _ offsetRun noRst noAck
      (bne_iff_ne.mpr synSet) noFin acceptRun nonzeroMss
  have answered : arrive_row_with_mtu bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock
      deviceMtu = ok (.None, stamped) :=
    (TcpLayerListenMtu.listener_row_reads_with_mtu bR bM eR eM row after.key decoded seg bytes net ce
      clock deviceMtu ends readEnds listens wakeFar localTime).trans listened
  have quietReset : Tcp.row_would_owe_reset mem after index seg = ok false := by
    rw [TcpLayerRowWouldOweReset.listen_eq mem readRow listens noRst, noAck]; simp
  have quietOpening : Tcp.syn_would_owe_reset mem after index seg decoded.options.mss net deviceMtu =
      ok false :=
    TcpLayerListenMtu.syn_would_owe_reset_listen_room mem after readRow listens seg _ net deviceMtu roomNet
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after index net decoded seg sy clock deviceMtu = ok after :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem readRow
      (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck)))
  have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (sy := sy) (ce := ce)
    (wr := false) advance decode segment admitted (.moved find tick next) quiet stampMarks mutate
    (by change row.state ≠ .TimeWait; rw [listens]; exact conn.State.noConfusion) readEnds (fun _ => quietReset) (fun _ _ => quietOpening)
  obtain ⟨tos, tosRun⟩ : ∃ tos : U8,
      conn.Conn.tx_tos bR bM eR eM stamped 0#u64 0#u64 arrive.RST = ok tos := by
    rewrite [conn.Conn.tx_tos_eq]
    cases stamped.agreed.ecn <;> simp [TcpLayerHas.has_eq, arrive.RST_eq, arrive.SYN_eq, arrive.ACK_eq, lift]
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM stamped tos stamped.hop_limit := by
    have state : stamped.incarnation.state = .SynReceived := acceptedState
    refine ⟨?_, fun _ => ⟨tosRun, rfl⟩⟩
    intro closed
    rw [state] at closed
    rcases closed with impossible | impossible <;> cases impossible
  have run := (take.2 (fun impossible => by cases impossible.2) .None stamped tos stamped.hop_limit
    answered marks).1 rfl
  have reportsKeep : (stamped.reports.pending || after.reports_owed) = after.reports_owed := by
    change (accepted.reports.pending || after.reports_owed) = after.reports_owed
    rw [acceptedReports]
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]
      rfl
    · exact Bool.or_true _
  rw [reportsKeep] at run
  let final : Tcp M Bf Rn Rw Ow := { after with rows := back (some stamped) }
  have arrived := publicRun _ final run
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate stamped
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; exact (max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨suffix, related, atTime, onTime, records⟩ :=
    TcpLayerTopCloseArriveTwAccept.listen_syn_accept_rel clock proto dg src dst net bytes sy input
      decoded wireSegment index row prior network decode admitSyn (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next) slot listens wireRst wireNoAck
      wireSyn wireNoFin receivedWire header mssChoice scaleChoice timestampChoice options.sp inputBytes inputLocal
      ipOptions
      sourceMatch returnRoute inputAdmitted (broadcast.trans unicast) localUnicast read
      clock offset final accepted seg ends effective sequence flags stamps window endsLocal endsRemote
      (by cases net <;> exact endsNet) offsetRun acceptRun usable rfl rfl rfl rfl rfl rfl rfl rfl rfl clockAfter
      sameCount (by rw [rowReads index, ite_eq_left rfl])
      (fun j other => by rw [rowReads j, ite_eq_right other])
      reads rows notBefore due
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have suffixClock : form.clock (l ++ events) clock = clock.val := by
    unfold form Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter]
    exact max_eq_right (TcpLayerStepClock.callTime_le clock)
  rw [suffixClock] at atTime onTime
  exact ⟨final, suffix, arrived, related, atTime, onTime, records⟩

/-- A listener selected after the timeout accepts a SYN with usable MSS. -/
theorem finish_listener_accept {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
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
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some initial))
    (tick : Tcp.tick_row_for_take mem clocked initial clock = ok (true, after))
    (next : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨_, reads, rows, notBefore, due⟩ := prior.witness
  obtain ⟨_, _, arrived, related, atTime, onTime, _⟩ :=
    listener_accept_after_timeout now clock proto dg addresses network data syns decode
      segment admitted unicast advance find tick next slot listens noRst noAck synSet noFin usable
      clockAfter prior publicRun reads rows notBefore due
  exact finish_after_listener now clock _ clockBefore priorAt priorOnTime arrived related atTime onTime

#print axioms finish_listener_accept

end TcpLayerTopCloseArriveTwListener
