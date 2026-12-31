import TcpLayer.Top.Join.RowsKept
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Lemmas.Handshake.Listen.Still
import TcpLayer.Lemmas.Handshake.Listen.MappedPeer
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
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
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

/-! # A listener selected after a timeout accepts a SYN, at the device MTU -/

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

namespace TcpLayerListenAcceptAfterTimeout

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

open TcpLayerTopCloseArriveTwListener

/-- The listener selected after a timeout closed the row at the second lookup
accepts a SYN whose MSS at the device MTU leaves room (RFC 9293 section 3.7.1):
the run at the device MTU, the child row's relation and its records. The arrival
glue is the caller's (`listener_accept_after_timeout` passes the layer's own run;
the carried relation passes one up to `TcpObsEq`). -/
theorem listener_accept_run_after_timeout {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
    {starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    (unmapped : TcpEffect.mappedOf net = false)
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
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (notBefore : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (due : DueInv deviceMtu mem laws after cs (l ++ events))
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ∃ final suffix, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu =
        ok (.Row index, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu after cs final (l ++ events ++ suffix) ∧
      TcpLayerTopJoin.RowsRel mem (fun _ old next => next.incarnation.wait_v6 = old.incarnation.wait_v6)
        after final := by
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
    TcpLayerListenMtu.listen_with_mtu_initial_syn_of_accept _ _ _ _ offsetRun
      (TcpLayerMappedPeer.mapped_peer_of_source (by cases net <;> exact endsNet) unmapped)
      noRst noAck (bne_iff_ne.mpr synSet) noFin acceptRun nonzeroMss
  have answered : arrive_row_with_mtu bR bM eR eM row after.key after.micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock
      deviceMtu = ok (.None, stamped) :=
    TcpLayerListenMtu.listener_row_reads_with_mtu bR bM eR eM row after.key decoded seg bytes net ce
      clock deviceMtu ends readEnds listens wakeFar localTime (TcpLayerListenMtu.accepted_still laws (accepted := accepted) acceptRun) listened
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
  have waits := TcpLayerSynNumbered.accepted_waits (bufLaw laws) acceptRun
  obtain ⟨seated, settled, sameReports, numbered⟩ := TcpLayerSynNumbered.numbered_accepted laws (row := stamped) slot
    mutate waits clockAfter
  obtain ⟨tos, tosRun⟩ : ∃ tos : U8,
      conn.Conn.tx_tos bR bM eR eM seated 0#u64 0#u64 arrive.RST = ok tos := by
    rewrite [conn.Conn.tx_tos_eq]
    cases seated.agreed.ecn <;> simp [TcpLayerHas.has_eq, arrive.RST_eq, arrive.SYN_eq, arrive.ACK_eq, lift]
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM seated tos seated.hop_limit := by
    have state : seated.incarnation.state = .SynReceived :=
      (TcpEffect.seat_syn_iss_state numbered.run).trans acceptedState
    refine ⟨?_, fun _ => ⟨tosRun, rfl⟩⟩
    intro closed
    rw [state] at closed
    rcases closed with impossible | impossible <;> cases impossible
  have run := (take.2 (fun impossible => by cases impossible.2) .None stamped seated tos seated.hop_limit
    answered (by rw [show row.incarnation.state = .Listen from listens]; exact settled) marks).1 rfl
  have reportsKeep : (seated.reports.pending || after.reports_owed) = after.reports_owed := by
    rw [sameReports]
    change (accepted.reports.pending || after.reports_owed) = after.reports_owed
    rw [acceptedReports]
    cases owedFlag : after.reports_owed
    · rw [prior.host_queue.reports_owed_sound owedFlag index row slot]
      rfl
    · exact Bool.or_true _
  rw [reportsKeep] at run
  let final : Tcp M Bf Rn Rw Ow := { after with rows := back (some stamped) }
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate stamped
  have effective : clock.val = max after.clock.val (Machines.callTime clock) := by
    rw [clockAfter]; exact (max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨suffix, related, atTime, onTime, records⟩ :=
    TcpLayerTopCloseArriveTwAccept.listen_syn_accept_rel (v6ev := v6ev) clock proto dg src dst net bytes sy input
      decoded wireSegment index row prior network unmapped decode admitSyn
      (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next) slot listens wireRst wireNoAck
      wireSyn wireNoFin receivedWire header options.mss options.ws timestampChoice options.sp inputBytes inputLocal
      ipOptions
      sourceMatch returnRoute inputAdmitted (broadcast.trans unicast) localUnicast read
      clock offset final accepted seg ends effective sequence flags stamps window endsLocal endsRemote
      (by cases net <;> exact endsNet) offsetRun acceptRun usable rfl rfl rfl rfl rfl rfl rfl rfl rfl clockAfter
      sameCount (by rw [rowReads index, ite_eq_left rfl])
      (fun j other => by rw [rowReads j, ite_eq_right other])
      reads rows notBefore due (numbered := numbered)
  let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have suffixClock : form.clock (l ++ events) clock = clock.val := by
    unfold form Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter]
    exact max_eq_right (TcpLayerStepClock.callTime_le clock)
  rw [suffixClock] at atTime onTime
  have marker : stamped.incarnation.wait_v6 = row.incarnation.wait_v6 :=
    congrArg (·.2.1) (TcpEffect.accept_syn_with_mtu_same_waiter acceptRun).1
  exact ⟨_, suffix, run, related, atTime, onTime, records,
    .of_write laws mutate rfl (fun _ _ => rfl) ((TcpEffect.seat_syn_iss_marker numbered.run).trans marker)⟩

#print axioms listener_accept_run_after_timeout

end TcpLayerListenAcceptAfterTimeout
