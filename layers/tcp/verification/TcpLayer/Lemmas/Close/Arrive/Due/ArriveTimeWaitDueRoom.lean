import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Due.ArriveTimeWaitDueRst
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ObserveListenerIgnoredSegment
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut

set_option autoImplicit false

namespace TcpLayerTopCloseArriveDue

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- With room in the reset ring, the real closed-port continuation follows
the timer close. Both bursts belong to the same effective arrival time. -/
theorem finish_time_wait_due_closed [noCookie : NoCookieKey cookieKey]
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy) (mark : ce_of net dg = ok ce)
    (keepsSyn : syn_ignored decoded.fields.flags sy net = ok false)
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (unmatched : Tcp.find_for mem after net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (resume : ∀ r next, Tcp.take_general mem after net bytes sy ce clock = ok (r, next) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next)) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨src', dst', net', bytes', sy', ce', input, addresses', network', data', syns', mark',
    inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  rw [mark] at mark'
  obtain rfl := Result.ok_injective mark'
  have localAddress : input.facts.broadcastDestination = false :=
    broadcast.trans unicast
  obtain ⟨segment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have suffixClock : (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) clock = clock.val := by
    unfold Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter]
    exact max_eq_right (TcpLayerStepClock.callTime_le clock)
  obtain ⟨next, suffix, _, raw, related, atTime, onTime⟩ :=
    TcpLayerTopHandshakeArriveDispatch.arrive_transport_closed clock proto dg src dst net bytes sy ce
      input decoded segment prior network decode syns keepsSyn unmatched room wire header
      inputBytes inputLocal localAddress broadcast sourceValid pairNet below
      (fun r next => finish after next clock r localAddress)
      (TcpLayerCookieCongr.overflowNone_of_noKey (by cookie_none) _ _ _ _)
  have took : Tcp.take_with_ce mem after net bytes sy ce clock = ok (.Closed, next) := by
    cases ce <;> simpa only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte] using raw
  rw [take_with_ce_no_match_eq mem after net bytes sy ce clock decode unmatched] at took
  have arrived := resume .Closed next took
  rw [suffixClock] at atTime onTime
  refine ⟨.Done, next, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, ← List.append_assoc] using related
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with before | later
    · exact priorAt event before time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

/-- A due TIME-WAIT arrival with reset ring room continues in the CLOSED
port path or selects the actual listener found after the timeout. -/
theorem arrive_time_wait_due_room [noCookie : NoCookieKey cookieKey]
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (target : TargetsRow mem s b i row hasFin)
    (deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true)
    (unicast : TcpLayerTopCloseArriveCommon.DestinationUnicast b)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    ArriveObl mem laws config key cookieKey s l h now b ∨
      ∃ rows after events index listener net sourcePort destinationPort,
        let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
        Tcp.tick_row_for_take mem (stepped start now) i (effNow start now) = ok (true, after) ∧
        TcpTopRel mem laws config key cookieKey after (l ++ events) h ∧
        index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
        Tcp.find_for mem after net sourcePort destinationPort = ok (some index) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have state := ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row (effNow s now)).mp deadline).1
  obtain ⟨net, bytes, sy, ce, rows, startRel, _, observed, startTarget, publicRun⟩ :=
    time_wait_public_take_general now b rel target state unicast
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, _, _, ceRead⟩ := observed
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have deadlineStart : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow start now) = true := deadline
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', _, _, after, _, events,
    _, tick, frame, _, _, kept, atTime, onTime, lookup⟩ :=
      time_wait_arrival_after_tick now b startRel startTarget deadlineStart
  have consistent := (input.symm.trans transport)
  injection consistent with upwardEq
  injection upwardEq with protoEq datagramEq
  subst p
  subst d
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  rw [decode] at decode'
  injection (Result.ok_injective decode') with decodeEq
  subst decoded'
  rw [syns] at syns'
  obtain rfl := Result.ok_injective syns'
  rcases lookup with ⟨index, listener, different, slot, listening, found⟩ | ⟨unmatched, restart, _, _⟩
  · exact .inr ⟨rows, after, events, index, listener, net, decoded.fields.source_port,
      decoded.fields.destination_port, tick, kept, different, slot, listening, found⟩
  · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
      rw [frame.owed_len, frame.owed]
      unfold stepped
      split <;> exact room
    have cap : after.owed_len ≠ Slice.len ((owedLaw laws).view after.owed) := by
      intro full
      rw [full, Slice.len_val] at roomAfter
      exact (Nat.lt_irrefl _ roomAfter)
    have clockAfter : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
    have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now :=
      TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
    have take (r next) (run : Tcp.take_general mem after net bytes sy ce (effNow start now) =
        ok (r, next)) :
        (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
      rw [← input]
      apply publicRun r next
      rw [restart ce (.inr cap)]
      exact run
    rw [input]
    exact .inl (finish_time_wait_due_closed now (effNow start now) proto dg addresses network data
      decode syns ceRead keep (unicast _ _ _ _ _ input addresses network) unmatched roomAfter
      clockAfter clockBefore kept atTime onTime take)

/-- Expose the actual listener writeback after TIME-WAIT expiry to its caller. -/
theorem finish_time_wait_due_listener_ignored_cases [noCookie : NoCookieKey cookieKey] {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {P : Prop} {initial index : Usize} {row : conn.Conn Bf Rn}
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
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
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
    (prior : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (onIgnored : ∀ (back : Option (conn.Conn Bf Rn) → Rw) (arriving : HostForm.Arriving),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut after.rows index = ok (some row, back) →
      arriving.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
        ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      arriving.s.ip.localAddress = arriving.destination →
      arriving.Accepted →
      (discardsBroadcast arriving.arrival || discardsSyn arriving.arrival) = false →
      (∀ offer, TcpProtoSpec.ListenOk offer arriving.arrival .ignore true) →
      tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
        .host (.segment arriving.source arriving.destination arriving.s) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) =
        ok (.Done, { after with
          rows := back (some { row with now := clock })
          reports_owed := row.reports.pending || after.reports_owed }) →
      P) : P := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have noKey : starting.cookies = none :=
    ((TcpLayerCookie.step_clock_cookies mem advance).symm.trans
      (TcpLayerCookie.tick_row_for_take_cookies mem tick).symm).trans (TcpLayerTopInv.ClockInv.cookies_none_of prior.clock_inv rfl :)
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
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
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨observed, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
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
    rw [broadcast, sourceValid, ← TcpLayerTopHandshakeArriveBase.netOf_source_of_network network]
    unfold discardsSyn
    cases net <;> exact (Result.ok_injective guard).symm
  have eligible : (discardsBroadcast arriving.arrival || discardsSyn arriving.arrival) = false :=
    Bool.or_eq_false_iff.mpr ⟨broadcast.trans unicast, noSynDiscard⟩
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
  have ignores (offer : Bool) : TcpProtoSpec.ListenOk offer arriving.arrival .ignore true := by
    rcases ignore with reset | ⟨notReset, notAck, hdrop⟩
    · refine .inr (.inr (.inl ?_))
      change wireSegment.header.flags.rst = true
      rw [wireFlags, resetBit]
      exact bne_iff_ne.mpr reset
    · refine .inr (.inr (.inr ?_))
      refine ⟨by change wireSegment.header.flags.rst = false; rw [wireFlags, resetBit, notReset]; rfl,
        by change wireSegment.header.flags.ack = false; rw [wireFlags, ackBit, notAck]; rfl, ?_⟩
      rcases hdrop with notSyn | hasFin
      · left; change wireSegment.header.flags.syn = false; rw [wireFlags, synBit, notSyn]; rfl
      · right; refine ⟨rfl, ?_⟩
        change wireSegment.header.flags.fin = true; rw [wireFlags, finBit]; exact bne_iff_ne.mpr hasFin
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]
    exact prior.clock_inv.row_now_le index row slot
  obtain ⟨_, _, rows, _, _⟩ := prior.witness
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨back, mutate, raw⟩ := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_ignore
    mem laws starting clocked after net bytes sy ce now clock decoded seg initial index row ends
    advance decode segment admitted find tick next readEnds slot listens wakeFar localTime ignore
  exact onIgnored back arriving mutate pair inputLocal accepted eligible ignores below (publicRun _ _ raw)

/-- A listener selected after expiry consumes an ignored segment using
its actual writeback, with the timeout and listener observation at one time. -/
theorem finish_time_wait_due_listener_ignored [noCookie : NoCookieKey cookieKey] {mem : memory.Memory M Bf Rn Rw Ow}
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
    (unicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (advance : Tcp.step_clock mem starting now = ok (clock, clocked))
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
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (prior : TcpTopRel mem laws config key cookieKey after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  refine finish_time_wait_due_listener_ignored_cases now clock proto dg addresses network data syns
    decode segment admitted unicast advance find tick next slot listens ignore clockAfter prior publicRun ?_
  intro back arriving mutate pair inputLocal accepted eligible ignores below arrived
  obtain ⟨suffix, related, atTime, onTime, -⟩ :=
    TcpLayerTopHandshakeArriveDispatch.observe_listener_ignored_segment clock proto dg prior
      clockAfter slot listens mutate network (TcpLayerTopHandshakeSpecs.listenerTakes_of_find_for laws.rows slot listens next) pair inputLocal accepted eligible ignores below
  refine ⟨.Done, _, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [answer, ← List.append_assoc] using related
  · rw [← clockBefore]
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact priorAt event earlier time recorded
    · exact atTime event later time recorded
  · rw [← clockBefore]
    intro recoverable
    simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
  · intro impossible
    cases impossible
  · intro x impossible
    cases impossible

#print axioms finish_time_wait_due_closed
#print axioms arrive_time_wait_due_room
#print axioms finish_time_wait_due_listener_ignored

end TcpLayerTopCloseArriveDue
