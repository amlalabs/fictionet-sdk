import TcpLayer.Top.Join.RowsKept
import TcpLayer.Lemmas.Handshake.Listen.Still
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynRoute
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Handshake.Listen.TakeOutMtu
import TcpLayer.Lemmas.Handshake.Listen.RowReadsMtu
import TcpLayer.Lemmas.Handshake.Listen.MappedPeer
import TcpLayer.Lemmas.Handshake.DeviceMss
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Lemmas.Cookie.ConfirmQuiet
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerMappedSynWith

/-! # A selected listener drops a SYN from an IPv4-mapped IPv6 peer

A lone SYN from an IPv4-mapped IPv6 source (`::ffff:0:0/96`) is dropped at a
selected listener with no reply (native `listen_with_mtu`, as Linux's
`tcp_v6_conn_request`): the run at the device MTU writes the listener back with
the arrival's clock, and the host form records `HostEv.dropped t a .mappedSyn`.
`listener_mapped_run_of_lookup` covers all three `ListenLookup` shapes (direct,
kept after tick, moved after timeout); `listener_mapped_run_after_timeout`
specializes it to `.moved`, and `listener_mapped_run_direct` to a direct hit on
the unclocked host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopRowsInvPlus
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerListenMappedAfterTimeout

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Any selected listener (`ListenLookup` — direct, kept after tick, or moved
after timeout) drops a lone SYN from a mapped peer: the run at the device MTU,
the relation after the drop event, and its records. -/
theorem listener_mapped_run_of_lookup {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)}
    {h : List LayerEv} {index : Usize} {row : conn.Conn Bf Rn}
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
    (lookup : TcpLayerCookieListenSplit.ListenLookup mem clocked after net decoded clock index)
    (takes : ListenerTakes mem after row net decoded.fields.source_port decoded.fields.destination_port)
    (slot : SlotSome mem after index row) (listens : row.state = .Listen)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8) (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (mapped : TcpEffect.mappedOf net = true)
    (fits : after.owed_len.val < ((owedLaw laws).view after.owed).length ∨
      TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (notBefore : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (due : DueInv deviceMtu mem laws after cs (l ++ events)) :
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
  obtain ⟨_, _, flags, _, _, _, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [flags, header]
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
  have eligible : (discardsBroadcast arriving.arrival || discardsSyn arriving.arrival) = false :=
    Bool.or_eq_false_iff.mpr ⟨broadcast.trans unicast, noSynDiscard⟩
  have bit (f : U8) : arrive.has seg.flags f = ok ((seg.flags &&& f) != 0#u8) :=
    TcpLayerHas.has_eq seg.flags f
  have resetBit : (Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [bit] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [bit] at test
    exact (Result.ok_injective test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [bit] at test
    exact (Result.ok_injective test).symm
  have finBit : (Flags.ofNat seg.flags.val).fin = ((seg.flags &&& arrive.FIN) != 0#u8) := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [bit] at test
    exact (Result.ok_injective test).symm
  have lone : arriving.seg.header.flags.syn = true ∧ arriving.seg.header.flags.ack = false ∧
      arriving.seg.header.flags.rst = false ∧ arriving.seg.header.flags.fin = false := by
    change wireSegment.header.flags.syn = true ∧ wireSegment.header.flags.ack = false ∧
      wireSegment.header.flags.rst = false ∧ wireSegment.header.flags.fin = false
    rw [wireFlags, synBit, ackBit, resetBit, finBit, noAck, noRst, noFin]
    exact ⟨bne_iff_ne.mpr synSet, rfl, rfl, rfl⟩
  -- The actual native run.
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]
    exact prior.clock_inv.row_now_le index row slot
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows.slot_wf index row slot).listener listens).1
  obtain ⟨ends, readEnds, _, _, endsNet⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot
    exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain
  obtain rfl := Result.ok_injective readAgain
  let row1 : conn.Conn Bf Rn := { row with now := clock }
  have mappedPeer : mapped_peer ends = ok true := by
    rw [TcpLayerMappedPeer.mapped_peer_eq,
      TcpLayerMappedPeer.mapped_of_swap (net := net) endsNet, mapped]
  have listened : listen_with_mtu bR bM eR eM row1 after.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends clock deviceMtu =
        ok (.None, row1) :=
    TcpLayerDeviceMss.listen_with_mtu_mapped bR bM eR eM row1 after.key _ _ _ seg ends clock deviceMtu
      (by rw [noRst]; rfl) (by rw [noAck]; rfl) (bne_iff_ne.mpr synSet) (by rw [noFin]; rfl) mappedPeer
  have answered : arrive_row_with_mtu bR bM eR eM row after.key after.micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row seg) clock
      deviceMtu = ok (.None, row1) :=
    TcpLayerListenMtu.listener_row_reads_with_mtu bR bM eR eM row after.key decoded seg bytes net ce
      clock deviceMtu ends readEnds listens wakeFar localTime (TcpLayerListenMtu.listener_still (row := row) rows slot listens)
      listened
  have quietReset : Tcp.row_would_owe_reset mem after index seg = ok false := by
    rw [TcpLayerRowWouldOweReset.listen_eq mem readRow listens noRst, noAck]; simp
  have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
    rw [stamps, Option.isSome_map]
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after index net decoded seg sy clock deviceMtu = ok after :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem readRow
      (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck)))
  have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (sy := sy) (ce := ce)
    (wr := false) advance decode segment admitted lookup quiet stampMarks mutate
    (by change row.state ≠ .TimeWait; rw [listens]; exact conn.State.noConfusion) readEnds (fun _ => quietReset)
    (fun full _ => by
      rcases fits with room | usable
      · rw [full, Slice.len_val] at room
        exact absurd room (Nat.lt_irrefl _)
      · exact TcpLayerListenMtu.syn_would_owe_reset_listen_room mem after readRow listens seg _ net deviceMtu
          (by rw [stampsPresent]; exact usable))
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM row1 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun state => absurd listens state.2⟩
  have run := (take.2 (fun impossible => by cases impossible.2) .None row1 row1 0#u8
    none answered (TcpEffect.settle_taken_syn_same (.inr (TcpEffect.synUnsent_listen listens))) marks).1 rfl
  have heff : clock.val = max after.clock.val (callTime clock) := by
    rw [clockAfter]; exact (Nat.max_eq_left (TcpLayerStepClock.callTime_le clock)).symm
  obtain ⟨sameCount, rowsRead⟩ := laws.rows.2.1 after.rows index row back mutate row1
  obtain ⟨suffix, related, atTime, onTime, records⟩ :=
    TcpLayerTopRowsInvPlusArrive.observe_listener_mapped_syn_with clock clock proto dg prior heff slot listens
      sameCount rowsRead network takes pair rfl inputLocal accepted eligible lone mapped below reads rows notBefore due
  have sameFinal :
      ({ after with
          clock := clock
          rows := back (some row1)
          reports_owed := row1.reports.pending || after.reports_owed } : Tcp M Bf Rn Rw Ow) =
      { after with
          rows := back (some row1)
          reports_owed := row1.reports.pending || after.reports_owed } := by
    rw [clockAfter]
  rw [sameFinal] at related records
  exact ⟨_, suffix, run, by simpa only [answer] using related, atTime, onTime, records,
    .of_write laws mutate rfl (fun _ _ => rfl) rfl⟩

/-- The listener selected after a timeout drops a lone SYN from a mapped peer. -/
theorem listener_mapped_run_after_timeout {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)}
    {h : List LayerEv} {initial index : Usize} {row : conn.Conn Bf Rn}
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
    (mapped : TcpEffect.mappedOf net = true)
    (fits : after.owed_len.val < ((owedLaw laws).view after.owed).length ∨
      TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu after cs (l ++ events))
    (notBefore : NotBeforeInv deviceMtu mem laws after cs (l ++ events))
    (due : DueInv deviceMtu mem laws after cs (l ++ events)) :
    ∃ final suffix, Tcp.take_general_with_mtu mem starting net bytes sy ce now deviceMtu =
        ok (.Row index, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key cookieKey deviceMtu after cs final (l ++ events ++ suffix) ∧
      TcpLayerTopJoin.RowsRel mem (fun _ old next => next.incarnation.wait_v6 = old.incarnation.wait_v6)
        after final :=
  listener_mapped_run_of_lookup now clock proto dg addresses network data syns decode segment
    admitted unicast advance (.moved find tick next)
    (listenerTakes_of_find_for laws.rows slot listens next) slot listens noRst noAck synSet noFin
    mapped fits clockAfter prior reads rows notBefore due

/-- A listener selected directly on `host` (without a prior timeout) drops a
lone SYN from a mapped peer: core version taking the unpacked `SegmentIn`. -/
theorem listener_mapped_run_direct_core {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {ce : Bool} {input : TcpProtoSpec.SegmentIn}
    (network : network_of src dst = ok (some net))
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (TcpSegmentRfc.netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (TcpSegmentRfc.netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ =
        some (netSwap (TcpSegmentRfc.netOf net)))
    (below : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem host index row) (listens : row.state = .Listen)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (mapped : TcpEffect.mappedOf net = true)
    (fits : host.owed_len.val < ((owedLaw laws).view host.owed).length ∨
      TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu host l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws host cs l)
    (due : DueInv deviceMtu mem laws host cs l) :
    ∃ final suffix, Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu =
        ok (.Row index, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l suffix
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      RecordsStep mem laws config key cookieKey deviceMtu host cs final (l ++ suffix) ∧
      TcpLayerTopJoin.RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
        host final := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  obtain ⟨wireSegment, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
    cases net <;> exact received
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := wire.2.2.2.1; rw [← wire.2.2.2.2.2.1, header] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg Header.dataOffset (wire.2.2.2.2.2.1.symm.trans header)
    dsimp only [parseHeader, byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨seg, segment, _, _, segFlags, _, _, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.seg_of_spec decoded (Slice.len bytes) hdo_le (by simpa [Slice.len_val] using h4do)
  obtain ⟨_, _, _, _, _, _, _, stamps⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have admittedSeg : syn_ignored seg.flags sy net = ok false := by rwa [segFlags]
  have wireFlags : wireSegment.header.flags = Flags.ofNat seg.flags.val := by rw [segFlags, header]
  have bit (f : U8) : arrive.has seg.flags f = ok ((seg.flags &&& f) != 0#u8) :=
    TcpLayerHas.has_eq seg.flags f
  have noRst : (seg.flags &&& arrive.RST) = 0#u8 := by
    have test := TcpLayerArrive.has_rst seg.flags
    rw [bit] at test
    have h := (Result.ok_injective test).symm
    rw [show (Flags.ofNat seg.flags.val).rst = false by rw [segFlags]; exact rst] at h
    exact bne_eq_false_iff_eq.mp h.symm
  have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [bit] at test
    have h := (Result.ok_injective test).symm
    rw [show (Flags.ofNat seg.flags.val).ack = false by rw [segFlags]; exact ack] at h
    exact bne_eq_false_iff_eq.mp h.symm
  have synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [bit] at test
    have h := (Result.ok_injective test).symm
    rw [show (Flags.ofNat seg.flags.val).syn = true by rw [segFlags]; exact syn] at h
    exact bne_iff_ne.mp h.symm
  have noFin : (seg.flags &&& arrive.FIN) = 0#u8 := by
    have test := TcpLayerArrive.has_fin seg.flags
    rw [bit] at test
    have h := (Result.ok_injective test).symm
    rw [show (Flags.ofNat seg.flags.val).fin = false by rw [segFlags]; exact fin] at h
    exact bne_eq_false_iff_eq.mp h.symm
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
  rw [admittedSeg] at guard
  have noSynDiscard : discardsSyn arriving.arrival = false := by
    unfold HostForm.Arriving.arrival
    dsimp only [arriving]
    rw [broadcast, sourceValid, ← netOf_source_of_network network]
    unfold discardsSyn
    cases net <;> exact (Result.ok_injective guard).symm
  have eligible : (discardsBroadcast arriving.arrival || discardsSyn arriving.arrival) = false :=
    Bool.or_eq_false_iff.mpr ⟨unicast, noSynDiscard⟩
  have lone : arriving.seg.header.flags.syn = true ∧ arriving.seg.header.flags.ack = false ∧
      arriving.seg.header.flags.rst = false ∧ arriving.seg.header.flags.fin = false := by
    change wireSegment.header.flags.syn = true ∧ wireSegment.header.flags.ack = false ∧
      wireSegment.header.flags.rst = false ∧ wireSegment.header.flags.fin = false
    rw [header]
    exact ⟨syn, ack, rst, fin⟩
  obtain ⟨eff, stepClock, advance⟩ := TcpLayerStepClock.step_clock_spec mem host now
  have heff : eff.val = max host.clock.val (callTime now) := advance.1
  let clocked : Tcp M Bf Rn Rw Ow := { host with clock := eff }
  have ⟨nRows, hcntRows, _, readRow⟩ := slot
  have findClocked : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index) := by
    rw [TcpLayerTopHandshakeSpecs.find_for_congr (s := host) (s' := clocked) laws.rows ⟨nRows, hcntRows⟩ rfl (fun _ => rfl)]
    exact find
  have localTime : row.now.val ≤ eff.val := by
    have := prior.clock_inv.row_now_le index row slot
    omega
  have wakeFar : row.incarnation.timers.wake = seq.FAR :=
    ((rows.slot_wf index row slot).listener listens).1
  have twAtFar : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only index row slot (by simp [ClosingTimerInactive, listens])).2
  obtain ⟨ends, readEnds, _, _, endsNet⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 host.rows index
  rw [readRow] at readAgain
  obtain rfl := Result.ok_injective readAgain
  obtain ⟨cnt1, read1⟩ := laws.rows.2.1 host.rows index row back mutate { row with now := eff }
  let row1 : conn.Conn Bf Rn := { row with now := eff }
  have reportsIdem : (row.reports.pending || host.reports_owed) = host.reports_owed := by
    cases hr : host.reports_owed
    · rw [prior.host_queue.reports_owed_sound hr index row slot]; rfl
    · exact Bool.or_true _
  have adviceIdem : (row.incarnation.retrans.negative_advice_owed || host.advice_owed) = host.advice_owed := by
    cases ha : host.advice_owed
    · rw [prior.host_queue.advice_owed_sound ha index row slot]; rfl
    · exact Bool.or_true _
  let ticked : Tcp M Bf Rn Rw Ow := { clocked with rows := back (some row1) }
  have tickKeep : Tcp.tick_row_for_take mem clocked index eff = ok (false, ticked) := by
    have noWake : ¬ (row.incarnation.timers.wake ≤ eff ∧ row.incarnation.timers.wake < seq.FAR) := by
      rw [wakeFar]; simp
    have noTw : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
      rw [twAtFar]; simp
    have openRow : row.incarnation.state ≠ .Closed := by rw [show row.incarnation.state = .Listen from listens]; nofun
    have clockMax : (if eff > row.now then eff else row.now) = eff := by
      split
      · rfl
      · rename_i hnot
        have heq : row.now.val = eff.val := by
          have : ¬ (row.now.val < eff.val) := hnot
          omega
        exact (UScalar.eq_of_val_eq heq.symm).symm
    have htk := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec
      mem clocked index eff row back mutate noWake noTw openRow
    rw [clockMax] at htk
    simpa [ticked, clocked, row1, reportsIdem, adviceIdem] using htk
  have readTicked : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows index = ok (some row1) := by
    dsimp only [ticked]; rw [read1 index, ite_eq_left rfl]
  obtain ⟨observedRow2, back2, readAgain2, mutate2⟩ := laws.rows.1 ticked.rows index
  rw [readTicked] at readAgain2
  obtain rfl := Result.ok_injective readAgain2
  obtain ⟨cnt2, read2⟩ := laws.rows.2.1 ticked.rows index row1 back2 mutate2 row1
  have sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back2 (some row1)) =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows :=
    cnt2.trans cnt1
  have rowsRead : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row1)) j =
      if j = index then ok (some row1)
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows j := by
    intro j
    rw [read2 j]
    by_cases hji : j = index
    · subst hji; simp
    · simp only [hji, ↓reduceIte]; dsimp only [ticked]; rw [read1 j, ite_eq_right hji]
  have mappedPeer : mapped_peer ends = ok true := by
    rw [TcpLayerMappedPeer.mapped_peer_eq,
      TcpLayerMappedPeer.mapped_of_swap (net := net) endsNet, mapped]
  have listened : listen_with_mtu bR bM eR eM row1 ticked.key decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends eff deviceMtu =
        ok (.None, row1) :=
    TcpLayerDeviceMss.listen_with_mtu_mapped bR bM eR eM row1 ticked.key _ _ _ seg ends eff deviceMtu
      (by rw [noRst]; rfl) (by rw [noAck]; rfl) (bne_iff_ne.mpr synSet) (by rw [noFin]; rfl) mappedPeer
  have answered : arrive_row_with_mtu bR bM eR eM row1 ticked.key ticked.micros decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce (TcpEffect.rowSynOffer row1 seg) eff
      deviceMtu = ok (.None, row1) :=
    TcpLayerListenMtu.listener_row_reads_with_mtu bR bM eR eM row1 ticked.key decoded seg bytes net ce
      eff deviceMtu ends readEnds listens wakeFar (Nat.le_refl _) (TcpLayerListenMtu.listener_still (row := row) rows slot listens)
      listened
  have quietReset : Tcp.row_would_owe_reset mem ticked index seg = ok false := by
    rw [TcpLayerRowWouldOweReset.listen_eq mem readTicked listens noRst, noAck]; simp
  have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
    rw [stamps, Option.isSome_map]
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have quiet : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem ticked index net decoded seg sy eff deviceMtu = ok ticked :=
    TcpLayerCookieQuiet.open_cookie_listener_quiet mem readTicked
      (Or.inr (Or.inr (TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack noAck)))
  have take := TcpLayerListenTakeMtu.takeOut_of_lookup mem laws (sy := sy) (ce := ce)
    (wr := false) stepClock decode segment admittedSeg (.kept findClocked tickKeep) quiet stampMarks mutate2
    (by change row1.state ≠ .TimeWait; rw [listens]; exact conn.State.noConfusion) readEnds (fun _ => quietReset)
    (fun full _ => by
      rcases fits with room | usable
      · rw [full, Slice.len_val] at room
        exact absurd room (Nat.lt_irrefl _)
      · exact TcpLayerListenMtu.syn_would_owe_reset_listen_room mem ticked readTicked listens seg _ net deviceMtu
          (by rw [stampsPresent]; exact usable))
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM row1 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun state => absurd listens state.2⟩
  have runGen := (take.2 (fun impossible => by cases impossible.2) .None row1 row1 0#u8
    none answered (TcpEffect.settle_taken_syn_same (.inr (TcpEffect.synUnsent_listen listens))) marks).1 rfl
  have runGen' : Tcp.take_general_with_mtu mem host net bytes sy ce now deviceMtu =
      ok (.Row index, { host with
        clock := eff
        rows := back2 (some row1)
        reports_owed := row1.reports.pending || host.reports_owed }) := by
    simpa [ticked, clocked] using runGen
  have run : Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu =
      ok (.Row index, { host with
        clock := eff
        rows := back2 (some row1)
        reports_owed := row1.reports.pending || host.reports_owed }) := by
    obtain ⟨-, b, hb, hsynb⟩ := TcpLayerListenMtu.syn_byte_of_received wire (by rw [header]; exact syn)
    have devEq := prior.clock_inv.device_mtu_eq
    conv_lhs => rw [devEq]
    by_cases hz : deviceMtu = 0#u32
    · subst hz
      rw [TcpEffect.Tcp.take_with_mtu_zero, TcpLayerTakeWithCe.take_with_ce_eq]
      cases ce with
      | true =>
        simp only [↓reduceIte]
        exact TcpLayerTakeGeneral.of_run mem (TcpLayerTakeGeneral.to_run_with_mtu mem runGen')
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨eff0, hclk0, htake0⟩ := TcpLayerTopHandshakeArriveBase.take_falls_to_general_of_syn mem host
          net bytes sy now (TcpLayerArriveSynMtu.syn_octet hb hsynb)
        rw [htake0]
        have hstep0 : Tcp.step_clock mem { host with clock := eff0 } eff0 = ok (eff0, { host with clock := eff0 }) :=
          TcpLayerStepClock.step_clock_at_clock mem rfl
        rw [hclk0] at stepClock
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective stepClock)
        exact TcpLayerTakeGeneral.of_run mem
          (TcpLayerArriveSynMtu.run_restep (hclk0.trans hstep0.symm)
            (TcpLayerTakeGeneral.to_run_with_mtu mem runGen'))
    · rw [TcpEffect.Tcp.take_with_mtu_general mem host net bytes sy ce now deviceMtu hz
        (Or.inr ⟨b, hb, hsynb⟩)]
      exact runGen' 
  obtain ⟨suffix, related, atTime, onTime, records⟩ :=
    TcpLayerTopRowsInvPlusArrive.observe_listener_mapped_syn_with now eff proto dg prior heff slot listens
      sameCount rowsRead network (listenerTakes_of_find_for laws.rows slot listens find)
      pair rfl inputLocal accepted eligible lone mapped below reads rows notBefore due
  have formClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = eff.val := by
    unfold Rfc.clock; rw [← prior.clock_inv.clock_eq, heff, Nat.max_comm]
  rw [← formClock] at atTime onTime
  refine ⟨_, suffix, run, by simpa only [answer] using related, atTime, onTime, records, ?_⟩
  refine TcpLayerTopJoin.RowsRel.of_reads (fun _ _ => rfl) sameCount fun j => ?_
  by_cases selected : j = index
  · subst j
    exact .inr ⟨row, row1, readRow, by rw [rowsRead index, ite_eq_left rfl], rfl⟩
  · exact .inl (by simpa only [ite_eq_right selected] using rowsRead j)

/-- A listener selected directly on `host` (without a prior timeout) drops a
lone SYN from a mapped peer, unpacking `arrive_transport_setup`. -/
theorem listener_mapped_run_direct {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {index : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {ce : Bool}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port =
      ok (some index))
    (slot : SlotSome mem host index row) (listens : row.state = .Listen)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (mapped : TcpEffect.mappedOf net = true)
    (fits : host.owed_len.val < ((owedLaw laws).view host.owed).length ∨
      TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (prior : TcpTopRel mem laws config key cookieKey deviceMtu host l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws host cs l)
    (due : DueInv deviceMtu mem laws host cs l) :
    ∃ final suffix, Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu =
        ok (.Row index, final) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu final (l ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) suffix ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l suffix
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∧
      RecordsStep mem laws config key cookieKey deviceMtu host cs final (l ++ suffix) ∧
      TcpLayerTopJoin.RowsRel mem (fun _ old next => next.incarnation.wait_v6 = old.incarnation.wait_v6) host final := by
  obtain ⟨src', dst', net', bytes', _, _, input, addresses', network', data',
    _, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, _⟩ :=
      arrive_transport_setup mem proto dg h
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [data] at data'
  obtain rfl := Result.ok_injective data'
  obtain ⟨next, suffix, run, rel, atTime, onTime, records, stable⟩ :=
    listener_mapped_run_direct_core now proto dg network syns decode admitted inputBytes
      inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet below find slot listens
      rst ack syn fin mapped fits prior reads rows notBefore due
  exact ⟨next, suffix, run, rel, atTime, onTime, records, stable⟩

#print axioms listener_mapped_run_of_lookup
#print axioms listener_mapped_run_after_timeout
#print axioms listener_mapped_run_direct_core
#print axioms listener_mapped_run_direct

end TcpLayerListenMappedAfterTimeout
