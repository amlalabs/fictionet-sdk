import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Lemmas.Handshake.Listen.SynByte
import TcpLayer.Lemmas.Handshake.Listen.IgnoredRoute
import TcpLayer.Lemmas.Handshake.Listen.NoRoomReply
import TcpLayer.Lemmas.Handshake.Listen.UntakenMtu
import TcpLayer.Lemmas.Handshake.Listen.UndecodedRoute
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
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
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Discarded
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntaken
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Step.Data.Arrive.Cookie.NoRow
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Records.ArriveIcmpPlus
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ArriveTransportListenerZeroMss
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.Backpressure
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.RecordsPreservedArriveOfLeaves
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Effect.Conn.V6Arrival

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeArrivalRoute

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The actual slot found by a decoded transport arrival in the handshake
phase. A closed port is represented by a failed lookup. -/
inductive TransportTarget {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (host : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop where
  | closedPort (find : Tcp.find_for mem host net sp dp = ok none)
  | listen (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .Listen)
  | synSent (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynSent)
  | synReceived (slot : Usize) (row : conn.Conn Bf Rn)
      (find : Tcp.find_for mem host net sp dp = ok (some slot))
      (selected : SlotSome mem host slot row) (state : row.state = .SynReceived)

variable {M Bf Rn Rw Ow : Type}

/-- The native lookup of a decoded and admitted handshake segment can find a
listener or one of the two handshake states. The phase premise rules out the
actual selected slot being a data or closing row. -/
theorem phase_one_transport_target
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (syns : Syns)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (phase : IsPhase1Arrival mem host (.Upward (.Transport proto dg)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (readSyns : syns_of dg = ok syns)
    (admitSyn : syn_ignored decoded.fields.flags syns net = ok false) :
    TransportTarget mem host net decoded.fields.source_port decoded.fields.destination_port := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, countRead, _⟩ := rows.count_ok
  obtain ⟨found, find, selected, _⟩ := find_for_spec laws.rows host count countRead
    net decoded.fields.source_port decoded.fields.destination_port
  cases found with
  | none => exact .closedPort find
  | some slot =>
    obtain ⟨row, atSlot, matching⟩ := selected slot rfl
    let fin := (decoded.fields.flags.val &&& arrive.FIN.val) != 0
    have target : TargetsRow mem host (.Upward (.Transport proto dg)) slot row fin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, syns, rfl, addresses, network, datagram,
        decode, readSyns, admitSyn, find, atSlot, rfl⟩
    have notData : ¬ IsOpenDataState row.state := by
      intro isData
      cases flag : fin <;> rw [flag] at target
      · exact phase.1 ⟨slot, row, target, isData⟩
      · exact phase.2 ⟨slot, row, true, target, Or.inr ⟨isData, rfl⟩⟩
    have notClosing : ¬ IsClosingState row.state := fun isClosing =>
      phase.2 ⟨slot, row, fin, target, Or.inl isClosing⟩
    cases state : row.state with
    | Closed =>
      rcases matching with connection | ⟨listener, _⟩
      · exact False.elim (by simpa [state, HasFourTuple] using connection.1)
      · exact False.elim (by simpa [state] using listener.1)
    | Listen => exact .listen slot row find atSlot state
    | SynSent => exact .synSent slot row find atSlot state
    | SynReceived => exact .synReceived slot row find atSlot state
    | Established | FinWait1 | FinWait2 | CloseWait =>
      exact False.elim (notData (by simp [state, IsOpenDataState]))
    | Closing | LastAck | TimeWait =>
      exact False.elim (notClosing (by simp [state, IsClosingState]))

#print axioms phase_one_transport_target

/-- The listener selected in storage owns the RFC listening endpoint for
this decoded pair. -/
theorem selected_listener_dispatch {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (slot : Usize) (row : conn.Conn Bf Rn)
    (network : network_of src dst = ok (some net))
    (find : Tcp.find_for mem host net sp dp = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs log) :
    dp = row.ends.local_port ∧ ∀ incoming : HostForm.Arriving,
      incoming.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat dp.val⟩, ⟨tcpToAddr src, UInt16.ofNat sp.val⟩⟩ →
      discardsSyn incoming.arrival = false → discardsBroadcast incoming.arrival = false →
      ∃ listener, Lookup.Dispatch (held cs (toHostLog log)) incoming.pair incoming.arrival (.listen listener) ∧
        Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) := by
  obtain ⟨count, countRun, _⟩ := rows.count_ok
  obtain ⟨lookup, lookupRun, found, _⟩ := find_for_spec laws.rows host count countRun net sp dp
  rw [find] at lookupRun
  obtain rfl := TcpLayerArrive.ok_inj lookupRun
  obtain ⟨selectedRow, selectedSlot, matchResult⟩ := found slot rfl
  have rowRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows slot = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  obtain ⟨_, _, _, selectedRead⟩ := selectedSlot
  have selectedEq : selectedRow = row := Option.some.inj (TcpLayerArrive.ok_inj (selectedRead.symm.trans rowRead))
  subst selectedRow
  obtain ⟨listenerMatch, noConn⟩ : MatchesPeerListen row net dp ∧
      ∀ j other, SlotSome mem host j other → ¬ MatchesPeerConn other net sp dp := by
    rcases matchResult with conn | listener
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, state] at conn)
    · exact listener
  refine ⟨listenerMatch.2.1.symm, fun incoming pair admitted unicast => ?_⟩
  let listener : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have named : Holds cs (toHostLog log) (slotRecordId slot row) (.listen listener) :=
    congrArg Lookup.Records.listening (recordAt_listen reads rows selected state)
  refine ⟨listener, ⟨?_, ?_, ?_, ?_⟩, named⟩
  · simp only [Lookup.discardsIngress]
    exact Bool.or_eq_false_iff.mpr ⟨unicast, admitted⟩
  · intro heldPair
    obtain ⟨j, other, stored, state, endpoints⟩ :=
      (mem_held_tcbs_iff reads rows incoming.pair).mp heldPair
    rw [pair] at endpoints
    exact noConn j other stored ((matchesPeerConn_iff_endsToPair other src dst net _ _ network).mpr ⟨state, endpoints⟩)
  · exact (mem_held_listening_iff reads rows listener).mpr ⟨slot, row, selected, state, rfl⟩
  · rw [pair]
    exact ((matchesPeerListen_iff_takes row src dst net _ _ network).mp listenerMatch).2

/-- The actual rejected SYN leaves the offer pending when the selected
listener's reset ring is full. The policy readback relates the native
listener's Timestamp setting to the selected host record. -/
theorem arrive_phase_one_listener_zero_mss_full {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (ce : Bool)
    (input : SegmentIn) (slot : Usize) (row : conn.Conn Bf Rn)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (network : network_of src dst = ok (some net))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (synsRead : syns_of dg = ok sy)
    (admission : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (full : host.owed_len.val = ((owedLaw laws).view host.owed).length)
    (rejected : ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded)
    (rst : (Flags.ofNat decoded.fields.flags.val).rst = false)
    (ack : (Flags.ofNat decoded.fields.flags.val).ack = false)
    (syn : (Flags.ofNat decoded.fields.flags.val).syn = true)
    (fin : (Flags.ofNat decoded.fields.flags.val).fin = false)
    (timestampOffer : ∀ cs,
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu host cs log →
      row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (inputBytes : input.bytes = tcpOcts bytes.val)
    (inputLocal : input.ip.localAddress = tcpToAddr dst)
    (unicast : input.facts.broadcastDestination = false)
    (broadcast : input.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup))
    (sourceValid : input.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup))
    (pairNet : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net)))
    (below : tcpReading.below (downs events) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst) input))
    (finish : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next))
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨segment, received, header, options⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept segment) := by
    cases net <;> exact received
  have flags : segment.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  let incoming : HostForm.Arriving := ⟨tcpToAddr src, tcpToAddr dst, input, segment⟩
  have incomingPair : incoming.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ := by
    simp [incoming, Arriving.pair, header]
  have accepted : incoming.Accepted := ⟨netSwap (netOf net),
    by rw [incomingPair]; exact pairNet _ _,
    by change Received _ input.bytes (.accept segment)
       rw [inputBytes]
       exact received_swap (netOf net) _ _ receivedWire⟩
  obtain ⟨actualSy, actualSyns, guardWire⟩ :=
    TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags segment flags
  have synEq : actualSy = sy := TcpLayerArrive.ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  rw [admission] at guardWire
  have admitted : discardsSyn incoming.arrival = false := by
    have actual : discardsSyn
        ({ segment := segment
           broadcastDestination := (match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
           sourceValid := (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) && !(netSwap (netOf net)).remoteGroup
           sourceUnspecified := unspecifiedSource (netOf net).localAddress } : Arrival) = false := by
      cases net <;> exact (TcpLayerArrive.ok_inj guardWire).symm
    rw [netOf_source_of_network network] at actual
    simpa [discardsSyn, HostForm.Arriving.arrival, incoming, broadcast, sourceValid] using actual
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  obtain ⟨listener, dispatch, named⟩ :=
    (selected_listener_dispatch src dst net _ _ slot row network find selected state reads rows).2
      incoming incomingPair admitted unicast
  have rowRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows slot = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  have initial : segment.isInitialSyn = true := by simp [Segment.isInitialSyn, flags, ack, syn]
  refine TcpLayerTopHandshakeListenBackpressure.arrive_listen_reset_full_of_guard (v6ev := v6ev)
    now proto dg src dst net bytes sy ce input decoded slot row rel prepare network decode admission find
    selected state full inputBytes below (Or.inr ?_) finish
  intro sg readSegment
  have guard : Tcp.syn_would_owe_reset mem host slot sg decoded.options.mss net deviceMtu = ok true :=
    TcpLayerListenMtu.syn_would_owe_reset_listen_rejected_flags mem host rowRead state decode readSegment
      syn rst fin rejected
  -- RFC 9293 section 3.7.1: MMS_S at OPEN (device MSS + 20) leaves the SYN no send room, so
  -- the form lets the listener hold the SYN while its reset ring is full.
  refine ⟨guard, TcpProtoSpec.HostCalls.controlOnly_of_listenSynNeedsReset reads
    ⟨segment, slotRecordId slot row, listener, inputLocal, accepted, initial, by rw [flags]; exact rst,
      dispatch, named, ?_⟩⟩
  exact TcpLayerTopHandshakeArriveListenSyn.noSendRoom_of_rejected row decoded segment rejected options
    (timestampOffer cs reads rows) (TcpLayerTopHandshakeArriveListenSyn.mmsSAtOpen_of_network _ _ _ network)

/-- Dispatch a decoded handshake arrival through the native selection.
The two connected handshake states are passed to their respective
continuations at the exact translated lookup. -/
theorem arrive_phase_one_transport_decoded
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (carried : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (phase : IsPhase1Arrival mem host (.Upward (.Transport proto dg)))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (listenerTimestamp : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem host slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey deviceMtu host cs log →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (synSent : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynSent →
      ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)))
    (synReceived : ∀ (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem host slot row → row.state = .SynReceived →
      ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)))
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)) := by
  have rel := carried.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, sy, ce, input, addrRead, netRead, dataRead,
    synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _, finish⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (TcpLayerArrive.ok_inj (netRead.symm.trans network))
  have bytesEq := TcpLayerArrive.ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  have finishUnicast : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next) →
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next) :=
    fun r next ht => TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem host next now proto dg
      addresses network datagram synsRead ceRead (by rw [rel.clock_inv.device_mtu_eq] at *; exact ht) unicast
  have finishMtu (r : Arrived) (next : Tcp M Bf Rn Rw Ow)
      (run : Tcp.take_with_mtu mem host net bytes sy ce now host.device_mtu = ok (r, next)) :
      (tcpTakes mem).arrive host now (.Upward (.Transport proto dg)) = ok (.Done, next) :=
    TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem host next now proto dg addresses
      network datagram synsRead ceRead run unicast
  obtain ⟨seg, received, header, optRep⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨actualSy, actualSyns, synCheck⟩ := TcpLayerHost.syn_ignored_rfc dg net decoded.fields.flags seg flags
  have synEq := TcpLayerArrive.ok_inj (actualSyns.symm.trans synsRead)
  subst actualSy
  obtain ⟨ignore, ignored⟩ : ∃ ignore : Bool,
      syn_ignored decoded.fields.flags sy net = ok ignore := ⟨_, synCheck⟩
  cases ignore
  · have target := phase_one_transport_target proto dg src dst net bytes decoded sy rel phase
      addresses network datagram decode synsRead ignored
    have cap := rel.clock_inv.owed_len_le
    cases target with
    | closedPort find =>
      exact arrive_transport_no_row now proto dg src dst net bytes sy ce input decoded seg rel prepare
        network decode synsRead ignored find receivedWire header optRep inputBytes inputLocal
        (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
    | listen slot row find selected state =>
      let f := Flags.ofNat decoded.fields.flags.val
      by_cases pure : f.rst = false ∧ f.ack = false ∧ f.syn = true ∧ f.fin = false
      · by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded
        · exact (TcpLayerTopRowsInvPlusArrive.arrive_listen_syn_usable_plus (v6ev := v6ev) now proto dg src dst net
            bytes decoded sy slot row carried addresses network datagram decode unicast synsRead
            ignored find selected state pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 usable).toArriveObl
        · by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
          · obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
            have port := (selected_listener_dispatch src dst net _ _ slot row network find selected state reads rows).1
            exact TcpLayerTopHandshakeArriveListenSyn.arrive_transport_listener_zero_mss
              now proto dg src dst net bytes sy ce input decoded slot row rel
              network decode ignored find selected state port room usable synsRead inputBytes
              (broadcast.trans unicast) broadcast sourceValid
              (fun _ incoming reads rows => (selected_listener_dispatch src dst net _ _ slot row
                network find selected state reads rows).2 incoming)
              (listenerTimestamp slot row selected state) pure.1 pure.2.1 pure.2.2.1 pure.2.2.2
              inputLocal pairNet below finishMtu
          · have full := Nat.le_antisymm cap (Nat.le_of_not_gt room)
            exact arrive_phase_one_listener_zero_mss_full (v6ev := v6ev) now proto dg src dst net bytes decoded sy ce
              input slot row rel prepare network decode synsRead ignored find selected state full usable
              pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 (listenerTimestamp slot row selected state)
              inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet below finishUnicast
      · have nonSyn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
            seg.header.flags.syn = false ∨ seg.header.flags.fin = true := by
          rw [flags]
          change f.rst = true ∨ f.ack = true ∨ f.syn = false ∨ f.fin = true
          by_cases rst : f.rst = true
          · exact Or.inl rst
          · by_cases ack : f.ack = true
            · exact Or.inr (Or.inl ack)
            · by_cases syn : f.syn = true
              · exact Or.inr (Or.inr (Or.inr (Bool.eq_true_of_not_eq_false fun fin =>
                  pure ⟨Bool.eq_false_iff.mpr rst, Bool.eq_false_iff.mpr ack, syn, fin⟩)))
              · exact Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr syn)))
        by_cases room : host.owed_len.val < ((owedLaw laws).view host.owed).length
        · exact arrive_transport_listen_non_syn (v6ev := v6ev) now proto dg src dst net bytes sy ce input decoded seg
            slot row rel network decode synsRead ignored find selected state nonSyn
            (fun _ => room) receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
            below finishUnicast
        · by_cases reset : f.rst = false ∧ f.ack = true
          · have full : host.owed_len.val = ((owedLaw laws).view host.owed).length := by omega
            exact TcpLayerTopHandshakeListenBackpressure.arrive_listen_reset_full (v6ev := v6ev) now proto dg
              src dst net bytes sy ce input decoded slot row rel prepare network decode ignored find
              selected state full reset.1 reset.2 addresses datagram synsRead unicast inputBytes below
              finishUnicast
          · refine arrive_transport_listen_non_syn (v6ev := v6ev) now proto dg src dst net bytes sy ce input decoded seg
              slot row rel network decode synsRead ignored find selected state nonSyn
              ?_ receivedWire header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet
              below finishUnicast
            rw [flags]
            exact fun flagsReset => False.elim (reset flagsReset)
    | synSent slot row find selected state => exact synSent sy slot row synsRead ignored find selected state
    | synReceived slot row find selected state => exact synReceived sy slot row synsRead ignored find selected state
  · -- An ignored SYN reads no device MTU: its `take_with_ce` run is the run at `device_mtu`.
    have synSet : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true := by
      cases bit : ((decoded.fields.flags &&& arrive.SYN) != 0#u8)
      · rw [TcpEffect.syn_ignored_eq, TcpLayerHas.has_eq, bit] at ignored
        simp at ignored
      · rfl
    have synWire : seg.header.flags.syn = true := by
      have test := TcpLayerArrive.has_syn decoded.fields.flags
      rw [TcpLayerHas.has_eq] at test
      rw [flags, ← Result.ok_injective test]
      exact synSet
    obtain ⟨_, b, octet, synOctet⟩ := TcpLayerListenMtu.syn_byte_of_received receivedWire synWire
    exact arrive_transport_ignored now proto dg src dst net bytes sy ce input decoded seg rel
      hostTime decode synsRead ignored receivedWire header inputBytes inputLocal broadcast sourceValid
      pairNet below (fun r s' ht => finishUnicast r s'
        (TcpLayerListenMtu.take_with_mtu_of_take_with_ce_ignored mem host.device_mtu octet synOctet decode
          ignored (by cases ce <;> simpa [TcpLayerTakeWithCe.take_with_ce_eq] using ht)))

#print axioms arrive_phase_one_transport_decoded

/-- Classify decoded group traffic before dispatching to rows. Invalid
segments retain the decoder's exact reason for either destination. -/
theorem arrive_transport_of_decoded
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu host log events)
    (decoded : ∀ (src dst : fictionet_core.addresses.Address)
      (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
      (d : fictionet_proto_tcp.segment.Decoded),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg))) :
    ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg)) := by
  obtain ⟨src, dst, net, bytes, sy, ce, input, addresses, network, datagram,
    synsRead, ceRead, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, -⟩ :=
      arrive_transport_setup mem proto dg events
  obtain ⟨read, decode, decodedWire⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
  obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerStepClock.step_clock_spec mem host now
  have hostTime : ∀ event ∈ toHostLog log, ∀ time, event.time = some time →
      time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock log now := by
    intro event member time recorded
    have before := rel.clock_inv.host_time_le event member time recorded
    rw [rel.clock_inv.clock_eq] at before
    exact Nat.le_trans before (Nat.le_max_right _ _)
  cases read with
  | Ok d =>
    cases group : input.facts.broadcastDestination with
    | false => exact decoded src dst net bytes d addresses network datagram decode (broadcast.symm.trans group)
    | true =>
      obtain ⟨seg, received, _, _⟩ := decodedWire
      have wire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
        cases net <;> exact received
      exact arrive_transport_group now eff proto dg src dst net bytes input seg rel effVal
        hostTime (clockOnly host now eff group clock) group inputBytes inputLocal pairNet below wire
  | Err e =>
    have reason : TcpSegmentRfc.errOf e = decodeErrorOf e := by cases e <;> rfl
    have wire : Received (netOf net) (tcpOcts bytes.val) (.drop (decodeErrorOf e)) := by
      rw [← reason]
      have checked := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Err e) decode
      cases net <;> exact checked
    cases group : input.facts.broadcastDestination with
    | false =>
      exact TcpLayerTopHandshakeArriveDiscarded.arrive_transport_discarded now proto dg src dst
        net bytes sy ce input e rel hostTime decode inputBytes inputLocal pairNet below wire
        (fun r s' ht => TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu (r := r) mem host s' now
          proto dg addresses network datagram synsRead ceRead
          (TcpLayerArriveSynMtu.take_with_mtu_of_take_with_ce_undecoded (r := r) laws host.device_mtu
            rel.clock_inv.cookie_ack_mtu_zero
            (by obtain ⟨_, _, rows, _, _⟩ := rel.witness; obtain ⟨n, counted, -⟩ := rows.count_ok
                exact ⟨n, counted⟩)
            (TcpLayerFlow.oneConnection_of_topRel rel net) decode (by
              cases ce
              · rw [TcpLayerTakeWithCe.take_with_ce_eq]; simpa using ht
              · simpa using ht))
          (broadcast.symm.trans group))
    | true =>
      exact arrive_transport_discarded_same now eff proto dg src dst net bytes input e rel effVal
        hostTime (clockOnly host now eff group clock) inputBytes inputLocal pairNet below wire

#print axioms arrive_transport_of_decoded

/-- A connected handshake arrival receives the original datagram and each
translated equation selecting its slot before any timer work. -/
def ConnectedHandshakeArrival
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (host : Tcp M Bf Rn Rw Ow) (log : List (CallsEv Msg)) (events : List LayerEv)
    (now : U64) (state : conn.State) : Prop :=
  ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem host slot row → row.state = state →
    TcpEffect.V6Device net deviceMtu →
    ArriveObl mem laws config key cookieKey deviceMtu host log events now (.Upward (.Transport proto dg))

/-- Dispatch the Phase 1 arrival obligation across all public input
constructors, with a continuation for each connected handshake state. -/
theorem arrive_phase_one
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (input : Bl)
    (carried : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (phase : IsPhase1Arrival mem host input)
    (prepare : 0 < host.owed_len.val → (OwesPrepare (tcpTakes mem) host now ∨ HeldBack (tcpTakes mem) host now))
    (listenerTimestamp : ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem host slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog log) cs (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey deviceMtu host cs log →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId slot row))
    (synSent : ConnectedHandshakeArrival mem laws config key cookieKey deviceMtu host log events now .SynSent)
    (synReceived : ConnectedHandshakeArrival mem laws config key cookieKey deviceMtu host log events now .SynReceived)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu input) :
    ArriveObl mem laws config key cookieKey deviceMtu host log events now input := by
  have rel := carried.toRel
  cases input with
  | ProbeDue protocol notice => exact arrive_probe_due now protocol notice rel
  | Upward up =>
    cases up with
    | Error protocol error =>
      exact (TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_plus now protocol error carried).toArriveObl
    | Transport protocol datagram =>
      refine arrive_transport_of_decoded now protocol datagram rel ?_
      intro src dst net bytes decoded addresses network data decode unicast
      have v6ev : TcpEffect.V6Device net deviceMtu :=
        TcpEffect.v6Device_of_arrival v6ev addresses network
      exact arrive_phase_one_transport_decoded (v6ev := v6ev) now protocol datagram src dst net bytes decoded
        carried phase addresses network data decode unicast prepare listenerTimestamp
        (synSent protocol datagram src dst net bytes decoded · · · addresses network data decode unicast
          · · · · · v6ev)
        (synReceived protocol datagram src dst net bytes decoded · · · addresses network data decode unicast
          · · · · · v6ev)

#print axioms arrive_phase_one

/-- Every Phase 1 arrival of every related state. The reply queue's
`OwesPrepare` comes from `Layer.prepare` answering at the arrival state,
which `Phase4Timers.prepare_step` gives for every related state. The
listener Timestamp readback and the two connected handshake states stay
continuations. -/
theorem arrive_handshake_of_continuations
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (prepareTotal : ∀ {s l h} (now : U64), TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s'))
    (listenerTimestamp : ∀ {s l h}, TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
        RowsInv mem laws config key cookieKey deviceMtu s cs l →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId slot row))
    (synSent : ∀ {s l h} (now : U64), TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      ConnectedHandshakeArrival mem laws config key cookieKey deviceMtu s l h now .SynSent)
    (synReceived : ∀ {s l h} (now : U64), TcpTopRel mem laws config key cookieKey deviceMtu s l h →
      ConnectedHandshakeArrival mem laws config key cookieKey deviceMtu s l h now .SynReceived) :
    ∀ {s l h} (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      IsPhase1Arrival mem s b →
      TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  fun now b carried phase v6ev =>
    let rel := carried.toRel
    arrive_phase_one (v6ev := v6ev) now b carried phase
      (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now rel pos
        (prepareTotal now rel))
      (listenerTimestamp rel) (synSent now rel) (synReceived now rel)

#print axioms arrive_handshake_of_continuations

end TcpLayerTopHandshakeArrivalRoute
