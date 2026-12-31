import TcpLayer.Lemmas.Dispatch.FreeKept
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.FirstValues
import TcpLayer.Lemmas.Handshake.Specs.FreeOfSyn
import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Lemmas.Handshake.Listen.MappedPeer
import TcpLayer.Lemmas.Handshake.Arrive.Base.MappedSource
import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffPublic
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitPublicTake
import TcpLayer.Lemmas.Close.Arrive.TimeWait.LiveTickWithRecords
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Match.AcceptSynRowMatchesIncCore
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Effect.Conn.V6Arrival
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Tcp.PlanRowWaiter

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpSegmentRfc (netOf)
open TcpLayerTopInv TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveReopen
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenSynTrace
open TcpLayerTopHandshakeArriveBase (netSwap)
open TcpLayerTopRowsInvPlus
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken (decode_received_ok_hdr_facts seg_of_spec find_for_conn_ends find_for_congr_ok)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveHandoff

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A selected native handoff uses the ordinary listener receive for the
decoded packet and records the donor close in the same public arrival. -/
theorem public_handoff_of_selected_decoded
    {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {original start clocked stepped : Tcp M B E R O}
    {donor listener : Usize} {previous : conn.Conn B E} {prior : Inc Msg}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {traffic : U8} {offers : Bool}
    {now clock : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {wire : Segment} {packet : SegmentIn} {input : Bl}
    {cs : Nat → List (Inc Msg)} {l beforeEvents : List (CallsEv Msg)} {h : List LayerEv}
    (before : TcpTopRel mem laws config key cookieKey deviceMtu stepped (l ++ beforeEvents) h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ beforeEvents)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu stepped cs (l ++ beforeEvents))
    (timing : NotBeforeInv deviceMtu mem laws stepped cs (l ++ beforeEvents))
    (due : DueInv deviceMtu mem laws stepped cs (l ++ beforeEvents))
    (publicRun : ∀ result after, TcpEffect.takeGeneral mem start net bytes syns traffic now deviceMtu =
      ok (result, after) → Tcp.arrive_ready mem original now input = ok (.Done, after))
    (clockRead : Tcp.step_clock mem start now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (findDonor : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some donor))
    (tick : Tcp.tick_row_for_take mem clocked donor clock = ok (false, stepped))
    (atClock : stepped.clock = clock)
    (donorActive : ActiveRowInc deviceMtu mem laws stepped cs (l ++ beforeEvents) donor previous prior)
    (timeWait : previous.state = .TimeWait)
    (notDue : TcpLayerTopCloseSpec.isTimeWaitDue previous stepped.clock = false)
    (donorRoute : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok previous.ends)
    (selected : Tcp.time_wait_handoff mem stepped donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss deviceMtu = ok (offers, some listener))
    (network : network_of src dst = ok (some net))
    (received : Received (netOf net) (tcpOcts bytes.val) (.accept wire))
    (header : wire.header = TcpSegmentRfc.hdrOf decoded.fields)
    (options : TcpSegmentRfc.Rep decoded.options wire.options)
    (donorPair : prior.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (destination : (netSwap (netOf net)).localAddress = tcpToAddr dst)
    (unicast : (netSwap (netOf net)).localGroup = false)
    (localAddress : packet.ip.localAddress = tcpToAddr dst)
    (returnRoute : packet.facts.returnRoute = none)
    (admitted : discardsSyn (HostForm.Arriving.mk (tcpToAddr src) (tcpToAddr dst) packet wire).arrival = false)
    (broadcast : packet.facts.broadcastDestination = false)
    (below : tcpReading.below (downs h) (.record input) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst)
        ((listenSynRx clock.val
          (HostForm.Arriving.mk (tcpToAddr src) (tcpToAddr dst) packet wire).arrival
          bytes decoded offers).input packet.ip)))
    (prefixTime : clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (prefixAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At clock.val beforeEvents)
    (prefixOnTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l beforeEvents clock.val clock.val)
    (prefixRecords : RecordsInv deviceMtu laws original cs → RecordsInv deviceMtu laws stepped cs)
    (prefixOther : ∀ j, j ≠ donor →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row original.rows j)
    (apart : wire.header.flags.rst = false → wire.header.flags.ack = false → wire.header.flags.syn = true →
      NoneOwed (l ++ beforeEvents) prior.pair)
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    TimeWaitTakenRecords mem laws config key cookieKey deviceMtu original cs l h now input := by
  have unmapped : TcpEffect.mappedOf net = false := by
    obtain ⟨routeEnds, routeCall, _, _, routeNetwork⟩ :=
      TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
    obtain ⟨_, _, _, read⟩ := donorActive.slot
    obtain ⟨_, _, _, _, may, _⟩ := TcpEffect.time_wait_handoff_selected mem read timeWait selected
    rw [TcpLayerTier1.may_hand_off_time_wait_eq] at may
    have same := Result.ok_injective (routeCall.symm.trans donorRoute)
    rw [← TcpLayerMappedPeer.mapped_of_swap (net := net) (ends := routeEnds) (by
      cases net <;> exact routeNetwork), same]
    have hmay := (Bool.and_eq_true_iff.mp (Result.ok_injective may)).1
    cases hnet : previous.incarnation.ends.network with
    | V4 _ _ => simp [TcpLayerMappedPeer.mapped, conn.Conn.ends, hnet]
    | V6 _ peer =>
      rw [hnet] at hmay
      simpa [TcpLayerMappedPeer.mapped, conn.Conn.ends, hnet] using hmay
  obtain ⟨next, closed, prepared, accepted, final, whole, seated, initial, ends, offset,
      listenerSlot, listenerState, listenerOffer, takes, first, _, nativeReceive, run, native, numbered⟩ :=
    accepted_handoff_of_selected (unmapped := unmapped) mem (traffic := traffic) rows reads before.clock_inv atClock network segment
      donorActive.slot timeWait selected
  have listenerRun : HandoffListenerPrepared mem next prepared initial key decoded seg net ends clock offset deviceMtu := by
    simpa only [before.clock_inv.key_eq] using nativeReceive
  obtain ⟨_, waiting, waitingLast, matched, _⟩ := (rows.slot_wf listener next listenerSlot).listener listenerState
  obtain ⟨listenerPre, listenerRecord⟩ := List.getLast?_eq_some_iff.mp waitingLast
  obtain ⟨donorPre, donorRecord⟩ := List.getLast?_eq_some_iff.mp donorActive.latest
  have waitingReads := reads.1 (slotRecordId listener next) matched.in_names
  rw [listenerRecord] at waitingReads
  have clean := listen_clean_of_history matched listenerState waitingReads
  obtain ⟨passive, _, quiet, _, _, _⟩ := matched.listen_sync listenerState
  have starts := inc_start_fresh_or_listen waitingReads quiet
  have ordinaryStart : waiting.start ≠ .reopened := by
    rcases starts with started | started <;> rw [started] <;> decide
  have waitingOk := waitingReads.incOk waiting (List.mem_append_right listenerPre List.mem_cons_self)
  let arriving : HostForm.Arriving :=
    { source := tcpToAddr src, destination := tcpToAddr dst, s := packet, seg := wire }
  let rx := listenSynRx clock.val arriving.arrival bytes decoded next.settings.offer_timestamps
  let more : RecvMore := packet.ip
  let agreed := listenSynAgreed initial (netSwap (netOf net)) decoded
  have pair : arriving.pair = prior.pair := by
    rw [donorPair]
    simp [arriving, HostForm.Arriving.pair, header, TcpSegmentRfc.hdrOf]
  have eventTimes : ∀ event ∈ entries waiting.log, event.time ≤ clock.val :=
    TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le reads
      (fun event member time known => by
        rw [← atClock]
        exact before.clock_inv.host_time_le event member time known)
      matched.in_names waiting (by rw [listenerRecord]; simp)
  obtain ⟨endsRead, endsCall, localPort, remotePort, endsNetwork⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have sameEnds : endsRead = ends := Result.ok_injective (endsCall.symm.trans listenerRun.route)
  rw [sameEnds] at localPort remotePort endsNetwork
  have selectedPort : ends.local_port = next.ends.local_port := by
    rw [localPort]
    exact (TcpLayerDispatch.u16_ofNat_inj _ _).mp takes.1.symm
  have localBound : ∀ a, boundToAddr next.bound = some a → (netSwap (netOf net)).localAddress = a := by
    intro address bound
    exact destination.trans (takes.2.1 address bound).symm
  obtain ⟨seqRead, _, flagRead, windowRead, _, _, _, stampRead⟩ :=
    TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
  have wireFlags : wire.header.flags = Flags.ofNat seg.flags.val := by rw [flagRead, header]; rfl
  have freshnessRead := run.donor_fresh
  rw [TcpLayerTier1.may_hand_off_time_wait_eq] at freshnessRead
  obtain ⟨_, scopeFresh⟩ := Bool.and_eq_true_iff.mp (Result.ok_injective freshnessRead)
  obtain ⟨scope, _⟩ := Bool.and_eq_true_iff.mp scopeFresh
  obtain ⟨syn, noAck, noRst, noFin⟩ := TcpLayerTier1.timeWaitSynScope_flags scope
  have syn : wire.header.flags.syn = true := by rw [wireFlags]; exact syn
  have noAck : wire.header.flags.ack = false := by rw [wireFlags]; exact noAck
  have noRst : wire.header.flags.rst = false := by rw [wireFlags]; exact noRst
  have noFin : wire.header.flags.fin = false := by rw [wireFlags]; exact noFin
  obtain ⟨_, mssChoice, _, shiftChoice, stampHead, stampChoice, sack, _, _⟩ :=
    TcpSegmentRfc.summary_of_rep decoded.options wire options
  have accepted :=
    accept_syn_rowMatchesInc_core (v6ev := v6ev) (arr := arriving) (seg := wire) (t := clock.val) matched clean
      listenerState network localPort selectedPort remotePort endsNetwork seqRead flagRead stampRead
      windowRead listenerRun.accept waitingOk ordinaryStart starts eventTimes localBound
      ⟨rfl, returnRoute⟩ localAddress (pair.trans donorPair) received header mssChoice shiftChoice stampChoice sack
      admitted unicast noRst noAck syn rfl (rows.next_rtt_default listener next listenerSlot)
      (timestampOffer := next.settings.offer_timestamps) (room := listenerRun.hasSendRoom)
  dsimp only at accepted
  rw [pair] at accepted
  obtain ⟨_, openedOk, ordinaryMatch⟩ := accepted
  have four : HasFourTuple previous.state := by rw [timeWait]; trivial
  have priorReading := reads.1 (slotRecordId donor previous) donorActive.in_names
  have donorHolds : prior.pair ∈ (recordAt cs (toHostLog (l ++ beforeEvents))
      (slotRecordId donor previous)).tcbs := by
    have phase := donorActive.matched.phase_eq
    rw [rowPhase, timeWait] at phase
    rw [TcpProtoSpec.HostCalls.Uniq.recordAt_tcbs priorReading donorActive.latest]
    simp [TcpProtoSpec.HostCalls.Uniq.tcbsOf, donorActive.matched.not_ended, phase]
  have listenerHolds := congrArg Lookup.Records.listening
    (TcpLayerTopHandshakeArriveDispatch.recordAt_listen reads rows listenerSlot listenerState)
  have receivedPair : pairOf prior.pair rx = prior.pair := by
    rw [donorPair]
    simp [pairOf, rx, Rx.seg, arriving, HostForm.Arriving.arrival, header, TcpSegmentRfc.hdrOf]
  have admittedWire : Lookup.discardsIngress rx.arrival = false := by
    exact Bool.or_eq_false_iff.mpr ⟨broadcast, admitted⟩
  have logged : ListenLogged
      rx (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.dropListenSynFin :=
    ⟨rfl, admitted, broadcast, noRst, noAck, syn, Or.inr noFin⟩
  have fresh := handoff_fresh_of_native reads donorActive timeWait run
    (wire := wire) (by rw [header, seqRead]; rfl) wireFlags
    (by rw [stampRead, ← stampHead]; cases decoded.options.timestamps <;> rfl)
  have tag : TagOk prior.pair (⟨some prior.pair, none, .entry (.received rx more)⟩ : Tagged Msg) := by
    apply TagOk.received
    · rw [donorPair]; change wire.header.dstPort = _; rw [header]; rfl
    · rw [donorPair]; change wire.header.srcPort = _; rw [header]; rfl
    · rw [donorPair]; exact localAddress
  obtain ⟨after, readAfter, clockAfter, queueAfter, rowsAfter, timingAfter, dueAfter, onTime, received, recordsAfter⟩ :=
    handoff_final_witness run before reads rows timing due (rx := rx) (more := more) (agreed := agreed)
      donorActive listenerSlot donorRecord listenerRecord timeWait notDue listenerState
      (congrArg UScalar.val atClock) donorRoute matched.in_names
      (by rwa [donorPair]) donorHolds listenerHolds (by rwa [donorPair]) receivedPair admittedWire logged
      (by rw [donorPair]; exact (TcpLayerTopHandshakeArriveBase.mappedSource_of_network network).trans unmapped)
      clean passive fresh rfl
      (listenSyn_firstOf (bufLaw laws) (c := { next with now := clock }) listenerState listenerRun.accept
        options.mss options.ws stampRead stampChoice) tag listenerRun (apart noRst noAck syn) atClock openedOk ordinaryMatch
  have receiverEnds := (AcceptedHandoff.listener_ends mem run).trans
    (listenerRun.endpoints.trans (Result.ok_injective (listenerRun.route.symm.trans donorRoute)))
  have receiverPair : endsToPair accepted.ends = prior.pair := by
    rw [receiverEnds]
    exact donorActive.matched.pair_eq four
  have belowRead : tcpReading.below (downs h) (.record input) =
      .host (.segment (endsToPair accepted.ends).remoteSocket.address
        (endsToPair accepted.ends).localSocket.address (rx.input more)) := by
    rw [receiverPair, donorPair]
    exact below
  have marker : seated.incarnation.wait_v6 = next.incarnation.wait_v6 := by
    have acceptedMarker := congrArg (·.1.2.1)
      (TcpEffect.refresh_cold_mask_named run.listener_refresh)
    have initMarker := congrArg (·.1.2.1)
      (TcpEffect.accept_syn_with_mtu_named listenerRun.accept).1
    calc
      seated.incarnation.wait_v6 = accepted.incarnation.wait_v6 := TcpEffect.seat_syn_iss_marker numbered.run
      _ = prepared.incarnation.wait_v6 := acceptedMarker
      _ = initial.incarnation.wait_v6 := by rw [listenerRun.prepared]
      _ = next.incarnation.wait_v6 := initMarker
  have retired (es : List (CallsEv Msg)) : TcpLayerTopJoin.RetiresWaits mem original whole es := by
    intro j old current early late _ liveRow changed
    obtain ⟨_, _, _, oldRead⟩ := early
    obtain ⟨_, _, _, currentRead⟩ := late
    by_cases listenerRow : j = listener
    · subst j
      obtain ⟨_, _, _, priorRead⟩ := listenerSlot
      rw [prefixOther listener run.distinct, oldRead] at priorRead
      obtain rfl := Option.some.inj (Library.ok_inj priorRead)
      rw [numbered.update.at_row] at currentRead
      obtain rfl := Option.some.inj (Library.ok_inj currentRead)
      exact (changed marker).elim
    · rw [numbered.update.other j listenerRow] at currentRead
      by_cases donorRow : j = donor
      · subst j
        rw [run.donor_read] at currentRead
        obtain rfl := Option.some.inj (Library.ok_inj currentRead)
        exact (liveRow run.donor_closed).elim
      · rw [run.unchanged j donorRow listenerRow, prefixOther j donorRow, oldRead] at currentRead
        obtain rfl := Option.some.inj (Library.ok_inj currentRead)
        exact (changed rfl).elim
  exact public_handoff_of_accepted before publicRun clockRead decode segment keep findDonor tick run native numbered
    rx more prefixTime belowRead rfl retired readAfter clockAfter queueAfter rowsAfter timingAfter dueAfter
    prefixAt prefixOnTime onTime received (fun initialRecords => recordsAfter (prefixRecords initialRecords))

/-- The original receive reached its live TIME-WAIT donor and the native
decision retained that slot. The receive still has the clock and row frames. -/
structure RetainedTimeWait {M B E R O : Type} (mem : memory.Memory M B E R O)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M B E R O) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (input : Bl) (i : Usize) (row : conn.Conn B E) (inc : Inc Msg) where
  start : Tcp M B E R O
  stepped : Tcp M B E R O
  ticked : conn.Conn B E
  proto : U8
  datagram : fictionet_interface_datagrams.Datagram (Slice U8)
  src : fictionet_core.addresses.Address
  dst : fictionet_core.addresses.Address
  net : fictionet_proto_tcp.segment.Network
  bytes : Slice U8
  syns : Syns
  traffic : U8
  decoded : fictionet_proto_tcp.segment.Decoded
  seg : arrive.Seg
  offers : Bool
  events : List (CallsEv Msg)
  transport : input = .Upward (.Transport proto datagram)
  addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses datagram = ok (src, dst)
  network : network_of src dst = ok (some net)
  payload : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram datagram = ok bytes
  readSyns : syns_of datagram = ok syns
  readCe : datagram.traffic_class = traffic
  startHost : start = { s with rows := start.rows }
  sameRows : TcpLayerTopCloseArriveUntaken.SameRows mem start.rows s.rows
  startSlot : SlotSome mem start i row
  quietEvents : toHostLog (l ++ events) = toHostLog l
  decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)
  segment : arrive.seg_of decoded (Slice.len bytes) = ok seg
  keep : syn_ignored seg.flags syns net = ok false
  clockRead : Tcp.step_clock mem start now = ok (effNow start now, { start with clock := effNow start now })
  find : Tcp.find_for mem { start with clock := effNow start now } net decoded.fields.source_port
    decoded.fields.destination_port = ok (some i)
  tick : Tcp.tick_row_for_take mem { start with clock := effNow start now } i (effNow start now) =
    ok (false, stepped)
  atClock : stepped.clock = effNow start now
  preserved : TwPreserved row ticked (effNow start now)
  live : ActiveRowInc deviceMtu mem laws stepped cs (l ++ events) i ticked inc
  related : TcpTopRel mem laws config key cookieKey deviceMtu stepped (l ++ events) h
  reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ events)) cs
    (tcpCookieTags cookieKey)
  rows : RowsInv mem laws config key cookieKey deviceMtu stepped cs (l ++ events)
  timing : NotBeforeInv deviceMtu mem laws stepped cs (l ++ events)
  due : DueInv deviceMtu mem laws stepped cs (l ++ events)
  records : RecordsInv deviceMtu laws s cs → RecordsInv deviceMtu laws stepped cs
  clockTime : (effNow start now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  atEvents : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) events
  onTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
  notDue : TcpLayerTopCloseSpec.isTimeWaitDue ticked stepped.clock = false
  retained : Tcp.time_wait_handoff mem stepped i net decoded.fields.source_port
    decoded.fields.destination_port seg decoded.options.mss deviceMtu = ok (offers, none)
  publicRun : ∀ result after, TcpEffect.takeGeneral mem start net bytes syns traffic now deviceMtu =
    ok (result, after) →
    Tcp.arrive_ready mem s now input = ok (.Done, after)

/-- The original transport entry follows the actual listener decision after
the live donor tick. A selected listener yields both public record updates. -/
theorem public_time_wait_handoff_or_donor
    {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize} {s : Tcp M B E R O}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn B E} {inc : Inc Msg} {hasFin : Bool}
    (now : U64) (input : Bl)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (timing : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (target : TargetsRow mem s input i row hasFin)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (state : row.state = .TimeWait)
    (notDue : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧ row.user_timeout_at.val ≤ (effNow s now).val))
    (unicast : DestinationUnicast input)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu input)
    (free : FreeToTick mem s (effNow s now) input := by assumption) :
    TimeWaitTakenRecords mem laws config key cookieKey deviceMtu s cs l h now input ∨
      Nonempty (RetainedTimeWait mem laws config key cookieKey deviceMtu s cs l h now input i row inc) := by
  obtain ⟨net, bytes, syns, traffic, startRows, startRel, sameRows, observed, _, publicRunMtu⟩ :=
    TcpLayerTopCloseArriveDue.time_wait_public_take_general now input rel target state unicast
  obtain ⟨proto, dg, src, dst, decoded, inputIsTransport, addresses, network, datagram, decode, readSyns,
    keep, find, startSlot, readCe⟩ := observed
  let start : Tcp M B E R O := { s with rows := startRows }
  have observedHost : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sameRows.1, sameRows.2, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨startState, startTiming, startDue⟩ :=
    TcpLayerTopHandshakeRowSpecs.witness_of_rowsEquiv observedHost rows timing due
  have startActive : ActiveRowInc deviceMtu mem laws start cs l i row inc :=
    ⟨startSlot, active.live, active.latest, active.matched⟩
  have far := active.matched.tw_retransmit_clear state
  obtain ⟨ticked, stepped, clockRead, tick, atClock, live, kept, atTick, readTick, rowsTick,
    nbTick, dueTick, recordsTick, atEvents, onTimeEvents, otherRows⟩ :=
    TcpLayerTopCloseArriveTimeWait.live_timeWait_before_handoff now startRel reads startState startTiming
      startDue startActive state notDue notIdle far
  have donorFour : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨localPort, remotePort, sameNetwork⟩ :=
    find_for_conn_ends mem start net decoded.fields.source_port decoded.fields.destination_port i row
      find startSlot donorFour
  have tuple := TcpLayerTopCloseArriveCommon.ends_of_eq_row_ends sameNetwork.symm remotePort.symm localPort.symm
  have donorRoute : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ticked.ends := by
    rw [kept.ends]
    exact tuple
  have pair := (TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair row src dst net
    decoded.fields.source_port decoded.fields.destination_port network).mp
      ⟨donorFour, localPort, remotePort, sameNetwork⟩
  have donorPair := (active.matched.pair_eq donorFour).symm.trans pair.2
  have notDueTick : TcpLayerTopCloseSpec.isTimeWaitDue ticked stepped.clock = false := by
    unfold TcpLayerTopCloseSpec.isTimeWaitDue at notDue ⊢
    rw [atClock, kept.state, kept.time_wait, kept.tw_at_far]
    rw [state] at notDue
    exact notDue
  obtain ⟨_, _, _, headerSize, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg, segmentRead, _⟩ := seg_of_spec decoded bytes headerSize
  have clockedFind : Tcp.find_for mem { start with clock := effNow start now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerFindFor.find_for_same find rfl
  have keepSegment : syn_ignored seg.flags syns net = ok false := by
    obtain ⟨_, _, flags, _⟩ := TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segmentRead
    rwa [flags]
  obtain ⟨offers, recipient, selected⟩ :=
    time_wait_handoff_decision mem (decoded := decoded) (seg := seg) rowsTick readTick network live.slot kept.state
  have timeEq : (effNow start now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    unfold Machines.Rfc.clock
    rw [TcpLayerStepClock.effNow_val, startRel.clock_inv.clock_eq]
  cases recipient with
  | none =>
    exact .inr ⟨{
      start := start
      stepped := stepped
      ticked := ticked
      proto := proto
      datagram := dg
      src := src
      dst := dst
      transport := inputIsTransport
      addresses := addresses
      network := network
      payload := datagram
      readSyns := readSyns
      readCe := readCe
      startHost := rfl
      sameRows := sameRows
      startSlot := startSlot
      quietEvents := by rw [toHostLog_append]; exact List.append_nil _
      net := net
      bytes := bytes
      syns := syns
      traffic
      decoded := decoded
      seg := seg
      offers := offers
      events := _
      decode := decode
      segment := segmentRead
      keep := keepSegment
      clockRead := clockRead
      find := clockedFind
      tick := tick
      atClock := atClock
      preserved := kept
      live := live
      related := atTick
      reads := readTick
      rows := rowsTick
      timing := nbTick
      due := dueTick
      records := fun records => recordsTick (recordsInv_of_rows records sameRows.1 sameRows.2)
      clockTime := timeEq
      atEvents := atEvents
      onTime := onTimeEvents
      notDue := notDueTick
      retained := selected
      publicRun := publicRunMtu }⟩
  | some listener =>
    apply Or.inl
    obtain ⟨wire, readWire, header, options⟩ :=
      TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
    have received : Received (netOf net) (tcpOcts bytes.val) (.accept wire) := by
      cases net <;> exact readWire
    obtain ⟨_, packet, _, packetBytes, packetLocal, -, returnRoute, sourceMatch, broadcast,
      sourceValid, below, _⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_read mem proto dg h addresses network datagram readSyns
    have unicastWire := unicast proto dg src dst net inputIsTransport addresses network
    have noGroup : (netSwap (netOf net)).localGroup = false := (Bool.or_eq_false_iff.mp unicastWire).2
    have admitted := TcpLayerTopHandshakeArriveBase.arrive_transport_syn_admitted dg network readSyns keep
      (wire := wire) (packet := packet) (by rw [header]) broadcast sourceValid
    let arriving := HostForm.Arriving.mk (tcpToAddr src) (tcpToAddr dst) packet wire
    have observedInput := listenSynRx_input (time := (effNow start now).val) (arrival := arriving)
      (decoded := decoded) (offer := offers) packetBytes sourceMatch
    have publicInput : tcpReading.below (downs h) (.record input) =
        .host (.segment (tcpToAddr src) (tcpToAddr dst)
          ((listenSynRx (effNow start now).val arriving.arrival bytes decoded offers).input packet.ip)) := by
      rw [inputIsTransport, below, observedInput]
    have destination : (netSwap (netOf net)).localAddress = tcpToAddr dst := by
      cases src <;> cases dst <;> simp [TcpEffect.network_of_eq, lift, bind_ok] at network
      all_goals subst net; rfl
    have v6ev : TcpEffect.V6Device net deviceMtu :=
      TcpEffect.v6Device_of_arrival (proto := proto) (by rw [← inputIsTransport]; exact v6ev) addresses network
    have answers : FreeToAnswer mem _ (.Upward (.Transport proto dg)) := inputIsTransport ▸
      (free.of_same_rows (t := { start with clock := effNow start now }) sameRows).after_tick laws tick
    exact public_handoff_of_selected_decoded (v6ev := v6ev) atTick readTick rowsTick nbTick dueTick publicRunMtu clockRead
      decode segmentRead keepSegment clockedFind tick atClock live kept.state notDueTick donorRoute selected
      network received header options donorPair destination noGroup packetLocal returnRoute admitted (broadcast.trans unicastWire)
      publicInput timeEq (timeEq.symm ▸ atEvents) (timeEq.symm ▸ onTimeEvents)
      (fun records => recordsTick (recordsInv_of_rows records sameRows.1 sameRows.2))
      (fun j other => (otherRows j other).trans (sameRows.2 j))
      (donorPair ▸ answers.syn_apart atTick.host_queue.owed_match addresses network datagram decode (by rw [header]))

#print axioms public_handoff_of_selected_decoded
#print axioms public_time_wait_handoff_or_donor

end TcpLayerTopCloseArriveHandoff
