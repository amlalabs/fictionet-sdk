import TcpLayer.Lemmas.Close.Arrive.Reopen.HandoffPublic
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Match.AcceptSynRowMatchesIncCore

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpSegmentRfc (netOf)
open TcpLayerTopInv TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveReopen
open TcpLayerTopHandshakeArriveListenSyn TcpLayerTopHandshakeListenSynTrace
open TcpLayerTopHandshakeArriveBase (netSwap)
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopCloseArriveHandoff

/-- A selected native handoff uses the ordinary listener receive for the
decoded packet and records the donor close in the same public arrival. -/
theorem public_handoff_of_selected_decoded
    {M B E R O : Type} {mem : memory.Memory M B E R O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {original start clocked stepped : Tcp M B E R O}
    {donor listener : Usize} {previous : conn.Conn B E} {prior : Inc Msg}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce offers : Bool}
    {now clock : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {wire : Segment} {packet : SegmentIn} {input : Bl}
    {cs : Nat → List (Inc Msg)} {l beforeEvents : List (CallsEv Msg)} {h : List LayerEv}
    (before : TcpTopRel mem laws config key stepped (l ++ beforeEvents) h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ beforeEvents)) cs)
    (rows : RowsInv mem laws config key stepped cs (l ++ beforeEvents))
    (timing : NotBeforeInv mem laws stepped cs (l ++ beforeEvents))
    (due : DueInv mem laws stepped cs (l ++ beforeEvents))
    (publicRun : ∀ result after, Tcp.take_general mem start net bytes syns ce now =
      ok (result, after) → (tcpTakes mem).arrive original now input = ok (.Done, after))
    (clockRead : Tcp.step_clock mem start now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (findDonor : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some donor))
    (tick : Tcp.tick_row_for_take mem clocked donor clock = ok (false, stepped))
    (atClock : stepped.clock = clock)
    (donorActive : ActiveRowInc mem laws stepped cs (l ++ beforeEvents) donor previous prior)
    (timeWait : previous.state = .TimeWait)
    (notDue : TcpLayerTopCloseSpec.isTimeWaitDue previous stepped.clock = false)
    (donorRoute : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok previous.ends)
    (selected : Tcp.time_wait_handoff mem stepped donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss 0#u32 = ok (offers, some listener))
    (network : network_of src dst = ok (some net))
    (received : Received (netOf net) (tcpOcts bytes.val) (.accept wire))
    (header : wire.header = TcpSegmentRfc.hdrOf decoded.fields)
    (options : TcpSegmentRfc.Rep decoded.options wire.options)
    (donorPair : prior.pair =
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩)
    (destination : (netSwap (netOf net)).localAddress = tcpToAddr dst)
    (unicast : (netSwap (netOf net)).localGroup = false)
    (returnRoute : packet.facts.returnRoute = none)
    (admitted : discardsSyn (HostForm.Arriving.mk (tcpToAddr src) (tcpToAddr dst) packet wire).arrival = false)
    (broadcast : packet.facts.broadcastDestination = false)
    (below : tcpReading.below (downs h) (.record input) =
      .host (.segment (tcpToAddr src) (tcpToAddr dst)
        ((listenSynRx clock.val
          (HostForm.Arriving.mk (tcpToAddr src) (tcpToAddr dst) packet wire).arrival
          bytes decoded offers).input
            { localAddress := tcpToAddr dst, ipOptions := [] })))
    (prefixTime : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prefixAt : (tcpHostForm config.receive_bytes key).At clock.val beforeEvents)
    (prefixOnTime : OnTime (tcpHostForm config.receive_bytes key) l beforeEvents clock.val clock.val)
    (prefixRecords : RecordsInv laws original cs → RecordsInv laws stepped cs) :
    TimeWaitTakenRecords mem laws config key original cs l h now input := by
  obtain ⟨next, closed, prepared, accepted, final, initial, ends, offset,
      listenerSlot, listenerState, listenerOffer, takes, first, _, nativeReceive, run⟩ :=
    accepted_handoff_of_selected mem (ce := ce) rows reads before.clock_inv atClock network segment
      donorActive.slot timeWait selected
  have listenerRun : HandoffListenerPrepared mem next prepared initial key decoded seg net ends clock offset := by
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
  let more : RecvMore := { localAddress := tcpToAddr dst, ipOptions := [] }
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
  obtain ⟨scope, _⟩ := Bool.and_eq_true_iff.mp (Result.ok_injective freshnessRead)
  obtain ⟨syn, noAck, noRst, noFin⟩ := TcpLayerTier1.timeWaitSynScope_flags scope
  have syn : wire.header.flags.syn = true := by rw [wireFlags]; exact syn
  have noAck : wire.header.flags.ack = false := by rw [wireFlags]; exact noAck
  have noRst : wire.header.flags.rst = false := by rw [wireFlags]; exact noRst
  have noFin : wire.header.flags.fin = false := by rw [wireFlags]; exact noFin
  obtain ⟨_, mssChoice, _, shiftChoice, stampHead, stampChoice, sack, _, _⟩ :=
    TcpSegmentRfc.summary_of_rep decoded.options wire options
  have accepted :=
    accept_syn_rowMatchesInc_core (arr := arriving) (seg := wire) (t := clock.val) matched clean
      listenerState network localPort selectedPort remotePort endsNetwork seqRead flagRead stampRead
      windowRead listenerRun.accept waitingOk ordinaryStart starts eventTimes localBound
      ⟨rfl, returnRoute⟩ (pair.trans donorPair) received header mssChoice shiftChoice stampChoice sack
      admitted unicast noRst noAck syn rfl (rows.next_rtt_default listener next listenerSlot)
      (timestampOffer := next.settings.offer_timestamps)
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
  have logged : ListenLogged (tsForNewAt cs (toHostLog (l ++ beforeEvents)) (slotRecordId listener next))
      rx (tcpLocalConfigOf config.receive_bytes key).dropListenSynFin :=
    ⟨rfl, admitted, broadcast, noRst, noAck, syn, Or.inr noFin⟩
  have fresh := handoff_fresh_of_native reads donorActive timeWait run
    (wire := wire) (by rw [header, seqRead]; rfl) wireFlags
    (by rw [stampRead, ← stampHead]; cases decoded.options.timestamps <;> rfl)
  have initialSyn : rx.seg.isInitialSyn = true := by
    change wire.isInitialSyn = true
    simp [Segment.isInitialSyn, syn, noAck]
  have tag : TagOk prior.pair (⟨some prior.pair, none, .entry (.received rx more)⟩ : Tagged Msg) := by
    apply TagOk.received
    · rw [donorPair]; change wire.header.dstPort = _; rw [header]; rfl
    · rw [donorPair]; change wire.header.srcPort = _; rw [header]; rfl
    · rw [donorPair]
  obtain ⟨after, readAfter, clockAfter, queueAfter, rowsAfter, timingAfter, dueAfter, onTime, recordsAfter⟩ :=
    handoff_final_witness run before reads rows timing due (rx := rx) (more := more) (agreed := agreed)
      donorActive listenerSlot donorRecord listenerRecord timeWait notDue listenerState
      (congrArg UScalar.val atClock) donorRoute matched.in_names
      (by rwa [donorPair]) donorHolds listenerHolds (by rwa [donorPair]) receivedPair admittedWire logged
      clean passive fresh initialSyn rfl tag listenerRun atClock openedOk ordinaryMatch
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
  exact public_handoff_of_accepted before publicRun clockRead decode segment keep findDonor tick run
    rx more prefixTime belowRead readAfter clockAfter queueAfter rowsAfter timingAfter dueAfter
    prefixAt prefixOnTime onTime (fun initialRecords => recordsAfter (prefixRecords initialRecords))

#print axioms public_handoff_of_selected_decoded

end TcpLayerTopCloseArriveHandoff
