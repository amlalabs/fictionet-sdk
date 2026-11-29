import TcpLayerTopCloseArriveDue
import TcpLayerTopHandshakeArriveListenSyn
import TcpLayerTopCloseArriveTwAccept
import TcpLayerTopRowsInvPlusArrive

/-! # Phase 3 (close): the listener found after the TIME-WAIT timeout takes the segment

A TIME-WAIT arrival past its deadline closes the row in the actual tick. The
native receive then looks the segment up again and reaches a listener. These
proofs follow that actual writeback: the listener row is not ticked again, the
segment goes straight to `arrive_row_with`, and the host relation after the
timeout is the starting point. The cases are a reset owed for an ACK, an
accepted SYN, and the reset for a SYN whose MSS leaves no room.
-/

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwListener

/-- The listener selected by `find_for` is the one the host dispatches the
arrival to, and it listens on the segment's destination port. (The same facts
as `TcpLayerTopHandshakeArrivalRoute.selected_listener_dispatch`, whose module
does not build on this base.) -/
theorem listener_dispatch {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {index : Usize} {row : conn.Conn Bf Rn}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (selected : SlotSome mem s index row) (listens : row.state = .Listen)
    (networkEq : network_of src dst = ok (some net))
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some index)) :
    row.ends.local_port = decoded.fields.destination_port ∧
    ∀ arr : HostForm.Arriving,
      arr.pair = ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
        ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩ →
      discardsSyn arr.arrival = false → discardsBroadcast arr.arrival = false →
      ∃ awaits, Lookup.Dispatch (held cs (toHostLog l)) arr.pair arr.arrival (.listen awaits) ∧
        Holds cs (toHostLog l) (slotRecordId index row) (.listen awaits) := by
  have oldRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows index = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  obtain ⟨count, counted, _⟩ := rows.count_ok
  obtain ⟨found, read, present, _⟩ := find_for_spec laws.rows s count counted net
    decoded.fields.source_port decoded.fields.destination_port
  rw [find] at read
  obtain rfl := (Result.ok_injective read).symm
  obtain ⟨observed, slot, matching⟩ := present index rfl
  obtain ⟨_, _, _, readRow⟩ := slot
  rw [oldRead] at readRow
  obtain rfl := Option.some.inj (Result.ok_injective readRow)
  have listener : MatchesPeerListen row net decoded.fields.destination_port ∧
      ∀ j other, SlotSome mem s j other →
        ¬ MatchesPeerConn other net decoded.fields.source_port decoded.fields.destination_port := by
    rcases matching with active | listening
    · exact False.elim (by simp [MatchesPeerConn, HasFourTuple, listens] at active)
    · exact listening
  refine ⟨listener.1.2.1, fun arr pair noSyn noGroup => ?_⟩
  let awaits : Lookup.Awaits AddressesRoutes.Address :=
    ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩
  have takes : awaits.takes arr.pair := by
    rw [pair]
    exact ((matchesPeerListen_iff_takes row src dst net _ _ networkEq).mp listener.1).2
  have free : arr.pair ∉ (held cs (toHostLog l)).tcbs := by
    intro heldTuple
    obtain ⟨j, other, slot, four, paired⟩ :=
      (mem_held_tcbs_iff reads rows arr.pair).mp heldTuple
    rw [pair] at paired
    exact listener.2 j other slot
      ((matchesPeerConn_iff_endsToPair other src dst net _ _ networkEq).mpr ⟨four, paired⟩)
  have listed : awaits ∈ (held cs (toHostLog l)).listening :=
    (mem_held_listening_iff reads rows awaits).mpr ⟨index, row, selected, listens, rfl⟩
  exact ⟨awaits, ⟨Bool.or_eq_false_iff.mpr ⟨noGroup, noSyn⟩, free, listed, takes⟩,
    congrArg Lookup.Records.listening (recordAt_listen reads rows selected listens)⟩

/-- The native ends of a received segment name the arrival's pair. -/
theorem ends_pair {net : fictionet_proto_tcp.segment.Network}
    {src dst : fictionet_core.addresses.Address} {sp dp : U16} {ends : conn.Ends}
    (network : network_of src dst = ok (some net))
    (endsRead : ends_of net sp dp = ok ends) :
    endsToPair ends = ⟨⟨tcpToAddr dst, UInt16.ofNat dp.val⟩, ⟨tcpToAddr src, UInt16.ofNat sp.val⟩⟩ := by
  obtain ⟨checked, run, endsLocal, endsRemote, endsNet⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net sp dp
  obtain rfl := Result.ok_injective (run.symm.trans endsRead)
  cases src with
  | V4 a =>
    cases dst with
    | V4 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst net
      simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]
    | V6 _ => simp [network_of] at network
  | V6 a =>
    cases dst with
    | V4 _ => simp [network_of] at network
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at network
      subst net
      simp [endsToPair, endsNet, endsLocal, endsRemote, tcpToAddr]

/-- The listener reached after the timer close reads the arrival at the
actual clock: `arrive_row_with` on the stored listener is `listen` on the
listener at that clock. -/
theorem listener_row_reads {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (net : fictionet_proto_tcp.segment.Network) (ce : Bool)
    (clock : U64) (ends : conn.Ends)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (listens : row.state = .Listen)
    (wakeFar : row.incarnation.timers.wake = seq.FAR) (rowClock : row.now.val ≤ clock.val) :
    arrive_row_with bR bM eR eM row key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock =
      listen bR bM eR eM { row with now := clock } key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted seg ends clock := by
  unfold arrive_row_with
  have bump : (if clock > row.now then (ok clock : Result U64) else ok row.now) = ok clock := by
    split
    · rfl
    · congr 1
      exact UScalar.eq_of_val_eq (Nat.le_antisymm rowClock (Nat.le_of_not_gt ‹_›))
  have wake : seq.reached row.incarnation.timers.wake clock = ok false := by
    rw [wakeFar]
    unfold seq.reached
    simp
  rw [bump, bind_ok, wake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok,
    show row.incarnation.state = .Listen from listens, readEnds]

/-- Compose the timeout burst with the listener's own record. -/
theorem finish_after_listener {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s final : Tcp M Bf Rn Rw Ow} {l events suffix : List (CallsEv Msg)} {h : List LayerEv}
    (now clock : U64) (b : Bl)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (arrived : (tcpTakes mem).arrive s now b = ok (.Done, final))
    (related : TcpTopRel mem laws config key final (l ++ events ++ suffix) (h ++ .below b :: answer .Done))
    (atTime : (tcpHostForm config.receive_bytes key).At clock.val suffix)
    (onTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val) :
    ArriveObl mem laws config key s l h now b := by
  refine ⟨.Done, final, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [← List.append_assoc] using related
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

/-- The selected listener's reset writeback and records after TIME-WAIT expiry. -/
theorem listener_reset_ack_after_timeout
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs)
    (rows : RowsInv mem laws config key after cs (l ++ events))
    (notBefore : NotBeforeInv mem laws after cs (l ++ events))
    (due : DueInv mem laws after cs (l ++ events)) :
    ∃ final suffix, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpTopRel mem laws config key final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key after cs final (l ++ events ++ suffix) := by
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
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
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
    ((rows0.slot_wf index row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listens).1
  obtain ⟨ends, readEnds, _, _, _⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index = ok (some row) := by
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
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_room_spec mem laws
    starting net bytes sy ce now clock decoded seg initial index clocked after row back ends present echo
    advance decode segment admitted stamps find tick next mutate listens readEnds true roomNe
  let ready : conn.Conn Bf Rn := { row with now := clock }
  have answered : arrive_row_with bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.Reset seg.ack, ready) := by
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
    owe_with_ts_spec laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.Reset seg.ack) 0#u8 none present 0#u32 echo
  have marks : TcpLayerTopHandshakeSynRecvTake.ResetMarks bR bM eR eM ready 0#u8 none :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun state => absurd listens state.2⟩
  have run : Tcp.take_general mem starting net bytes sy ce now = ok (.Row index, final) :=
    (take.2 (fun full => roomNe full.1) (.Reset seg.ack) ready 0#u8 none answered marks).2 final
      (by intro impossible; cases impossible)
      (by
        have listenZero : TcpLayerTopCloseSpec.resetTimestampValue ready = 0#u32 := by
          unfold TcpLayerTopCloseSpec.resetTimestampValue
          rw [show ready.incarnation.state = .Listen from listens]
        rw [listenZero]
        exact enqueue)
  have arrived := publicRun _ _ run
  have finalClock : final.clock = clock :=
    (owe_with_ts_clock enqueue).trans clockAfter
  obtain ⟨finalLen, finalOld, item, finalNew, itemEnds, itemTos, itemHop, _, _, _, itemReply⟩ :=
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
  let form := tcpHostForm config.receive_bytes key
  let log := l ++ events
  have suffixClock : form.clock log clock = clock.val := by
    unfold form Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  let t := form.clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨baseRel, atTime, onTime, nextReads, baseRows, baseNotBefore, baseDue⟩ :=
    TcpLayerTopRowsInvPlusArrive.step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock ev he arriving reply replyBytes item prior effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs reads rows => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads rows slot listens network next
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
  have finalCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count final.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count after.rows := by
    rw [finalRows]; exact sameCount
  have otherRows : ∀ j, j ≠ index → mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows j := by
    intro j other
    rw [finalRows, rowReads j, ite_eq_right other]
  have atRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row final.rows index = ok (some ready) := by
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
theorem finish_listener_reset_ack
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨_, reads, rows, notBefore, due⟩ := prior.witness
  obtain ⟨_, _, arrived, related, atTime, onTime, _⟩ :=
    listener_reset_ack_after_timeout now clock proto dg addresses network data syns decode segment admitted
      unicast advance find tick next slot listens noRst ackSet room clockAfter prior publicRun
      reads rows notBefore due
  exact finish_after_listener now clock _ clockBefore priorAt priorOnTime arrived related atTime onTime

#print axioms finish_listener_reset_ack

/-- Every row's Timestamp offer setting is the latest one in its log (the
`settings_reads` row clause). -/
def OfferTimestampsRead {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) : Prop :=
  ∀ (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
    row.settings.offer_timestamps = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened

/-- The listener's zero-MSS reset writeback keeps its records after TIME-WAIT expiry. -/
theorem listener_zero_mss_after_timeout
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (offerRead : OfferTimestampsRead laws)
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
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (rejected : ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable row decoded)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs)
    (rows : RowsInv mem laws config key after cs (l ++ events))
    (notBefore : NotBeforeInv mem laws after cs (l ++ events))
    (due : DueInv mem laws after cs (l ++ events)) :
    ∃ final suffix, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpTopRel mem laws config key final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key after cs final (l ++ events ++ suffix) := by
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
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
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
  -- The actual native run.
  have localTime : row.now.val ≤ clock.val := by
    rw [← clockAfter]
    exact prior.clock_inv.row_now_le index row slot
  obtain ⟨cs0, _, rows0, notBefore0, _⟩ := prior.witness
  obtain ⟨wakeFar, inc, latest, matched, _⟩ :=
    (rows0.slot_wf index row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listens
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
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index = ok (some row) := by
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
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_room_spec mem laws
    starting net bytes sy ce now clock decoded seg initial index clocked after row back ends present echo
    advance decode segment admitted stampMarks find tick next mutate listens readEnds false roomNe
  obtain ⟨final, listener, answerAck, item, taken, finalRows, _, _, _, _, _, sameReports,
    _, _, cold, _, stored, itemEnds, itemSeq, itemAck, itemFlags, _, _, _, _, resetRun,
    acceptedRow, restored, offset, mask, accepts, restore, shape, clear, enqueue⟩ :=
    TcpLayerTopHandshakeArriveListenSyn.take_listener_zero_mss_with_room laws starting after net bytes
      sy ce now clock decoded seg wireSegment index row back ends false present echo take readEnds room
      prior.clock_inv.owed_cap_ok prior.clock_inv.owed_start_lt localTime wakeFar listens rowOpen
      ordinary rejected stamps wireFlags sequenceWire textWire textBound wireRst wireNoAck wireSyn
  have arrived := publicRun _ _ taken
  let writes : Tcp M Bf Rn Rw Ow :=
    { after with rows := back (some listener), reports_owed := listener.reports.pending || after.reports_owed }
  obtain ⟨queued, enqueueRun, _, finalKey, finalTurn, _, _, finalReports, finalAdvice, finalMask,
    finalDeferred, finalStart, finalCap, _, queuedMarks⟩ :=
    owe_with_ts_spec laws writes prior.clock_inv.owed_cap_pos prior.clock_inv.owed_cap_ok
      prior.clock_inv.owed_start_lt room ends (.ResetAck answerAck) 0#u8 none present 0#u32 echo
  have queuedEq := Result.ok_injective (enqueueRun.symm.trans enqueue)
  subst queued
  obtain ⟨finalLen, finalOld, queuedItem, itemStored, _, itemTos, itemHop, _, _, _, _⟩ :=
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
  let form := tcpHostForm config.receive_bytes key
  let log := l ++ events
  have suffixClock : form.clock log clock = clock.val := by
    unfold form Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  let t := form.clock log clock
  let record := slotRecordId index row
  let ev : CallsEv Msg := .listenOwe t record arriving reply replyBytes
  let he : HostEv Msg := .listen t record arriving (some (reply, replyBytes))
  let base : Tcp M Bf Rn Rw Ow := { final with rows := after.rows }
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨baseRel, atTime, onTime, nextReads, baseRows, baseNotBefore, baseDue⟩ :=
    TcpLayerTopRowsInvPlusArrive.step_host_reply_owe_with
    (s' := base) (xs := .below (.Upward (.Transport proto dg)) :: answer .Done)
    clock clock ev he arriving reply replyBytes item prior effective
    rfl (fun _ _ impossible => by simp [he] at impossible) rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [ev] at impossible)
    (fun cs reads rows => by
      obtain ⟨_, dispatch⟩ := listener_dispatch reads rows slot listens network next
      obtain ⟨awaits, routes, holds⟩ := dispatch arriving pair noSynDiscard notGroup
      have offer : row.settings.offer_timestamps = tsForNewAt cs (toHostLog log) (slotRecordId index row) :=
        TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback index row slot listens
          reads rows (fun inc matched => offerRead _ _ _ inc matched)
      exact ⟨inputLocal, accepted, replyOk, awaits, routes, holds,
        TcpLayerTopHandshakeArriveListenSyn.listen_zero_mss_reply_ok row decoded arriving.arrival reply _
          rejected options offer noSynDiscard notGroup wireSyn wireRst exactReset⟩)
    (fun _ _ _ impossible => by simp [he] at impossible)
    (by simp [ev, arriving, CallsEv.below, tookBelow, answer, below])
    (by simp [ev, CallsEv.above, tookAbove, answer])
    (by simp [ev, CallsEv.up, ups, answer])
    (by simp [ev, CallsEv.down, downs, answer])
    rfl finalKey finalTurn reportsKeep finalAdvice finalMask finalDeferred finalClock finalStart
    finalCap finalLen room finalOld stored itemMatches reads rows notBefore due
  obtain ⟨sameCount, rowReads⟩ := laws.rows.2.1 after.rows index row back mutate listener
  have replaced : TcpLayerTopTimersTickFrame.SlotUpdate mem base final index listener := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [finalRows]; exact sameCount
    · intro j different
      rw [finalRows, rowReads j, ite_eq_right different]
    · rw [finalRows, rowReads index, ite_eq_left rfl]
  have port : ends.local_port = row.ends.local_port := by
    obtain ⟨cs1, reads1, rows1, _, _⟩ := prior.witness
    exact endsLocal.trans (listener_dispatch reads1 rows1 slot listens network next).1.symm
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
theorem finish_listener_zero_mss
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s starting clocked after : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    {initial index : Usize} {row : conn.Conn Bf Rn}
    (offerRead : OfferTimestampsRead laws)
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
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (rejected : ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable row decoded)
    (room : after.owed_len.val < ((owedLaw laws).view after.owed).length)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨_, reads, rows, notBefore, due⟩ := prior.witness
  obtain ⟨_, _, arrived, related, atTime, onTime, _⟩ :=
    listener_zero_mss_after_timeout offerRead now clock proto dg addresses network data syns decode
      segment admitted unicast advance find tick next slot listens noRst noAck synSet rejected room
      clockAfter prior publicRun reads rows notBefore due
  exact finish_after_listener now clock _ clockBefore priorAt priorOnTime arrived related atTime onTime

#print axioms finish_listener_zero_mss

/-- The selected listener installs the child and its records after TIME-WAIT expiry. -/
theorem listener_accept_after_timeout
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable row decoded)
    (clockAfter : after.clock = clock)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs)
    (rows : RowsInv mem laws config key after cs (l ++ events))
    (notBefore : NotBeforeInv mem laws after cs (l ++ events))
    (due : DueInv mem laws after cs (l ++ events)) :
    ∃ final suffix, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) ∧
      TcpTopRel mem laws config key final (l ++ events ++ suffix)
        (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) ∧
      (tcpHostForm config.receive_bytes key).At clock.val suffix ∧
      OnTime (tcpHostForm config.receive_bytes key) (l ++ events) suffix clock.val clock.val ∧
      RecordsStep mem laws config key after cs final (l ++ events ++ suffix) := by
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
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have ackBit : (Flags.ofNat seg.flags.val).ack = ((seg.flags &&& arrive.ACK) != 0#u8) := by
    have test := TcpLayerArrive.has_ack seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    exact (Result.ok_injective test).symm
  have synBit : (Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
    have test := TcpLayerArrive.has_syn seg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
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
           dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
             (netSwap (TcpSegmentRfc.netOf net)).localGroup
         sourceValid := !dg.source_directed_broadcast && !dg.source_anycast &&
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
    ((rows0.slot_wf index row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 listens).1
  obtain ⟨ends, readEnds, endsLocal, endsRemote, endsNet⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index = ok (some row) := by
    obtain ⟨_, _, _, readSlot⟩ := slot
    exact readSlot
  obtain ⟨observedRow, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
  rw [readRow] at readAgain
  obtain rfl := Result.ok_injective readAgain
  let row1 : conn.Conn Bf Rn := { row with now := clock }
  obtain ⟨offset, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec after.key ends
  obtain ⟨accepted, acceptRun, acceptedState, _, _, _, _, _, _, _, _, _, _, acceptedReports, _⟩ :=
    accept_syn_spec bR bM eR eM (bufLaw laws) row1 decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock
  let stamped : conn.Conn Bf Rn :=
    { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
    rw [stamps, Option.isSome_map]
  have usableStampMss : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
      synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome))) = false := by
    rw [stampsPresent]
    exact usable
  have nonzeroMss : accepted.agreed.send_mss ≠ 0#u64 := by
    intro zero
    obtain ⟨m, decodedMss, small⟩ :=
      TcpLayerDispatch.accept_syn_zero _ _ _ _ row1 accepted _ _ _ seg ends clock acceptRun zero
    rw [decodedMss] at usableStampMss
    have rejectedMss : m.val + 20 ≤ synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome) := by
      rcases small with atZero | ⟨under, offer, stamp⟩
      · rw [atZero]
        cases stampsOn : row.settings.offer_timestamps && seg.stamps.isSome <;> decide
      · change row.settings.offer_timestamps = true at offer
        rw [offer, stamp]
        simpa [synHdrSize, fixedHeaderLen] using under
    simp [rejectedMss] at usableStampMss
  have listened : listen bR bM eR eM row1 after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock = ok (.None, stamped) := by
    rw [(listen_spec bR bM eR eM row1 after.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock).2.2.1 noRst noAck (bne_iff_ne.mpr synSet),
      offsetRun, bind_ok, acceptRun, bind_ok]
    simp only [nonzeroMss, ↓reduceIte]
    rfl
  have answered : arrive_row_with bR bM eR eM row after.key decoded seg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce clock = ok (.None, stamped) :=
    (listener_row_reads bR bM eR eM row after.key decoded seg bytes net ce clock ends readEnds
      listens wakeFar localTime).trans listened
  have hasFlag (flag : U8) : arrive.has seg.flags flag = ok ((seg.flags &&& flag) != 0#u8) := by
    unfold arrive.has
    simp [lift]
  have quietReset : Tcp.row_would_owe_reset mem after index seg = ok false := by
    unfold Tcp.row_would_owe_reset
    rw [readRow, bind_ok, hasFlag]
    simp [noRst, show row.incarnation.state = .Listen from listens, hasFlag, noAck]
  have quietOpening : Tcp.listen_syn_would_owe_reset mem after index seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index row seg decoded.options.mss
      readRow listens]
    rw [usableStampMss, Bool.and_false]
  obtain ⟨present, echo, stampMarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
  have take := TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
    starting net bytes sy ce now clock decoded seg initial index clocked after row back ends present echo
    advance decode segment admitted stampMarks find tick next mutate listens readEnds false false
    (fun _ => quietReset) (fun _ => quietOpening)
  obtain ⟨tos, tosRun⟩ : ∃ tos : U8,
      conn.Conn.tx_tos bR bM eR eM stamped 0#u64 0#u64 arrive.RST = ok tos := by
    unfold conn.Conn.tx_tos
    cases stamped.agreed.ecn <;> simp [arrive.has, arrive.RST, arrive.SYN, arrive.ACK, lift]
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
  have effective : clock.val = max after.clock.val clock.val := by rw [clockAfter, Nat.max_self]
  obtain ⟨suffix, related, atTime, onTime, records⟩ :=
    TcpLayerTopCloseArriveTwAccept.listen_syn_accept_rel clock proto dg src dst net bytes sy input
      decoded wireSegment index row prior network decode admitSyn next slot listens wireRst wireNoAck
      wireSyn receivedWire header mssChoice scaleChoice timestampChoice options.sp inputBytes inputLocal
      ipOptions
      sourceMatch returnRoute inputAdmitted (broadcast.trans unicast) localUnicast read
      clock offset final accepted seg ends effective sequence flags stamps window endsLocal endsRemote
      (by cases net <;> exact endsNet) offsetRun acceptRun rfl rfl rfl rfl rfl rfl rfl rfl rfl clockAfter
      sameCount (by rw [rowReads index, ite_eq_left rfl])
      (fun j other => by rw [rowReads j, ite_eq_right other])
      reads rows notBefore due
  let form := tcpHostForm config.receive_bytes key
  have suffixClock : form.clock (l ++ events) clock = clock.val := by
    unfold form Rfc.clock
    rw [← prior.clock_inv.clock_eq, clockAfter, Nat.max_self]
  rw [suffixClock] at atTime onTime
  exact ⟨final, suffix, arrived, related, atTime, onTime, records⟩

/-- A listener selected after the timeout accepts a SYN with usable MSS. -/
theorem finish_listener_accept
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
    (noRst : (seg.flags &&& arrive.RST) = 0#u8) (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8)
    (usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable row decoded)
    (clockAfter : after.clock = clock)
    (clockBefore : clock.val = (tcpHostForm config.receive_bytes key).clock l now)
    (prior : TcpTopRel mem laws config key after (l ++ events) h)
    (priorAt : (tcpHostForm config.receive_bytes key).At clock.val events)
    (priorOnTime : OnTime (tcpHostForm config.receive_bytes key) l events clock.val clock.val)
    (publicRun : ∀ r final, Tcp.take_general mem starting net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final)) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨_, reads, rows, notBefore, due⟩ := prior.witness
  obtain ⟨_, _, arrived, related, atTime, onTime, _⟩ :=
    listener_accept_after_timeout now clock proto dg addresses network data syns decode
      segment admitted unicast advance find tick next slot listens noRst noAck synSet usable
      clockAfter prior publicRun reads rows notBefore due
  exact finish_after_listener now clock _ clockBefore priorAt priorOnTime arrived related atTime onTime

#print axioms finish_listener_accept

end TcpLayerTopCloseArriveTwListener
