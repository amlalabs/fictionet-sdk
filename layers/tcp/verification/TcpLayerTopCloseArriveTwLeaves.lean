import TcpLayerTopCloseArrivalInputs
import TcpLayerTopCloseArriveDue
import TcpLayerTopCloseArriveTwListener

/-! # Phase 3 (close): TIME-WAIT leaves of `CloseArrivalLeaves`

`time_wait_due_listener`: a TIME-WAIT arrival past its 2 MSL deadline. The
actual timeout closes the row. The second lookup then finds no row (the CLOSED
port path, the consumed reset, or the offered segment), or a listener. A
listener consumes an ignored segment (RST, or neither ACK nor SYN), leaves
the segment offered when the reset ring is full and it would owe a reset, and
otherwise takes it (`TcpLayerTopCloseArriveTwListener`): a reset for an ACK,
an accepted SYN, or a reset for a SYN whose MSS leaves no send room. The last
reads the listener's Timestamp offer through the `settings_reads` row clause,
taken here as the named premise `OfferTimestampsRead`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerTopAssembly TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify
open TcpLayerTopCloseArriveTimeWait TcpLayerTopCloseArriveSpec
open TcpLayerTopHandshakeArriveBase TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTwLeaves

/-- A non-reset segment on the selected TIME-WAIT row is control only in the
log before the arrival (the same derivation as the private
`TcpLayerTopCloseArriveDue.time_wait_due_control`). -/
theorem due_control {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h) (state : row.state = .TimeWait)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (addr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some i))
    (selected : SlotSome mem s i row)
    (noReset : ((seg.flags &&& arrive.RST) != 0#u8) = false) :
    (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, last, matched, _⟩ := (rows.slot_wf i row selected).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  have active : ActiveRowInc mem laws s cs l i row inc :=
    ⟨selected, by rw [state]; exact conn.State.noConfusion, last, matched⟩
  have records : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := records
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net decoded.fields.source_port decoded.fields.destination_port i row find selected four
  have reversed : NetMatches net row.ends.network := by
    cases netEq : net <;> cases rowNet : row.ends.network <;> rw [netEq, rowNet] at directions <;>
      unfold NetMatches at directions ⊢ <;>
      first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, addresses, readFamily, _, _, families⟩ := dg_addresses_ok dg
  rw [addr] at addresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses)
  rw [network] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match families reversed
  let pair := matched.pair_eq four
  obtain ⟨spec, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept spec) := by
    cases net <;> exact received
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨readSeg, read, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
  rw [segment] at read
  obtain rfl := Result.ok_injective read
  have nativeRst := TcpLayerArrive.has_rst seg.flags
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, noReset] at nativeRst
  exact TcpLayerTopCloseArriveTimeWait.timeWait_controlOnly (h := h) (proto := proto)
    reads active split state addr network data (TcpLayerTopCloseArriveCommon.received_netSwap wire)
    (pair ▸ local_) (pair ▸ remote)
    (by rw [← pair, header]; unfold endsToPair; rw [localPort])
    (by rw [← pair, header]; unfold endsToPair; rw [remotePort])
    (by rw [header, ← flags]; exact (Result.ok_injective nativeRst).symm)

private theorem has_flag (flags flag : U8) :
    arrive.has flags flag = ok ((flags &&& flag) != 0#u8) := by
  unfold arrive.has
  simp [lift]

/-- Dispatch the listener found after TIME-WAIT expires using its flags, receive
options and available reset-ring space. -/
theorem dispatch_listener_after_timeout {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {start clocked after : Tcp M Bf Rn Rw Ow} {P : Prop}
    (now clock : U64) {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    (sy : Syns) (ce : Bool) {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {i index : Usize} {listener : conn.Conn Bf Rn}
    (step : Tcp.step_clock mem start now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keepSeg : syn_ignored seg.flags sy net = ok false)
    (findStepped : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (tick : Tcp.tick_row_for_take mem clocked i clock = ok (true, after))
    (found : Tcp.find_for mem after net decoded.fields.source_port
      decoded.fields.destination_port = ok (some index))
    (slot : SlotSome mem after index listener) (listening : listener.state = .Listen)
    (owedLe : after.owed_len.val ≤ ((owedLaw laws).view after.owed).length)
    (onIgnored : ((seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8)) → P)
    (onOffered : (seg.flags &&& arrive.RST) = 0#u8 →
      after.owed_len = Slice.len ((owedLaw laws).view after.owed) →
      Tcp.take_general mem start net bytes sy ce now = ok (.Untaken, after) → P)
    (onAck : (seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) ≠ 0#u8 →
      after.owed_len.val < ((owedLaw laws).view after.owed).length → P)
    (onAccept : (seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 →
      (seg.flags &&& arrive.SYN) ≠ 0#u8 →
      TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded → P)
    (onReject : (seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 →
      (seg.flags &&& arrive.SYN) ≠ 0#u8 →
      ¬ TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded →
      after.owed_len.val < ((owedLaw laws).view after.owed).length → P) : P := by
  by_cases ignore : (seg.flags &&& arrive.RST) ≠ 0#u8 ∨ ((seg.flags &&& arrive.RST) = 0#u8 ∧
      (seg.flags &&& arrive.ACK) = 0#u8 ∧ (seg.flags &&& arrive.SYN) = 0#u8)
  · exact onIgnored ignore
  · have noRst : (seg.flags &&& arrive.RST) = 0#u8 := by
      by_contra set
      exact ignore (.inl set)
    have flagged : (seg.flags &&& arrive.ACK) ≠ 0#u8 ∨ (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
      by_contra none
      simp only [not_or, not_not] at none
      exact ignore (.inr ⟨noRst, none.1, none.2⟩)
    have readRow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after.rows index =
        ok (some listener) := by
      obtain ⟨_, _, _, read⟩ := slot
      exact read
    have wouldReset : Tcp.row_would_owe_reset mem after index seg =
        ok ((seg.flags &&& arrive.ACK) != 0#u8) := by
      unfold Tcp.row_would_owe_reset
      rw [readRow, bind_ok, has_flag]
      simp [noRst, show listener.incarnation.state = .Listen from listening, has_flag]
    have opening := TcpLayerTier1.listen_syn_would_owe_reset_spec mem after index listener seg
      decoded.options.mss readRow listening
    let open_ := (TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
      !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
      decoded.options.mss.any (fun m => decide (m.val + 20 ≤
        TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome)))
    by_cases offered : after.owed_len = Slice.len ((owedLaw laws).view after.owed) ∧
        (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true
    · obtain ⟨ends, readEnds, _, _, _⟩ :=
        TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port
          decoded.fields.destination_port
      obtain ⟨present, echo, stamps⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists seg
      obtain ⟨_, back, readAgain, mutate⟩ := laws.rows.1 after.rows index
      rw [readRow] at readAgain
      obtain rfl := Result.ok_injective readAgain
      have take := (TcpLayerTopHandshakeTakeRow.take_general_after_tick_listen_spec mem laws
        start net bytes sy ce now clock decoded seg i index clocked after
        listener back ends present echo step decode segment keepSeg stamps findStepped tick found
        mutate listening readEnds ((seg.flags &&& arrive.ACK) != 0#u8) open_
        (fun _ => wouldReset) (fun _ => opening)).1 offered
      exact onOffered noRst offered.1 take
    · have roomOf (owes : (((seg.flags &&& arrive.ACK) != 0#u8) || open_) = true) :
          after.owed_len.val < ((owedLaw laws).view after.owed).length := by
        have le := owedLe
        have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
          intro same
          apply offered
          refine ⟨UScalar.eq_of_val_eq ?_, owes⟩
          rw [Slice.len_val]
          exact same
        omega
      by_cases ackSet : (seg.flags &&& arrive.ACK) ≠ 0#u8
      · exact onAck noRst ackSet (roomOf (by simp [bne_iff_ne.mpr ackSet]))
      · have noAck : (seg.flags &&& arrive.ACK) = 0#u8 := not_not.mp ackSet
        have synSet : (seg.flags &&& arrive.SYN) ≠ 0#u8 := by
          rcases flagged with ack | syn
          · exact absurd ack ackSet
          · exact syn
        obtain ⟨_, _, _, _, _, _, _, stamps⟩ :=
          TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) seg segment
        have stampsPresent : seg.stamps.isSome = decoded.options.timestamps.isSome := by
          rw [stamps, Option.isSome_map]
        by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable listener decoded
        · exact onAccept noRst noAck synSet usable
        · have resetBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst = ((seg.flags &&& arrive.RST) != 0#u8) := by
            have test := TcpLayerArrive.has_rst seg.flags
            rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
            exact (Result.ok_injective test).symm
          have synBit : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = ((seg.flags &&& arrive.SYN) != 0#u8) := by
            have test := TcpLayerArrive.has_syn seg.flags
            rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
            exact (Result.ok_injective test).symm
          have small : decoded.options.mss.any (fun m => decide (m.val + 20 ≤
              TcpProtoSpec.synHdrSize (listener.settings.offer_timestamps && seg.stamps.isSome))) = true := by
            rw [stampsPresent]
            unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at usable
            by_contra no
            exact usable (Bool.eq_false_iff.mpr no)
          have opens : open_ = true := by
            simp only [open_, resetBit, synBit, noRst, small, bne_iff_ne.mpr synSet]
            rfl
          exact onReject noRst noAck synSet usable (roomOf (by rw [opens, Bool.or_true]))

/-- A due TIME-WAIT arrival: the actual timeout, then the CLOSED port path,
the consumed reset or the offered segment, or the listener found by the
second lookup. -/
theorem time_wait_due_full {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key s l h)
    (prepare : 0 < s.owed_len.val → Machines.Calls.OwesPrepare (tcpTakes mem) s now)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .TimeWait) (due : TimeWaitArrivalDue s row now) :
    ArriveObl mem laws config key s l h now b := by
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (by rw [state]; trivial)⟩
  refine arrive_close_transport now b rel phase fun unicast => ?_
  have deadline : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow s now) = true := due
  obtain ⟨net, bytes, sy, ce, rows, startRel, observed, startTarget, publicRun⟩ :=
    TcpLayerTopCloseArriveDue.time_wait_public_take_general now b rel selected.target state unicast
  obtain ⟨proto, dg, src, dst, decoded, input, addresses, network, data, decode, syns,
    keep, find, startSlot, ceRead⟩ := observed
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have deadlineStart : TcpLayerTopCloseSpec.isTimeWaitDue row (effNow start now) = true := deadline
  obtain ⟨p, d, src', dst', net', bytes', decoded', seg, sy', transport, addresses',
    network', data', decode', segment, syns', keepSeg, findStepped, after, _, events,
    step, tick, frame, _, _, kept, atTime, onTime, lookup⟩ :=
      TcpLayerTopCloseArriveDue.time_wait_arrival_after_tick now b startRel startTarget deadlineStart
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
  subst input
  have broadcastFree := unicast _ _ _ _ _ rfl addresses network
  have clockAfter : after.clock = effNow start now := frame.clock.trans (stepped_clock start now)
  have clockBefore : (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv
  have sameLen : after.owed_len = s.owed_len := by
    rw [frame.owed_len]
    unfold stepped
    split <;> rfl
  have sameOwed : after.owed = s.owed := by
    rw [frame.owed]
    unfold stepped
    split <;> rfl
  have fullBefore (full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)) :
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) := by
    rw [← sameLen, ← sameOwed]
    exact full
  have atTime' : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock l now) events := by
    rw [← clockBefore]
    exact atTime
  have onTime' : OnTime (tcpHostForm config.receive_bytes key) l events
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
    rw [← clockBefore]
    exact onTime
  rcases lookup with ⟨index, listener, different, slot, listening, found⟩ |
      ⟨unmatched, restart, receiveReset, untaken⟩
  · -- The listener found by the second lookup.
    refine dispatch_listener_after_timeout (laws := laws) now (effNow start now) sy ce
      step decode segment keepSeg findStepped tick found slot listening kept.clock_inv.owed_len_le
      ?_ ?_ ?_ ?_ ?_
    · intro ignore
      exact TcpLayerTopCloseArriveDue.finish_time_wait_due_listener_ignored now (effNow start now)
        proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped
        tick found slot listening ignore clockAfter clockBefore kept atTime onTime publicRun
    · intro noRst full take
      have control := due_control (h := h) (proto := proto) startRel state addresses network data
        decode segment find startSlot (by simp [noRst])
      exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ rel
        (fullBefore full) prepare control (publicRun _ _ take) kept atTime' onTime'
    · intro noRst ackSet room
      exact TcpLayerTopCloseArriveTwListener.finish_listener_reset_ack now (effNow start now) proto dg
        addresses network data syns decode segment keepSeg broadcastFree step findStepped tick found
        slot listening noRst ackSet room clockAfter clockBefore kept atTime onTime publicRun
    · intro noRst noAck synSet usable
      exact TcpLayerTopCloseArriveTwListener.finish_listener_accept now (effNow start now) proto dg
        addresses network data syns decode segment keepSeg broadcastFree step findStepped tick found
        slot listening noRst noAck synSet usable clockAfter clockBefore kept atTime onTime publicRun
    · intro noRst noAck synSet rejected room
      exact TcpLayerTopCloseArriveTwListener.finish_listener_zero_mss offerRead now (effNow start now)
        proto dg addresses network data syns decode segment keepSeg broadcastFree step findStepped tick
        found slot listening noRst noAck synSet rejected room clockAfter clockBefore kept atTime onTime publicRun
  · -- No row matches after the timeout.
    cases resetFlag : ((seg.flags &&& arrive.RST) != 0#u8)
    · by_cases full : after.owed_len = Slice.len ((owedLaw laws).view after.owed)
      · have arrived := publicRun .Untaken after (untaken ce full resetFlag)
        have control := due_control (h := h) (proto := proto) startRel state addresses network data decode segment find
          startSlot resetFlag
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_untaken now _ rel (fullBefore full)
          prepare control arrived kept atTime' onTime'
      · have roomAfter : after.owed_len.val < ((owedLaw laws).view after.owed).length := by
          have le := kept.clock_inv.owed_len_le
          have ne : after.owed_len.val ≠ ((owedLaw laws).view after.owed).length := by
            intro same
            apply full
            apply UScalar.eq_of_val_eq
            rw [Slice.len_val]
            exact same
          omega
        have resume (r next) (run : Tcp.take_general mem after net bytes sy ce (effNow start now) =
            ok (r, next)) :
            (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, next) := by
          apply publicRun r next
          rw [restart ce (.inr full)]
          exact run
        exact TcpLayerTopCloseArriveDue.finish_time_wait_due_closed now (effNow start now) proto dg
          addresses network data decode syns ceRead keep broadcastFree unmatched roomAfter
          clockAfter clockBefore kept atTime onTime resume
    · obtain ⟨owed, view, raw⟩ := receiveReset ce resetFlag
      have arrived := publicRun .Closed { after with owed := owed } raw
      obtain ⟨src'', dst'', net'', bytes'', _, _, inputSpec, addresses'', network'', data'',
        _, _, inputBytes, inputLocal, broadcast, _, pairNet, below, _, _⟩ :=
        TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
      rw [addresses] at addresses''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addresses'')
      rw [network] at network''
      obtain rfl := Option.some.inj (Result.ok_injective network'')
      rw [data] at data''
      obtain rfl := Result.ok_injective data''
      obtain ⟨wireSegment, received, header, _⟩ :=
        TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
      have wire : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept wireSegment) := by
        cases net <;> exact received
      obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
      obtain ⟨rawSegment, readSegment, _, _, flags, _⟩ := seg_of_spec decoded bytes offset
      rw [segment] at readSegment
      obtain rfl := Result.ok_injective readSegment
      have nativeRst := TcpLayerArrive.has_rst seg.flags
      rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, resetFlag] at nativeRst
      have wireRst : wireSegment.header.flags.rst = true := by
        rw [header, ← flags]
        exact (Result.ok_injective nativeRst).symm
      obtain ⟨suffix, related, later, timed, -⟩ :=
        TcpLayerTopHandshakeArriveDispatch.observe_closed_port_reset (effNow start now) proto dg
          kept clockAfter view network unmatched wire (by rw [header]) (by rw [header])
          wireRst inputBytes inputLocal (broadcast.trans broadcastFree) pairNet below
      refine ⟨.Done, _, arrived, trivial, .inl ⟨events ++ suffix, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa only [answer, ← List.append_assoc] using related
      · rw [← clockBefore]
        intro event member time recorded
        rcases List.mem_append.mp member with early | late
        · exact atTime event early time recorded
        · exact later event late time recorded
      · rw [← clockBefore]
        intro recoverable
        simpa only [List.append_assoc] using timed (onTime recoverable)
      · intro impossible
        cases impossible
      · intro x impossible
        cases impossible

/-- The `time_wait_due_listener` field of `CloseArrivalLeaves`. -/
theorem time_wait_due_listener {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} (rel : TcpTopRel mem laws config key s l h)
    (total : PrepareTotal mem laws config key)
    (offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws) :
    ∀ i row hasFin,
      SelectedCloseArrival mem laws config key s l b i row hasFin →
      row.state = .TimeWait → TimeWaitArrivalDue s row now →
      TimeWaitDueListener mem laws config key s l h now i → ArriveObl mem laws config key s l h now b :=
  fun _ _ _ selected state due _ =>
    time_wait_due_full rel (prepare_owed total now rel) offerRead selected state due

#print axioms time_wait_due_full
#print axioms time_wait_due_listener

end TcpLayerTopCloseArriveTwLeaves
