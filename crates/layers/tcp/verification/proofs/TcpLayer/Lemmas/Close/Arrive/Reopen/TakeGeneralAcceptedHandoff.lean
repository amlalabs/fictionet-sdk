import TcpLayer.Lemmas.Handshake.Listen.MappedPeer
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.Conn.EndTimeWait
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Match.AcceptSynRowMatchesIncCore
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.ConfirmQuietOf
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Lemmas.Handshake.Listen.ListenWithMtuAccept
import TcpLayer.Lemmas.Handshake.Listen.AcceptSynWithMtuNeZero
import TcpLayer.Lemmas.Handshake.Listen.MssUsable
import TcpLayer.Lemmas.Handshake.Listen.Numbered
import TcpLayer.Lemmas.Handshake.Listen.Still
import TcpLayer.Lemmas.Handshake.Cookie.ListenMtu
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveReopen

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M B E R O : Type}
variable (mem : memory.Memory M B E R O)

/-- The selected listener read after the donor is closed, followed by the
two observable slot writes and the floor carried into SYN-RECEIVED, before
the number of the SYN,ACK is chosen (`TcpLayerSynNumbered.Numbered`). The
listener's send-room check and its arrival read the host's stored device MTU,
as `Tcp::arrive` passes `self.device_mtu` (RFC 9293 section 3.7.1). -/
structure AcceptedHandoff (host final : Tcp M B E R O) (donor listener : Usize)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (ce : Bool) (clock : U64) (previous next closed prepared accepted : conn.Conn B E) : Prop where
  distinct : listener ≠ donor
  donor_before : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor =
    ok (some previous)
  donor_tw : previous.incarnation.state = .TimeWait
  listener_find : Tcp.find_for_with true mem host net decoded.fields.source_port
    decoded.fields.destination_port = ok (some listener)
  donor_fresh : arrive.Conn.may_hand_off_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst previous seg next.settings.offer_timestamps = ok true
  listener_room : Tcp.syn_would_owe_reset mem host listener seg decoded.options.mss net
    host.device_mtu = ok false
  donor_end : conn.Conn.end_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst previous = ok closed
  donor_read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows donor =
    ok (some closed)
  donor_closed : closed.incarnation.state = .Closed
  donor_report : closed.reports.close = .Normal
  donor_pending : closed.reports.pending = true
  donor_generation : closed.generation = previous.generation
  listener_read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows listener =
    ok (some accepted)
  listener_arrives : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst next host.key host.micros decoded seg bytes net
    decoded.fields.source_port decoded.fields.destination_port ce next.settings.offer_timestamps clock
    host.device_mtu = ok (.None, prepared)
  prepared_state : prepared.incarnation.state = .SynReceived
  listener_state : accepted.incarnation.state = .SynReceived
  listener_generation : accepted.generation = next.generation
  listener_inherits : accepted.reopen = { from_tw := true, prev_max := previous.incarnation.send.max }
  listener_refresh : conn.Conn.refresh_cold_mask
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { prepared with reopen := { from_tw := true, prev_max := previous.incarnation.send.max } } =
      ok accepted
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows
  unchanged : ∀ other, other ≠ donor → other ≠ listener →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows other =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows other
  host_frame : final = { host with rows := final.rows, reports_owed := true }

/-- The host selects the listener using its Timestamp offer and its send-room
check. The two reads still refer to the rows before the donor closes. -/
theorem time_wait_handoff_accepts {host : Tcp M B E R O} {donor listener : Usize}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {previous next : conn.Conn B E} {mtu : U32}
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.incarnation.state = .TimeWait)
    (findListener : Tcp.find_for_with true mem host net decoded.fields.source_port
      decoded.fields.destination_port = ok (some listener))
    (listenerRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows listener = ok (some next))
    (fresh : arrive.Conn.may_hand_off_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst previous seg next.settings.offer_timestamps = ok true)
    (sendRoom : Tcp.syn_would_owe_reset mem host listener seg decoded.options.mss net mtu =
      ok false) :
    Tcp.time_wait_handoff mem host donor net decoded.fields.source_port decoded.fields.destination_port
      seg decoded.options.mss mtu = ok (next.settings.offer_timestamps, some listener) :=
  TcpEffect.time_wait_handoff_listener_check mem syn donorRead donorState findListener listenerRead fresh sendRoom

/-- The listener clock advances before the SYN is taken. Its wake is disarmed,
so the packet runs the ordinary native listener arrival; nothing on the accepted row starts to wait. -/
private theorem arrive_on_listener {next accepted : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ce offers : Bool}
    {clock : U64} {ends : conn.Ends} {mtu : U32}
    (listenerState : next.incarnation.state = .Listen)
    (wake : next.incarnation.timers.wake = seq.FAR)
    (clockLe : next.now.val ≤ clock.val)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (still : accepted.send_buffer.len = 0#usize ∧ accepted.incarnation.send.fin = .None)
    (listenRun : listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { next with now := clock } key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock mtu = ok (.None, accepted)) :
    arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      next key micros decoded seg bytes net decoded.fields.source_port decoded.fields.destination_port
      ce offers clock mtu = ok (.None, accepted) := by
  rw [← TcpEffect.waitedRow_idle still.1 (TcpEffect.finUnsent_none accepted still.2), ← TcpEffect.thenWaits_ok,
    ← listenRun, TcpEffect.arrive_row_with_mtu_eq]
  have clockRead : (if clock > next.now then (ok clock : Result U64) else ok next.now) = ok clock := by
    split
    · rfl
    · congr 1
      exact UScalar.eq_of_val_eq (Nat.le_antisymm clockLe (Nat.le_of_not_gt ‹_›))
  rw [clockRead, bind_ok, wake, TcpLayerTier1.reached_far, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, listenerState, readEnds]
  split
  · rename_i zero
    subst zero
    rfl
  · rfl

/-- Close the donor, then take the SYN on the listener, attach the donor's
previous send maximum to the newly accepted row and choose the number of its
SYN,ACK: the host `whole` that the run leaves. -/
theorem accepted_handoff (laws : TcpStorageLaws mem)
    {host : Tcp M B E R O} {donor listener : Usize} {previous next accepted : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {ce : Bool} {clock : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {owed : Slice Owed}
    {ends : conn.Ends}
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.incarnation.state = .TimeWait)
    (listenerSlot : SlotSome mem host listener next)
    (listenerState : next.incarnation.state = .Listen)
    (routed : Tcp.time_wait_handoff mem host donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss host.device_mtu =
      ok (next.settings.offer_timestamps, some listener))
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref host.owed = ok owed)
    (room : host.owed_len = Slice.len owed →
      Tcp.row_would_owe_reset mem host listener seg = ok false ∧
      Tcp.syn_would_owe_reset mem host listener seg decoded.options.mss net host.device_mtu =
        ok false)
    (listenerWake : next.incarnation.timers.wake = seq.FAR)
    (listenerClock : next.now.val ≤ clock.val)
    (readEnds : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (still : accepted.send_buffer.len = 0#usize ∧ accepted.incarnation.send.fin = .None)
    (listenRun : listen_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { next with now := clock } host.key decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted seg ends clock host.device_mtu = ok (.None, accepted))
    (acceptedState : accepted.incarnation.state = .SynReceived)
    (acceptedGeneration : accepted.generation = next.generation)
    (waits : TcpEffect.synUnsent accepted = true ∧ accepted.owes = true ∧ accepted.now = clock)
    (atClock : host.clock = clock) :
    ∃ closed receiver final whole seated,
      AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock previous next closed accepted receiver ∧
      TcpLayerTakeGeneral.AtRow mem host donor net bytes decoded seg ce clock host.device_mtu (.Row listener) whole ∧
      TcpLayerSynNumbered.Numbered mem final whole listener receiver seated := by
  obtain ⟨_, listenerCounted, listenerBelow, listenerRead⟩ := listenerSlot
  obtain ⟨actual, selected, atListener, _, fresh, fitting⟩ :=
    TcpEffect.time_wait_handoff_selected mem donorRead donorState routed
  have sameListener : actual = next :=
    Option.some.inj (Result.ok_injective (atListener.symm.trans listenerRead))
  subst actual
  have distinct : listener ≠ donor := by
    intro sameSlot
    rw [sameSlot, donorRead] at listenerRead
    obtain rfl := Option.some.inj (Result.ok_injective listenerRead)
    rw [donorState] at listenerState
    cases listenerState
  obtain ⟨_, putDonor, read, editDonor⟩ := laws.read_row_mut host.rows donor
  rw [donorRead] at read
  obtain rfl := Result.ok_injective read
  obtain ⟨closed, ended, closedState, closedReport, closedPending, closedGeneration⟩ :
      ∃ closed, conn.Conn.end_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst previous = ok closed ∧
        closed.incarnation.state = .Closed ∧ closed.reports.close = .Normal ∧
        closed.reports.pending = true ∧ closed.generation = previous.generation := by
    rw [TcpEffect.end_time_wait_eq, TcpEffect.close_row_eq]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  let afterDonor : Tcp M B E R O := { host with reports_owed := true, rows := putDonor (some closed) }
  obtain ⟨donorCount, readAfterDonor⟩ := laws.write_row_mut host.rows donor previous putDonor editDonor closed
  have keptListener : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row afterDonor.rows listener =
      ok (some next) := by
    dsimp only [afterDonor]
    rw [readAfterDonor, ite_eq_right distinct]
    exact listenerRead
  obtain ⟨_, putListener, read, editListener⟩ := laws.read_row_mut afterDonor.rows listener
  rw [keptListener] at read
  obtain rfl := Result.ok_injective read
  have arrival := arrive_on_listener mem (micros := host.micros) (bytes := bytes) (ce := ce)
    (offers := next.settings.offer_timestamps) listenerState listenerWake listenerClock readEnds still listenRun
  obtain ⟨mask, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { accepted with reopen := { from_tw := true, prev_max := previous.incarnation.send.max } }
  let receiver : conn.Conn B E := { accepted with
    reopen := { from_tw := true, prev_max := previous.incarnation.send.max }
    incarnation.cold_mask := mask }
  have receiverState : receiver.incarnation.state = .SynReceived := acceptedState
  let final : Tcp M B E R O := { afterDonor with rows := putListener (some receiver) }
  obtain ⟨listenerCount, readAfterListener⟩ :=
    laws.write_row_mut afterDonor.rows listener next putListener editListener receiver
  obtain ⟨seated, -, numbered⟩ := TcpLayerSynNumbered.numbered_back laws (row := receiver)
    ⟨_, donorCount.trans listenerCounted, listenerBelow, keptListener⟩ editListener
    ⟨waits.1, waits.2.1, waits.2.2.trans atClock.symm⟩
  have settled : settle_taken_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst accepted
      next.incarnation.state (some previous.incarnation.send.max) host.key host.micros clock = ok seated := by
    have handed : TcpEffect.handedOver mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst accepted (some previous.incarnation.send.max) = ok receiver := by
      simp only [TcpEffect.handedOver, acceptedState, TcpLayerStateRead.synReceived, ↓reduceIte]
      exact refresh
    rw [TcpEffect.settle_taken_syn_eq, handed, listenerState, ← atClock]
    simpa only [bind_ok, numbered.unsent, ↓reduceIte] using numbered.run
  have native : TcpLayerTakeGeneral.AtRow mem host donor net bytes decoded seg ce clock host.device_mtu (.Row listener)
      { afterDonor with rows := putListener (some seated) } :=
    .taken routed view (by simpa only [TcpLayerTakeGeneral.handoffSlot] using room) (.live rfl editDonor ended)
      (.live editListener arrival settled (.quiet (.inl rfl)) (by split <;> exact .none rfl))
  refine ⟨closed, receiver, final, _, seated, {
    distinct := distinct
    donor_before := donorRead
    donor_tw := donorState
    listener_find := selected
    donor_fresh := fresh
    listener_room := fitting
    donor_end := ended
    donor_read := ?_
    donor_closed := closedState
    donor_report := closedReport
    donor_pending := closedPending
    donor_generation := closedGeneration
    listener_read := ?_
    listener_arrives := arrival
    prepared_state := acceptedState
    listener_state := receiverState
    listener_generation := acceptedGeneration
    listener_inherits := rfl
    listener_refresh := refresh
    count := ?_
    unchanged := ?_
    host_frame := rfl }, native, numbered⟩
  · exact (readAfterListener donor).trans ((ite_eq_right (Ne.symm distinct)).trans
      ((readAfterDonor donor).trans (ite_eq_left rfl)))
  · exact (readAfterListener listener).trans (ite_eq_left rfl)
  · exact listenerCount.trans donorCount
  · intro other otherDonor otherListener
    exact (readAfterListener other).trans ((ite_eq_right otherListener).trans
      ((readAfterDonor other).trans (ite_eq_right otherDonor)))

/-- The accepted native row is the accept result at the device MTU `mtu` with
its endpoint-derived Timestamp offset installed. -/
structure HandoffListenerPrepared (next prepared initial : conn.Conn B E)
    (key : Array U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (network : fictionet_proto_tcp.segment.Network)
    (ends : conn.Ends) (clock : U64) (offset : U32) (mtu : U32) : Prop where
  route : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends
  accept : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { next with now := clock }
    decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends clock mtu =
      ok initial
  offset_read : ts_offset key ends = ok offset
  hasSendRoom : initial.agreed.send_mss ≠ 0#u64
  endpoints : prepared.ends = ends
  prepared : prepared = { initial with incarnation.send_cold.ts_offset :=
    TcpLayerTopHandshakeConnSpecs.listenOffset initial offset }

/-- The native positive-room route uses the listener SYN receipt at the
host's device MTU before installing the donor's sequence floor. -/
theorem accepted_handoff_of_initial_syn (laws : TcpStorageLaws mem)
    {host : Tcp M B E R O} {donor listener : Usize} {previous next : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} (unmapped : TcpEffect.mappedOf net = false)
    {bytes : Slice U8} (ce : Bool) (clock : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.state = .TimeWait)
    (listenerSlot : SlotSome mem host listener next)
    (listenerState : next.state = .Listen)
    (routed : Tcp.time_wait_handoff mem host donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss host.device_mtu =
      ok (next.settings.offer_timestamps, some listener))
    (noRst : (seg.flags &&& arrive.RST) = 0#u8)
    (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable host.device_mtu net next decoded)
    (listenerWake : next.timers.wake = seq.FAR) (atClock : host.clock = clock) (listenerClock : next.now.val ≤ clock.val) :
    ∃ closed prepared accepted final whole seated initial ends offset,
      HandoffListenerPrepared mem next prepared initial host.key decoded seg net ends clock offset
        host.device_mtu ∧
      AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
        previous next closed prepared accepted ∧
      TcpLayerTakeGeneral.AtRow mem host donor net bytes decoded seg ce clock host.device_mtu (.Row listener) whole ∧
      TcpLayerSynNumbered.Numbered mem final whole listener accepted seated := by
  obtain ⟨_, _, _, listenerRead⟩ := id listenerSlot
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  let nextNow : conn.Conn B E := { next with now := clock }
  obtain ⟨ends, readEnds, _, _, endsNetwork⟩ :=
    TcpLayerTopHandshakeRowSpecs.ends_of_spec net decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨offset, offsetRun, _⟩ := TcpLayerTopTimersEmitRow.ts_offset_spec host.key ends
  obtain ⟨initial, initRun, state, generation, endpoints, _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_spec bR bM eR eM (bufLaw laws) nextNow
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends clock
      host.device_mtu
  have stamps : seg.stamps = TcpEffect.segStamps decoded.options := by
    cases TcpEffect.seg_of_to_run segment
    rfl
  have roomNet : (if next.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss net host.device_mtu).val := by
    rw [stamps, TcpEffect.segStamps, Option.isSome_map]
    exact usable
  have roomEnds : (if nextNow.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss ends.network host.device_mtu).val := by
    have sameNet : ends.network = TcpLayerTopHandshakeArriveListenSyn.swapNet net := by cases net <;> exact endsNetwork
    show (if next.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) < _
    rw [sameNet]
    revert roomNet
    generalize net = n
    cases n <;> exact id
  have positive : initial.agreed.send_mss ≠ 0#u64 :=
    TcpLayerListenMtu.accept_syn_with_mtu_ne_zero bR bM eR eM nextNow initial decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends clock host.device_mtu
      initRun roomEnds
  have listenRun := TcpLayerListenMtu.listen_with_mtu_initial_syn_of_accept bR bM eR eM
    (key := host.key) offsetRun
    (TcpLayerMappedPeer.mapped_peer_of_source (by cases net <;> exact endsNetwork) unmapped)
    noRst noAck syn noFin initRun positive
  have resetFree : Tcp.row_would_owe_reset mem host listener seg = ok false := by
    rw [TcpLayerRowWouldOweReset.listen_eq mem listenerRead listenerState noRst, noAck]
    simp
  have room : Tcp.syn_would_owe_reset mem host listener seg decoded.options.mss net host.device_mtu =
      ok false :=
    TcpLayerListenMtu.syn_would_owe_reset_listen_room mem host listenerRead listenerState seg
      decoded.options.mss net host.device_mtu roomNet
  have still := TcpLayerListenMtu.accepted_still laws initRun
  have waits := TcpLayerSynNumbered.accepted_waits (bufLaw laws) initRun
  obtain ⟨closed, accepted, final, whole, seated, run⟩ := accepted_handoff mem laws donorRead donorState listenerSlot
    listenerState routed ((owedLaw laws).as_ref host.owed) (fun _ => ⟨resetFree, room⟩)
    listenerWake listenerClock readEnds (by exact still) listenRun state generation
    waits atClock
  let stamped := { initial with incarnation.send_cold.ts_offset :=
    TcpLayerTopHandshakeConnSpecs.listenOffset initial offset }
  have endpointFrame : stamped.ends = ends := endpoints
  exact ⟨closed, stamped, accepted, final, whole, seated, initial, ends, offset,
    ⟨readEnds, initRun, offsetRun, positive, endpointFrame, rfl⟩, run⟩

/-- Installing the inherited sequence floor preserves the accepted tuple. -/
theorem AcceptedHandoff.listener_ends
    {host final : Tcp M B E R O} {donor listener : Usize}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ce : Bool} {clock : U64}
    {previous next closed prepared accepted : conn.Conn B E}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted) :
    accepted.ends = prepared.ends := by
  obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ run.listener_refresh
  rw [shape]

/-- A positive native routing result at the device MTU identifies the first
matching listener in the host log and takes the listener's SYN receipt at
that MTU. -/
theorem accepted_handoff_of_selected
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
    {host : Tcp M B E R O} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {donor listener : Usize} {previous : conn.Conn B E} {offers ce : Bool} {clock : U64}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    (unmapped : TcpEffect.mappedOf net = false) {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (timing : ClockInv mem laws config key cookieKey deviceMtu host l)
    (atClock : host.clock = clock)
    (network : network_of src dst = ok (some net))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (donorSlot : SlotSome mem host donor previous)
    (timeWait : previous.state = .TimeWait)
    (selected : Tcp.time_wait_handoff mem host donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss deviceMtu = ok (offers, some listener)) :
    let pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address :=
      ⟨⟨tcpToAddr dst, UInt16.ofNat decoded.fields.destination_port.val⟩,
       ⟨tcpToAddr src, UInt16.ofNat decoded.fields.source_port.val⟩⟩
    ∃ next closed prepared accepted final whole seated initial ends offset,
      SlotSome mem host listener next ∧ next.state = .Listen ∧ next.settings.offer_timestamps = offers ∧
      (⟨boundToAddr next.bound, UInt16.ofNat next.ends.local_port.val, none⟩ :
        TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address).takes pair ∧
      firstMatchingListener cs (toHostLog l) pair = some (slotRecordId listener next) ∧
      TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net next decoded ∧
      HandoffListenerPrepared mem next prepared initial host.key decoded seg net ends clock offset
        deviceMtu ∧
      AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
        previous next closed prepared accepted ∧
      TcpLayerTakeGeneral.AtRow mem host donor net bytes decoded seg ce clock host.device_mtu (.Row listener) whole ∧
      TcpLayerSynNumbered.Numbered mem final whole listener accepted seated := by
  intro pair
  have mtuEq : host.device_mtu = deviceMtu := timing.device_mtu_eq
  subst mtuEq
  obtain ⟨_, _, _, donorRead⟩ := donorSlot
  obtain ⟨next, found, nextRead, offer, fresh, room⟩ :=
    TcpEffect.time_wait_handoff_selected mem donorRead timeWait selected
  obtain ⟨listenerRow, slot, state, takes, ordered⟩ :=
    TcpLayerTopHandshakeSynRecvListenRules.firstMatchingListener_of_find reads rows network found
  have same := TcpLayerTopRowsInvPlus.slotSome_eq_of_row slot nextRead
  subst listenerRow
  rw [← offer] at fresh selected
  rw [TcpLayerTier1.may_hand_off_time_wait_eq] at fresh
  have inScope := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Result.ok_injective fresh)).2).1
  obtain ⟨syn, noAck, noRst, noFin⟩ := TcpLayerTier1.timeWaitSynScope_flags inScope
  have readFlag (mask : U8) {value : Bool} (read : arrive.has seg.flags mask = ok value) :
      ((seg.flags &&& mask) != 0#u8) = value := by
    rw [TcpLayerHas.has_eq] at read
    exact Result.ok_injective read
  have setSyn := (readFlag _ (TcpLayerArrive.has_syn seg.flags)).trans syn
  have clearAck := bne_eq_false_iff_eq.mp ((readFlag _ (TcpLayerArrive.has_ack seg.flags)).trans noAck)
  have clearRst := bne_eq_false_iff_eq.mp ((readFlag _ (TcpLayerArrive.has_rst seg.flags)).trans noRst)
  have clearFin := bne_eq_false_iff_eq.mp ((readFlag _ (TcpLayerArrive.has_fin seg.flags)).trans noFin)
  have stamps : seg.stamps = TcpEffect.segStamps decoded.options := by
    cases TcpEffect.seg_of_to_run segment
    rfl
  have usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable host.device_mtu net next decoded := by
    by_contra rejected
    have owes := TcpLayerListenMtu.syn_would_owe_reset_listen_no_room mem host nextRead state seg
      decoded.options.mss net host.device_mtu setSyn clearRst clearFin
      (TcpLayerTopHandshakeArriveListenSyn.listenSynMssUsable_ne_zero_of_not rejected) (by
        unfold TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable at rejected
        rw [stamps, TcpEffect.segStamps, Option.isSome_map]
        omega)
    rw [owes] at room
    simp at room
  have listenerWake := ((rows.slot_wf listener next slot).listener state).1
  have listenerClock : next.now.val ≤ clock.val := by
    rw [← atClock]
    exact timing.row_now_le listener next slot
  obtain ⟨closed, prepared, accepted, final, whole, seated, initial, ends, offset, receipt, run⟩ :=
    accepted_handoff_of_initial_syn mem laws unmapped ce clock segment donorRead timeWait slot state selected
      clearRst clearAck setSyn clearFin usable listenerWake atClock listenerClock
  exact ⟨next, closed, prepared, accepted, final, whole, seated, initial, ends, offset, slot, state,
    offer, takes, ordered, usable, receipt, run⟩

/-- A LISTEN row's SYN send-room check answers at every MTU: at MTU 0, and
for a segment without SYN or with RST or FIN, as without a device; otherwise
by the device MSS against the SYN,ACK's option overhead. -/
private theorem listener_syn_reset_total {host : Tcp M B E R O} {listener : Usize}
    {next : conn.Conn B E}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows listener = ok (some next))
    (listening : next.incarnation.state = .Listen)
    (seg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    ∃ blocked, Tcp.syn_would_owe_reset mem host listener seg mss net mtu = ok blocked := by
  have zeroRead : ∃ blocked, Tcp.syn_would_owe_reset mem host listener seg mss net 0#u32 = ok blocked :=
    ⟨_, TcpEffect.listen_syn_would_owe_reset_with_zero_mtu mem host listener seg mss net
      (TcpLayerTier1.listen_syn_would_owe_reset_spec mem host listener next seg mss read listening)⟩
  by_cases free : ((seg.flags &&& arrive.RST) != 0#u8) = true ∨
      ((seg.flags &&& arrive.SYN) != 0#u8) = false ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true
  · rw [TcpLayerCookieListenMtu.syn_would_owe_reset_free mem host listener seg mss net mtu 0#u32 free]
    exact zeroRead
  by_cases zero : mtu = 0#u32
  · subst zero
    exact zeroRead
  obtain ⟨rstClear, rest⟩ := not_or.mp free
  obtain ⟨synSet, finClear⟩ := not_or.mp rest
  have syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true := by simpa using synSet
  have noRst : (seg.flags &&& arrive.RST) = 0#u8 :=
    bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr rstClear)
  have noFin : (seg.flags &&& arrive.FIN) = 0#u8 :=
    bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr finClear)
  by_cases fits : (if next.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss net mtu).val
  · exact ⟨false, TcpLayerListenMtu.syn_would_owe_reset_listen_room mem host read listening seg mss net
      mtu fits⟩
  · exact ⟨true, TcpLayerListenMtu.syn_would_owe_reset_listen_no_room mem host read listening seg mss
      net mtu syn noRst noFin zero (Nat.le_of_not_lt fits)⟩

/-- The live donor's native decision at the device MTU is total. The possible
recipient is read by the ordinary listener scan, with the current listener's
send-room check. -/
theorem time_wait_handoff_decision {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize} {host : Tcp M B E R O}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {donor : Usize} {previous : conn.Conn B E}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (network : network_of src dst = ok (some net))
    (donorSlot : SlotSome mem host donor previous) (timeWait : previous.state = .TimeWait) :
    ∃ offers recipient,
      Tcp.time_wait_handoff mem host donor net decoded.fields.source_port
        decoded.fields.destination_port seg decoded.options.mss deviceMtu = ok (offers, recipient) := by
  obtain ⟨_, counted, _, donorRead⟩ := donorSlot
  simp only [TcpEffect.time_wait_handoff_eq]
  split
  · have donorState : previous.incarnation.state = .TimeWait := timeWait
    simp only [donorRead, bind_ok, donorState]
    obtain ⟨recipient, find⟩ := TcpLayerFindFor.find_for_listener_ok (mem := mem) laws.rows host net
      decoded.fields.source_port decoded.fields.destination_port counted
    simp only [find, bind_ok]
    cases recipient with
    | none => exact ⟨_, _, rfl⟩
    | some listener =>
      obtain ⟨next, nextSlot, listening, _, _⟩ :=
        TcpLayerTopHandshakeSynRecvListenRules.firstMatchingListener_of_find reads rows network find
      obtain ⟨_, _, _, nextRead⟩ := nextSlot
      simp only [nextRead, bind_ok, TcpLayerTier1.may_hand_off_time_wait_eq]
      split_ifs
      · obtain ⟨blocked, check⟩ := listener_syn_reset_total mem nextRead listening seg
          decoded.options.mss net deviceMtu
        simp only [check, bind_ok]
        split_ifs <;> exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- The accepted handoff is the result of the original packet's native run at
the host's device MTU, with its clock, decode and first lookup in their
original order. -/
theorem take_general_accepted_handoff {host clocked stepped final whole : Tcp M B E R O}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now clock : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {donor listener : Usize} {previous next closed prepared accepted : conn.Conn B E}
    (clockRead : Tcp.step_clock mem host now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (findDonor : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port =
      ok (some donor))
    (tick : Tcp.tick_row_for_take mem clocked donor clock = ok (false, stepped))
    (acceptedRun : AcceptedHandoff mem stepped final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (native : TcpLayerTakeGeneral.AtRow mem stepped donor net bytes decoded seg ce clock stepped.device_mtu
      (.Row listener) whole) :
    Tcp.take_general_with_mtu mem host net bytes syns ce now host.device_mtu =
      ok (.Row listener, whole) := by
  have sameMtu : stepped.device_mtu = host.device_mtu := by
    rw [TcpLayerCookie.tick_row_for_take_device_mtu mem tick]
    obtain ⟨-, rfl⟩ := TcpLayerStepClock.step_clock_ok mem clockRead
    rfl
  rw [← sameMtu]
  exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept clockRead decode segment keep
    (.row findDonor tick
      (TcpLayerCookieQuiet.open_cookie_listener_quiet mem acceptedRun.donor_before
        (TcpLayerCookieQuiet.quiet_of_state (by rw [acceptedRun.donor_tw]; nofun)))
      native))

/-- The actual recipient keeps the protocol and listener history of the
listener row prepared by its ordinary SYN receipt. -/
theorem AcceptedHandoff.listener_match {laws : TcpStorageLaws mem}
    {host final : Tcp M B E R O} {donor listener : Usize}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm prepared inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm accepted inc :=
  TcpLayerTopHandshakeArriveListenSyn.rowMatchesInc_finish_listener_handoff matched run.listener_refresh

section Rows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpProtoSpec.HostCalls

variable {host final : Tcp M B E R O} {donor listener : Usize}
  {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
  {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
  {ce : Bool} {clock : U64} {previous next closed prepared accepted : conn.Conn B E}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Array U8 32#usize}
  {cs after : Nat → List (Inc Msg)}
  {l lf : List (CallsEv Msg)}

/-- The donor's normal close has the same slot facts as a TIME-WAIT
expiry, with the report already owed by the host. -/
theorem AcceptedHandoff.donor_slot_inv {config : RowPlaces}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l
      host.clock host.reports_owed host.advice_owed donor previous)
    (timeWait : previous.state = .TimeWait) (empty : previous.send_buffer.len = 0#usize) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu after lf
      final.clock final.reports_owed final.advice_owed donor closed := by
  have hEnd := run.donor_end
  rw [TcpEffect.end_time_wait_eq, TcpEffect.close_row_eq] at hEnd
  let terminal := TcpLayerTopCloseSpec.closedRow
    { previous with reports := { previous.reports with close := .Normal, pending := true } }
  have shape : terminal = closed := Result.ok_injective hEnd
  rw [run.host_frame, ← shape]
  have four : HasFourTuple previous.state := by rw [timeWait]; trivial
  have oldWf := before.slot_wf
  have closeOwes : TcpEffect.closeRowOwes previous.reset =
      (match previous.reset with | .None => false | .Owed .. => true) := by
    cases previous.reset <;> rfl
  have cold := TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := previous)
    (row1 := closed) (by rw [← shape])
    (fun flagged => before.cold_mask_sound.1
      (TcpLayerTopTimersTickCloseRow.coldTx_close_row flagged run.donor_closed
        (by rw [← shape]) (by rw [← shape]) (by rw [← shape]) (by rw [← shape])
        (by rw [← shape]) (by rw [← shape]) (by rw [← shape]) (by rw [← shape]) (by rw [← shape])))
    (fun flagged => before.cold_mask_sound.2
      (TcpLayerTopTimersTickCloseRow.coldRx_close_row flagged
        (by rw [← shape]) (by rw [← shape]) (by rw [← shape]) (by rw [← shape]; rfl)
        (by rw [← shape]) (by rw [← shape]) (by rw [← shape]) (by rw [← shape]) (by rw [← shape])))
  rw [← shape] at cold
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed (cs' := after) (l' := lf)
    (ro' := true) (row1 := terminal) before four rfl before.row_now_le
    (fun impossible => by cases impossible) before.advice_owed_sound cold
    rfl rfl rfl rfl oldWf.recv_ring oldWf.send_ring oldWf.sack_board oldWf.early_runs
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hnext_rtt := rfl) closeOwes rfl
    (clear_deferred_iw_bits previous.cold_mask).1 rfl rfl rfl rfl (hempty := empty)

/-- Inheriting the floor changes the cold mask and leaves the ordinary
accepted listener's row clauses intact. -/
theorem AcceptedHandoff.listener_clauses {config : RowPlaces}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (ordinary : RowClauses laws config key prepared) :
    RowClauses laws config key accepted := by
  let inheriting := { prepared with reopen := { from_tw := true, prev_max := previous.incarnation.send.max } }
  obtain ⟨mask, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ inheriting accepted run.listener_refresh
  have refresh := run.listener_refresh.trans (congrArg Result.ok shape)
  rw [shape]
  exact ordinary.of_cold (TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound
    _ _ _ _ inheriting mask refresh) rfl

/-- The floor and cold-mask update preserves the ordinary listener's buffer,
timer and connected-slot bounds and carries its record match. -/
theorem AcceptedHandoff.listener_slot_wf {config : RowPlaces}
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    {last : Option (Inc Msg)} {nm : Nat}
    (ordinary : RowSlotWf deviceMtu laws config last lf nm prepared) :
    RowSlotWf deviceMtu laws config last lf nm accepted := by
  obtain ⟨_, shape⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ accepted run.listener_refresh
  have liftMatch : LastIncMatched deviceMtu laws last lf nm prepared → LastIncMatched deviceMtu laws last lf nm accepted := by
    rintro ⟨inc, records, matched, positive⟩
    exact ⟨inc, records, AcceptedHandoff.listener_match mem run matched,
      by rw [shape]; exact positive⟩
  have notClosed : accepted.state ≠ .Closed := by
    change accepted.incarnation.state ≠ .Closed
    rw [run.listener_state]
    nofun
  have notListen : accepted.state ≠ .Listen := by
    change accepted.incarnation.state ≠ .Listen
    rw [run.listener_state]
    nofun
  refine ordinary.frame (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape])
    (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape]) (by rw [shape])
    (by rw [shape]) (by rw [shape]) (by rw [shape])
    (fun h => (notClosed h).elim) (fun h => (notListen h).elim) ?_ (by rw [shape])
    (initial := by rw [shape]) (handoff := by rw [shape]) (ends := fun gone _ => gone (four_of_live notClosed notListen))
  intro connected
  have before := ordinary.connected (by rw [shape] at connected; exact connected)
  have matched := liftMatch before.matched
  rw [shape] at matched ⊢
  exact { before with matched := matched }

/-- Either native write leaves every other occupied slot at its original index. -/
theorem AcceptedHandoff.slot_other_before
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted) {i : Usize} {row : conn.Conn B E}
    (otherDonor : i ≠ donor) (otherListener : i ≠ listener)
    (slot : SlotSome mem final i row) : SlotSome mem host i row := by
  obtain ⟨count, readCount, bound, readRow⟩ := slot
  exact ⟨count, run.count.symm.trans readCount, bound,
    (run.unchanged i otherDonor otherListener).symm.trans readRow⟩

/-- Each occupied result slot is the closed donor, the accepted listener, or
an untouched slot with its original row. -/
theorem AcceptedHandoff.slot_cases
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted) {i : Usize} {row : conn.Conn B E}
    (slot : SlotSome mem final i row) :
    (i = donor ∧ row = closed) ∨ (i = listener ∧ row = accepted) ∨
      (i ≠ donor ∧ i ≠ listener ∧ SlotSome mem host i row) := by
  have ⟨_, _, _, read⟩ := slot
  by_cases isDonor : i = donor
  · subst i
    exact Or.inl ⟨rfl, Option.some.inj (Result.ok_injective (read.symm.trans run.donor_read))⟩
  by_cases isListener : i = listener
  · subst i
    exact Or.inr (Or.inl ⟨rfl,
      Option.some.inj (Result.ok_injective (read.symm.trans run.listener_read))⟩)
  exact Or.inr (Or.inr ⟨isDonor, isListener,
    AcceptedHandoff.slot_other_before mem run isDonor isListener slot⟩)

/-- A previously occupied slot keeps its index through the two writes. -/
theorem AcceptedHandoff.slot_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted) {i : Usize} {row : conn.Conn B E}
    (slot : SlotSome mem host i row) :
    SlotSome mem final i (if i = donor then closed else if i = listener then accepted else row) := by
  obtain ⟨count, readCount, bound, readRow⟩ := slot
  refine ⟨count, run.count.trans readCount, bound, ?_⟩
  by_cases isDonor : i = donor
  · subst i
    simpa only [↓reduceIte] using run.donor_read
  · by_cases isListener : i = listener
    · subst i
      simpa only [isDonor, ↓reduceIte] using run.listener_read
    · simpa only [isDonor, isListener, ↓reduceIte] using (run.unchanged i isDonor isListener).trans readRow

/-- The accepted listener still owns its original host record. -/
theorem AcceptedHandoff.listener_record_id
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted) :
    slotRecordId listener accepted = slotRecordId listener next := by
  simp only [slotRecordId, run.listener_generation]

/-- The record and log writes made by the donor close, listener receive and donor report. -/
structure HandoffSlotFrame (donorId listenerId : Nat) (cs after : Nat → List (Inc Msg))
    (l lf : List (CallsEv Msg)) (close receive report : Tagged Msg) where
  closeCalls : List (CallsEv Msg)
  receiveCalls : List (CallsEv Msg)
  closedRecords : Nat → List (Inc Msg)
  receivedRecords : Nat → List (Inc Msg)
  close_log : toHostLog closeCalls = toHostLog l ++ [.conn donorId close]
  receive_log : toHostLog receiveCalls = toHostLog closeCalls ++ [.conn listenerId receive]
  report_log : toHostLog lf = toHostLog receiveCalls ++ [.conn donorId report]
  close_records : ∀ n, n ≠ donorId → closedRecords n = cs n
  receive_records : ∀ n, n ≠ listenerId → receivedRecords n = closedRecords n
  report_records : ∀ n, n ≠ donorId → after n = receivedRecords n

theorem HandoffSlotFrame.log_append {donorId listenerId : Nat} {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame donorId listenerId cs after l lf close receive report) :
    toHostLog lf = toHostLog l ++ [.conn donorId close, .conn listenerId receive, .conn donorId report] := by
  rw [frame.report_log, frame.receive_log, frame.close_log, List.append_assoc, List.append_assoc]
  rfl

theorem HandoffSlotFrame.other_records {donorId listenerId : Nat} {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame donorId listenerId cs after l lf close receive report)
    {n : Nat} (notDonor : n ≠ donorId) (notListener : n ≠ listenerId) : after n = cs n :=
  (frame.report_records n notDonor).trans
    ((frame.receive_records n notListener).trans (frame.close_records n notDonor))

/-- An untouched slot reads the ordinary close frame at each record write. -/
theorem AcceptedHandoff.slot_wf_other
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    {i : Usize} {row : conn.Conn B E} (otherDonor : i ≠ donor) (otherListener : i ≠ listener)
    (slot : SlotSome mem final i row) :
    TcpLayerTopCloseFrame.SlotWf laws (config.places (slotRecordId i row)) deviceMtu after lf i row := by
  have notDonor : slotRecordId i row ≠ slotRecordId donor previous :=
    TcpLayerTopFrameHost.other_id_ne i row otherDonor
  have notListener : slotRecordId i row ≠ slotRecordId listener next :=
    TcpLayerTopFrameHost.other_id_ne i row otherListener
  have before := rows.slot_wf i row (AcceptedHandoff.slot_other_before mem run otherDonor otherListener slot)
  have afterClose := TcpLayerTopCloseHelpers.slotWf_other_slot (xs := [close]) otherDonor
    (fun _ _ => notDonor) frame.close_records frame.close_log notDonor before
  have afterReceive := TcpLayerTopCloseHelpers.slotWf_other_slot (xs := [receive]) otherListener
    (fun _ _ => notListener) frame.receive_records frame.receive_log notListener afterClose
  exact TcpLayerTopCloseHelpers.slotWf_other_slot (xs := [report]) otherDonor
    (fun _ _ => notDonor) frame.report_records frame.report_log notDonor afterReceive

/-- An unrelated active row still has its original incarnation and host reads. -/
theorem AcceptedHandoff.active_other_before
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    {close receive report : Tagged Msg}
    (frame : HandoffSlotFrame (slotRecordId donor previous) (slotRecordId listener next)
      cs after l lf close receive report)
    {i : Usize} {row : conn.Conn B E} {inc : Inc Msg} (otherDonor : i ≠ donor)
    (otherListener : i ≠ listener) (active : ActiveRowInc deviceMtu mem laws final after lf i row inc) :
    ActiveRowInc deviceMtu mem laws host cs l i row inc := by
  have notDonor : slotRecordId i row ≠ slotRecordId donor previous :=
    TcpLayerTopFrameHost.other_id_ne i row otherDonor
  have notListener : slotRecordId i row ≠ slotRecordId listener next :=
    TcpLayerTopFrameHost.other_id_ne i row otherListener
  obtain ⟨slot, live, latest, matched⟩ := active
  rw [frame.other_records notDonor notListener] at latest
  have beforeReport := TcpLayerTopCloseHelpers.rmi_other_slot_back (xs := [report])
    notDonor frame.report_log matched
  have beforeListener := TcpLayerTopCloseHelpers.rmi_other_slot_back (xs := [receive])
    notListener frame.receive_log beforeReport
  exact ⟨AcceptedHandoff.slot_other_before mem run otherDonor otherListener slot, live, latest,
    TcpLayerTopCloseHelpers.rmi_other_slot_back (xs := [close]) notDonor frame.close_log beforeListener⟩

/-- The former donor tuple moves to the listener slot, and all other live
tuples retain their original slots. -/
theorem AcceptedHandoff.unique_tcb
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (rows : RowsInv mem laws config key cookieKey deviceMtu host cs l)
    (donorSlot : SlotSome mem host donor previous)
    (donorTuple : HasFourTuple previous.state) (listenerEnds : accepted.ends = previous.ends)
    {i j : Usize} {first second : conn.Conn B E} (distinct : i ≠ j)
    (firstSlot : SlotSome mem final i first) (secondSlot : SlotSome mem final j second)
    (firstTuple : HasFourTuple first.state) (secondTuple : HasFourTuple second.state) :
    first.ends ≠ second.ends := by
  let source (at_ : Usize) := if at_ = listener then donor else at_
  have notDonor {at_ : Usize} {row : conn.Conn B E} (slot : SlotSome mem final at_ row)
      (tuple : HasFourTuple row.state) : at_ ≠ donor := by
    intro same
    subst at_
    obtain ⟨_, _, _, read⟩ := slot
    have sameRow := Option.some.inj (Result.ok_injective (read.symm.trans run.donor_read))
    subst row
    change HasFourTuple closed.incarnation.state at tuple
    rw [run.donor_closed] at tuple
    exact tuple
  have earlier {at_ : Usize} {row : conn.Conn B E} (slot : SlotSome mem final at_ row)
      (tuple : HasFourTuple row.state) :
      ∃ before, SlotSome mem host (source at_) before ∧ HasFourTuple before.state ∧
        before.ends = row.ends := by
    by_cases moved : at_ = listener
    · subst at_
      obtain ⟨_, _, _, read⟩ := slot
      have same := Option.some.inj (Result.ok_injective (read.symm.trans run.listener_read))
      subst row
      exact ⟨previous, by simpa only [source, ite_eq_left rfl] using donorSlot, donorTuple, listenerEnds.symm⟩
    · exact ⟨row, by simpa only [source, ite_eq_right moved] using
        AcceptedHandoff.slot_other_before mem run (notDonor slot tuple) moved slot, tuple, rfl⟩
  have sourceDistinct : source i ≠ source j := by
    intro same
    by_cases a : i = listener
    · by_cases b : j = listener
      · exact distinct (a.trans b.symm)
      · exact notDonor secondSlot secondTuple (by simpa [source, a, b] using same.symm)
    · by_cases b : j = listener
      · exact notDonor firstSlot firstTuple (by simpa [source, a, b] using same)
      · exact distinct (by simpa [source, a, b] using same)
  obtain ⟨firstBefore, firstRead, firstLive, firstEnds⟩ := earlier firstSlot firstTuple
  obtain ⟨secondBefore, secondRead, secondLive, secondEnds⟩ := earlier secondSlot secondTuple
  rw [← firstEnds, ← secondEnds]
  exact rows.unique_tcb (source i) (source j) firstBefore secondBefore sourceDistinct
    firstRead secondRead firstLive secondLive

/-- Retain the old records on untouched slots, the ordinary acceptance
records on the listener, and the existing closed records on the donor. -/
theorem AcceptedHandoff.records_after
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    (before : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws host cs)
    (otherRecords : ∀ n, n ≠ slotRecordId donor previous → n ≠ slotRecordId listener next →
      after n = cs n)
    (received : TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) accepted
      (after (slotRecordId listener next)))
    (donorEnds : RowEnd (bufLaw laws) closed (after (slotRecordId donor closed))) :
    TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws final after := by
  intro i row slot
  rcases AcceptedHandoff.slot_cases mem run slot with
    ⟨donorSlot, donorRow⟩ | ⟨listenerSlot, listenerRow⟩ | ⟨isDonor, isListener, oldSlot⟩
  · subst i
    subst row
    exact ⟨TcpLayerTopRowsInvPlus.LastRecords.of_closed run.donor_closed, donorEnds⟩
  · subst i
    subst row
    rw [AcceptedHandoff.listener_record_id mem run]
    exact ⟨received, .of_four (by change HasFourTuple accepted.incarnation.state; rw [run.listener_state]; trivial)⟩
  · rw [otherRecords _ (TcpLayerTopFrameHost.other_id_ne i row isDonor)
      (TcpLayerTopFrameHost.other_id_ne i row isListener)]
    exact before i row oldSlot

/-- The fresh two-event suffix supplies the inherited floor at its one
possible handoff index. The earlier indices keep their existing proof. -/
theorem AcceptedHandoff.floor_at_new_pair
    (run : AcceptedHandoff mem host final donor listener net bytes decoded seg ce clock
      previous next closed prepared accepted)
    {prior : Nat} {connection : Inc Msg}
    (receipt : HostHandoffAtOffset (toHostLog lf) after (slotRecordId listener accepted) prior connection)
    (boundary : receipt.index = (toHostLog l).length)
    (newClose : ∀ i n (tag : Tagged Msg) t, (toHostLog l).length ≤ i →
      (toHostLog lf)[i]? = some (.conn n tag) →
      tag.ev = .entry (.wire (.closed t .handOff)) → i = (toHostLog l).length)
    (donorFloor : LastBefore accepted.reopen.prev_max ((TcpProtoSpec.sndState receipt.previous.agreed
      (TcpProtoSpec.proj (TcpProtoSpec.entries receipt.previousLog))).nxt - 1))
    (i : Nat) (new : (toHostLog l).length ≤ i) :
    HandoffIsnFloorAt deviceMtu mem laws final after lf i := by
  intro donorName tag t j row inc received active close closes _ paired _ _
  have atBoundary : i = receipt.index :=
    (newClose i donorName tag t new close closes).trans boundary.symm
  subst i
  have sameDonor := (HostEv.conn.inj (Option.some.inj (receipt.atClose.symm.trans close))).1
  subst donorName
  have sameListener := (HostEv.conn.inj (Option.some.inj (paired.symm.trans receipt.atRecipient))).1
  have atListener : j = listener := by
    by_contra other
    exact TcpLayerTopFrameHost.other_id_ne j row other sameListener
  subst j
  obtain ⟨slot, _, _, _⟩ := active
  obtain ⟨_, _, _, read⟩ := slot
  have sameRow := Option.some.inj (Result.ok_injective (read.symm.trans run.listener_read))
  subst row
  exact ⟨receipt.previous, receipt.previousLog, receipt.previousCurrent,
    congrArg conn.ReopenState.from_tw run.listener_inherits, donorFloor⟩

end Rows

end TcpLayerTopCloseArriveReopen
