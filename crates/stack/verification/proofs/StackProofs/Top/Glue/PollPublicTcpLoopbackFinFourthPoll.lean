import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseIngress
import TcpLayer.Effect.Tcp.Settle
import StackProofs.Lemmas.StandardMessages

/-! # Actual fourth close poll and the TimeWait client's final ACK -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The native TimeWait lane responds to the reverse FIN with a pure ACK. -/
theorem loopback_native_time_wait_ack_plan (row : LoopbackTcpRow)
    (state : row.incarnation.state = .TimeWait) (ackOwed : row.incarnation.ack_owed = true) :
    output.Conn.plan bRef bMut eRef eMut row = ok (.Segment (ackPlan row)) := by
  have ack : output.Conn.plan_ack bRef bMut eRef eMut row = ok (some (ackPlan row)) :=
    (TcpEffect.plan_ack_effect bRef bMut eRef eMut row _).2
      (.owed ackOwed (by simp [state, TcpEffect.BeforeSync]))
  exact (TcpEffect.plan_effect bRef bMut eRef eMut row _).2 (.ack (Or.inr (Or.inr state)) ack rfl)

/-- Exact socket-entry facts for a server awaiting its final acknowledgment. -/
structure LoopbackFinStillLeaving (ss : AppVecSockets) (extra : Option LoopbackTcpRow) where
  serverEntry : sockets.TcpEntry
  clientEntry : sockets.TcpEntry
  spareEntry : Option sockets.TcpEntry
  shape : spareEntry.isSome = extra.isSome
  entries : ss.tcp.entries.val = loopbackEntriesList serverEntry clientEntry spareEntry
  serverLeaving : serverEntry.state = .Leaving
  clientNamed : clientEntry.state ≠ .Leaving
  spareNamed : ∀ entry, spareEntry = some entry → entry.state ≠ .Leaving

/-- The fourth poll either has nothing to sweep, or the native released
LastAck server remains pending while its FIN is still outstanding. -/
private theorem finish_time_wait_ack (ss : AppVecSockets) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (state : server.incarnation.state = .LastAck)
    (touched : ss.tcp.touched = true) (room : ss.tcp.room_given = false)
    (noReports : ss.tcp.host.reports_owed = false) (now : ss.tcp.now = 0#u64)
    (pending : ss.tcp.pending = false ∨ Nonempty (LoopbackFinStillLeaving ss extra)) :
    sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ss =
      ok (ss.arrived_changed || (ss.tcp.called || ss.tcp.reported),
        { ss with
          tcp := { ss.tcp with touched := false, called := false, reported := false }
          arrived_changed := false }) := by
  rcases pending with clear | hasLeaving
  · exact finish_egress_poll_no_pending ss touched room clear
  obtain ⟨leaving⟩ := hasLeaving
  cases on : ss.tcp.pending
  · exact finish_egress_poll_no_pending ss touched room on
  have tableCount : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count ss.tcp.host.rows =
      ok (loopbackEntriesCount leaving.spareEntry) := by
    rw [rows, loopbackTcpRowsOf_count]
    have shape := leaving.shape
    cases spare : leaving.spareEntry <;> cases extra <;> simp [spare, loopbackEntriesCount] at shape ⊢
  have serverAt : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ss.tcp.host.rows
      0#usize = ok (some server) := by rw [rows]; exact loopbackTcpRowsOf_row0 _ _ _
  have settle : Tcp.settle vecTcpMemory ss.tcp.host 0#usize = ok (false, ss.tcp.host) := by
    rw [TcpEffect.Tcp.settle_eq, serverAt, Std.bind_ok]
    simp only [state, Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_or, ↓reduceIte]
  have run := finish_egress_poll_leaving_slot0_open ss leaving.serverEntry leaving.clientEntry
    leaving.spareEntry touched room on noReports now tableCount leaving.entries leaving.serverLeaving
    leaving.clientNamed leaving.spareNamed settle
  rw [← on] at run
  exact run

/-- The actual fourth public poll emits the final 40-byte ACK from TimeWait.
The server remains LastAck in its original slot and its entry is unchanged. -/
structure LoopbackTcpFourthClosePoll (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (pkt : Slice U8)
    (server receiver : LoopbackTcpRow) (extra : Option LoopbackTcpRow) where
  ifcAfter : iface.InterfaceOf R0 MB0
  socketsAfter : AppVecSockets
  frame : Slice U8
  datagram : FictionetSpec.Ip.Ipv4Datagram
  sequence : U32
  acknowledgment : U32
  poll : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[pkt], none⟩ ss =
      ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf server (loopbackPureAckSentRow receiver) extra
  hostTurn : socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra
  entries : socketsAfter.tcp.entries = ss.tcp.entries
  count : socketsAfter.tcp.count = ss.tcp.count
  pending : socketsAfter.tcp.pending = ss.tcp.pending
  tcpSet : socketsAfter.tcp.set = ss.tcp.set
  room : socketsAfter.tcp.room_given = false
  now : ifcAfter.now = loopbackZeroInstant
  changed : ifcAfter.changed = false
  config : socketsAfter.config_gen = ifcAfter.stack.config_gen
  hostClock : socketsAfter.tcp.host.clock = 0#u64
  hostMicros : socketsAfter.tcp.host.micros = 0#u64
  cookie : socketsAfter.tcp.host.cookie_sent_at = ss.tcp.host.cookie_sent_at
  mtu : socketsAfter.tcp.host.device_mtu = ss.tcp.host.device_mtu
  owed : socketsAfter.tcp.host.owed_len = 0#usize
  deferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  prepared : socketsAfter.tcp.host.prepared = .Nothing
  reports : socketsAfter.tcp.host.reports_owed = false
  udp : socketsAfter.udp = ss.udp
  udpQuiet : socketsAfter.udp_quiet = true
  seqWire : seq.wire receiver.incarnation.send.max = ok sequence
  ackWire : seq.wire receiver.incarnation.recv.next = ok acknowledgment
  frameLength : frame.length = 40
  ipv4 : FictionetSpec.Ip.Ipv4Encodes datagram (wireBytes frame.val)
  ihl : datagram.header.ihl.toNat = 5
  total : datagram.header.totalLength.toNat = 40
  tos : datagram.header.tos.toNat = 0
  mf : datagram.header.mf = false
  offset : datagram.header.fragmentOffset.toNat = 0
  protocol : datagram.header.protocol.toNat = 6
  source : datagram.header.src.toNat = bareIpLoopbackCidr.address.val
  destination : datagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  payload : datagram.payload = TcpProtoSpec.WireRoundTrip.encode
    (TcpSegmentRfc.netOf receiver.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing receiver sequence acknowledgment 8185#u16) [] [])

/-- Complete the actual fourth close poll after the reverse FIN's exact
native ingress certificate. Pending released-server entries are swept
without settling the still-open LastAck server. -/
theorem bare_ip_loopback_tcp_fourth_close_poll_of_sockets
    (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (packet : Slice U8)
    (sentServer client : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (quietBefore : BareIpLoopbackStackQuiet ifc.stack)
    (turnBefore : ss.tcp.host.turn = 1#usize)
    (serverState : sentServer.incarnation.state = .LastAck)
    (serverWake : 0#u64 < sentServer.incarnation.timers.wake)
    (serverOwes : sentServer.owes = false)
    (receiver : LoopbackTcpRow) (state : receiver.incarnation.state = .TimeWait)
    (ackOwed : receiver.incarnation.ack_owed = true)
    (fields : LoopbackFinAckNativeFields receiver)
    (receive : iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[packet], none⟩ (tableClocked ss 0#u64) =
      ok (true, ifc, ⟨[], none⟩, loopbackPeerFinReceivedSockets ss
        (loopbackReverseFinHost ss.tcp.host sentServer client receiver extra)))
    (clock : client.now = 0#u64) (fine : ss.tcp.host.micros = 0#u64)
    (owed : ss.tcp.host.owed_len = 0#usize)
    (deferred : ss.tcp.host.deferred_mask = 0#u8)
    (reportsBefore : ss.tcp.host.reports_owed = false)
    (clientReports : client.reports.pending = false) (receivedReports : receiver.reports.pending = false)
    (room : ss.tcp.room_given = false)
    (pending : ss.tcp.pending = false ∨ Nonempty (LoopbackFinStillLeaving ss extra))
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (udpQuiet : ss.udp_quiet = true)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpFourthClosePoll ifc ss packet sentServer receiver extra) := by
  let hostRx := loopbackReverseFinHost ss.tcp.host sentServer client receiver extra
  let chosen := loopbackPeerFinAckPrepared hostRx receiver 1#usize
  have row1 : hostRx.rows.slice.val[(1#usize).val]? = some receiver := by cases extra <;> rfl
  have choose (selected : Tcp.offer vecTcpMemory hostRx 1#usize 0#u64 = ok (some 20#usize, chosen)) :
      Tcp.choose_len vecTcpMemory hostRx 0#u64 = ok (some 20#usize, chosen) := by
    apply loopback_echo_choose_ack hostRx chosen sentServer receiver extra true rfl owed deferred turnBefore
    · intro hasSpare
      cases extra with
      | none => cases hasSpare
      | some spare =>
        have at2 : hostRx.rows.slice.val[(2#usize).val]? = some spare := rfl
        exact loopback_tcp_row_prepare_quiet_at hostRx spare 2#usize at2
          (loopback_restore_tcp_row hostRx.rows 2#usize spare at2) clock
          (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
    · exact selected
  have syn : user.Conn.syn_unsent bRef bMut eRef eMut receiver = ok false := by
    unfold user.Conn.syn_unsent
    rw [state]
    cases receiver.incarnation.isn <;> simp
  obtain ⟨sequence, acknowledgment, seqWire, ackWire, prepare, emitRaw⟩ :=
    loopback_fin_ack_host_with_plan hostRx receiver 1#usize 2#usize fields syn
      (loopback_native_time_wait_ack_plan receiver state ackOwed) clock row1
      (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl) choose
  let sent := loopbackPureAckSentRow receiver
  let hostAfter : AppVecTcpHost := { chosen with
    rows := loopbackTcpRowsOf sentServer sent extra
    turn := loopbackEchoClientTurn extra
    prepared := .Nothing }
  let bytes := TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf receiver.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackEchoAckOutgoing receiver sequence acknowledgment 8185#u16) [] [])
  have emit (out : Slice U8) (len : out.length = 20) : ∃ out',
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        vecTcpMemory chosen 0#u64 out = ok (hostAfter, out') ∧
        out'.length = 20 ∧ TcpSegmentRfc.tb out'.val = bytes := by
    obtain ⟨out', run, length, raw⟩ := emitRaw out len
    refine ⟨out', ?_, length, raw⟩
    dsimp only at run
    cases extra <;> exact run
  have after0 : hostAfter.rows.slice.val[(0#usize).val]? = some sentServer := by cases extra <;> rfl
  have after1 : hostAfter.rows.slice.val[(1#usize).val]? = some sent := by cases extra <;> rfl
  have quiet0 := loopback_tcp_row_prepare_quiet_at hostAfter sentServer 0#usize after0
    (loopback_restore_tcp_row hostAfter.rows 0#usize sentServer after0) clock serverWake serverOwes
  have quiet1 := loopback_tcp_row_prepare_quiet_at hostAfter sent 1#usize after1
    (loopback_restore_tcp_row hostAfter.rows 1#usize sent after1) clock fields.wake rfl
  have afterSpare : extra.isSome = true → Tcp.offer vecTcpMemory hostAfter 2#usize 0#u64 = ok (none, hostAfter) := by
    cases extra with
    | none => intro impossible; cases impossible
    | some spare =>
      intro _
      have at2 : hostAfter.rows.slice.val[(2#usize).val]? = some spare := rfl
      exact loopback_tcp_row_prepare_quiet_at hostAfter spare 2#usize at2
        (loopback_restore_tcp_row hostAfter.rows 2#usize spare at2) clock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have quiet := loopback_echo_prepare_after_ack hostAfter sentServer sent extra true rfl
    owed deferred rfl rfl quiet0 afterSpare quiet1
  let received := loopbackPeerFinReceivedSockets ss hostRx
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish : AppVecSockets := { pulled with tcp := { pulled.tcp with
    host := hostAfter, now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have reports : hostRx.reports_owed = false := by
    unfold hostRx loopbackReverseFinHost
    rw [reportsBefore, clientReports, receivedReports]
    rfl
  have pulling := bare_ip_loopback_pull_phase_quiet ifc received quietBefore reports udpErr udpCount
  have finishFields : beforeFinish.tcp.pending = false ∨ Nonempty (LoopbackFinStillLeaving beforeFinish extra) := by
    rcases pending with clear | hasLeaving
    · exact Or.inl clear
    · obtain ⟨leaving⟩ := hasLeaving
      exact Or.inr ⟨⟨leaving.serverEntry, leaving.clientEntry, leaving.spareEntry, leaving.shape,
        leaving.entries, leaving.serverLeaving, leaving.clientNamed, leaving.spareNamed⟩⟩
  have finish := finish_time_wait_ack beforeFinish sentServer sent extra rfl serverState
    rfl room reports rfl finishFields
  obtain ⟨ip, frame, d, egress, afterQuiet, frameLen, encoding, ihl, total, tos, _, _, mf, off, _, proto,
    source, dest, _, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi ifc pulled socketsAfter chosen hostAfter
      sentServer sent extra loopbackHdr20IpSend 20#usize 40#usize bytes true _
      quietBefore rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      prepare emit rfl owed deferred reports quiet finish
  let ifcAfter : iface.InterfaceOf R0 MB0 := { ifc with stack := { ifc.stack with ip, turn := .Second } }
  have prePull : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem ifc
      (tableClocked ss 0#u64) =
      ok (true, ifc, tableClocked ss 0#u64) := by
    have hEq : { tableClocked ss 0#u64 with udp_quiet := true } =
        tableClocked ss 0#u64 :=
      (show ∀ s : AppVecSockets, s.udp_quiet = true → { s with udp_quiet := true } = s from
        fun s h => by cases s; dsimp only at h; subst h; rfl) (tableClocked ss 0#u64) udpQuiet
    have h := bare_ip_loopback_pull_phase_quiet ifc (tableClocked ss 0#u64) quietBefore reportsBefore udpErr udpCount
    rwa [hEq] at h
  have poll := bare_ip_loopback_poll_synced ifc ifc ifc ifcAfter
    ⟨[packet], none⟩ ⟨[], none⟩ ⟨[frame], none⟩ ss _ received pulled socketsAfter
    true true .SocketStateChanged quietBefore now unchanged synced fine prePull receive pulling egress
  exact ⟨{
    ifcAfter, socketsAfter, frame, datagram := d, sequence, acknowledgment, poll, quiet := afterQuiet
    rows := rfl, hostTurn := rfl, entries := rfl, count := rfl, pending := rfl
    tcpSet := rfl, room, now, changed := unchanged, config := synced
    hostClock := clock, hostMicros := fine, cookie := rfl, mtu := rfl, owed, deferred, prepared := rfl, reports,
        udp := rfl, udpQuiet := rfl
    seqWire, ackWire
    frameLength := frameLen, ipv4 := encoding, ihl, total, tos, mf, offset := off, protocol := proto
    source, destination := dest, payload }⟩

/-- Complete the actual fourth close poll after the reverse FIN's exact
native ingress certificate. Pending released-server entries are swept
without settling the still-open LastAck server. -/
theorem bare_ip_loopback_tcp_fourth_close_poll
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {handle : sockets.TcpHandle} {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (third : LoopbackTcpThirdClosePoll ifc ss packet handle server client extra)
    (receiver : LoopbackTcpRow) (state : receiver.incarnation.state = .TimeWait)
    (ackOwed : receiver.incarnation.ack_owed = true)
    (fields : LoopbackFinAckNativeFields receiver)
    (receive : iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem third.ifcAfter loopbackZeroInstant ⟨[third.frame], none⟩ (tableClocked third.socketsAfter 0#u64) =
      ok (true, third.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets third.socketsAfter
        (loopbackReverseFinHost third.socketsAfter.tcp.host third.sent client receiver extra)))
    (clock : client.now = 0#u64) (fine : third.socketsAfter.tcp.host.micros = 0#u64)
    (owed : third.socketsAfter.tcp.host.owed_len = 0#usize)
    (deferred : third.socketsAfter.tcp.host.deferred_mask = 0#u8)
    (reportsBefore : third.socketsAfter.tcp.host.reports_owed = false)
    (clientReports : client.reports.pending = false) (receivedReports : receiver.reports.pending = false)
    (room : third.socketsAfter.tcp.room_given = false)
    (pending : third.socketsAfter.tcp.pending = false ∨ Nonempty (LoopbackFinStillLeaving third.socketsAfter extra))
    (now : third.ifcAfter.now = loopbackZeroInstant) (unchanged : third.ifcAfter.changed = false)
    (synced : third.socketsAfter.config_gen = third.ifcAfter.stack.config_gen)
    (udpErr : third.socketsAfter.udp.udp.send_error = none) (udpCount : third.socketsAfter.udp.count = 0#usize)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpFourthClosePoll third.ifcAfter third.socketsAfter third.frame third.sent receiver extra) := by
  exact bare_ip_loopback_tcp_fourth_close_poll_of_sockets third.ifcAfter third.socketsAfter third.frame
    third.sent client extra third.quiet third.turn third.sentState third.sentWake third.sentOwes receiver state
    ackOwed fields receive clock fine owed deferred reportsBefore clientReports receivedReports room pending
    now unchanged synced udpErr udpCount third.udpQuiet spareQuiet

#print axioms loopback_native_time_wait_ack_plan
#print axioms bare_ip_loopback_tcp_fourth_close_poll_of_sockets
#print axioms bare_ip_loopback_tcp_fourth_close_poll

end StackGlue.Poll
