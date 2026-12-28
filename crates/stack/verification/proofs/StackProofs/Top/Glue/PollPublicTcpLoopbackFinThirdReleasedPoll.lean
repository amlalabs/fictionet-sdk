import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerRelease
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAnchor
import StackProofs.Lemmas.StandardMessages

/-! The third close poll transmits the already released server's FIN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l
private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The actual reverse FIN poll on the socket set returned by server release. -/
structure LoopbackTcpThirdReleasedPoll (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets)
    (packet : Slice U8) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) where
  ifcAfter : iface.InterfaceOf R0 MB0
  socketsAfter : AppVecSockets
  sent : LoopbackTcpRow
  frame : Slice U8
  datagram : FictionetSpec.Ip.Ipv4Datagram
  sequence : U32
  acknowledgment : U32
  poll : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[packet], none⟩ ss =
      ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf sent client extra
  entries : socketsAfter.tcp.entries = ss.tcp.entries
  tcpSet : socketsAfter.tcp.set = ss.tcp.set
  count : socketsAfter.tcp.count = ss.tcp.count
  turn : socketsAfter.tcp.host.turn = 1#usize
  clock : socketsAfter.tcp.host.clock = 0#u64
  tcpNow : socketsAfter.tcp.now = 0#u64
  cookie : socketsAfter.tcp.host.cookie_sent_at = ss.tcp.host.cookie_sent_at
  hostMicros : socketsAfter.tcp.host.micros = 0#u64
  mtu : socketsAfter.tcp.host.device_mtu = ss.tcp.host.device_mtu
  owed : socketsAfter.tcp.host.owed_len = 0#usize
  deferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  prepared : socketsAfter.tcp.host.prepared = .Nothing
  reports : socketsAfter.tcp.host.reports_owed = false
  pending : socketsAfter.tcp.pending = true
  room : socketsAfter.tcp.room_given = false
  now : ifcAfter.now = loopbackZeroInstant
  changed : ifcAfter.changed = false
  config : socketsAfter.config_gen = ifcAfter.stack.config_gen
  udp : socketsAfter.udp = ss.udp
  udpQuiet : socketsAfter.udp_quiet = true
  sentState : sent.incarnation.state = .LastAck
  sentFin : sent.incarnation.send.fin = .Sent server.incarnation.send.next
  sentNext : sent.incarnation.send.next.val = server.incarnation.send.next.val + 1
  sentMax : sent.incarnation.send.max = sent.incarnation.send.next
  sentUna : sent.incarnation.send.una = server.incarnation.send.una
  sentRecvNext : sent.incarnation.recv.next = server.incarnation.recv.next
  sentRecvEdge : sent.incarnation.recv.edge = server.incarnation.recv.edge
  sentOwes : sent.owes = false
  sentWake : 0#u64 < sent.incarnation.timers.wake
  sentGeneration : sent.generation = server.generation
  sentOwnership : sent.orphaned = server.orphaned
  seqWire : seq.wire server.incarnation.send.next = ok sequence
  ackWire : seq.wire server.incarnation.recv.next = ok acknowledgment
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
    (TcpSegmentRfc.netOf server.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow server sequence acknowledgment 8185#u16) [] [])

/-- Releasing the already queued server leaves every reverse FIN planner input
intact. The actual row represented by the premise has now become orphaned. -/
theorem loopback_reverse_fin_ready_after_release {server : LoopbackTcpRow}
    (ready : LoopbackReverseFinReady (loopbackServerCloseRow server)) :
    LoopbackReverseFinReady (loopbackServerReleasedRow server) :=
  ⟨ready.state, ready.queued, ready.empty, ready.drainedUna, ready.drainedMax, ready.sendOpen,
    ready.seqBound, ready.pastIss, ready.resend, ready.noPathRetry, ready.keepAlive, ready.reset, ready.idle,
    ready.coldClear, ready.planWarm, ready.shift, ready.edge, ready.recvCap, ready.recvLen,
    ready.mss, ready.stamps, ready.network, ready.checksum, ready.now, ready.wake, ready.owes⟩

/-- Consume the actual second ACK on the released socket set, emit the
queued server FIN and keep the live LastAck entry pending through finish. -/
theorem bare_ip_loopback_tcp_third_released_poll_with_readback
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (second : LoopbackTcpSecondClosePoll ifc ss packet receiver client extra)
    {handle : sockets.TcpHandle} {entry clientEntry : sockets.TcpEntry} {extraEntry : Option sockets.TcpEntry}
    (release : LoopbackTcpServerCloseRelease second.socketsAfter handle entry
      (loopbackPureAckSentRow receiver) client extra)
    (entries : release.released.tcp.entries.val =
      loopbackEntriesList (loopbackServerLeavingEntry entry) clientEntry extraEntry)
    (shape : extra.isSome = extraEntry.isSome)
    (clientEntryLive : clientEntry.state ≠ .Leaving)
    (spareEntryLive : ∀ e, extraEntry = some e → e.state ≠ .Leaving)
    (readyBeforeRelease : LoopbackReverseFinReady (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (receivedHost : AppVecTcpHost) (clientAfter : LoopbackTcpRow)
    (receive : iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked release.released 0#u64) =
      ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets release.released receivedHost))
    (planningHost : AppVecTcpHost)
    (prepareEq :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory receivedHost 0#u64 =
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory planningHost 0#u64)
    (rows : planningHost.rows =
      loopbackTcpRowsOf (loopbackServerReleasedRow (loopbackPureAckSentRow receiver)) clientAfter extra)
    (planningClock : planningHost.clock = 0#u64) (turn : planningHost.turn = 1#usize)
    (owed : planningHost.owed_len = 0#usize) (deferred : planningHost.deferred_mask = 0#u8)
    (reports : receivedHost.reports_owed = false) (planningReports : planningHost.reports_owed = false)
    (cookie : planningHost.cookie_sent_at = release.released.tcp.host.cookie_sent_at)
    (micros : planningHost.micros = 0#u64)
    (mtu : planningHost.device_mtu = release.released.tcp.host.device_mtu)
    (clientWake : 0#u64 < clientAfter.incarnation.timers.wake) (clientQuiet : clientAfter.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (retrans : receiver.incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < receiver.incarnation.timers.time_wait)
    (idleTimer : 0#u64 < receiver.incarnation.timers.idle)
    (rto : 0#u64 < rtoMs receiver)
    (udpErr : release.released.udp.udp.send_error = none) (udpCount : release.released.udp.count = 0#usize) :
    ∃ result : LoopbackTcpThirdReleasedPoll second.ifcAfter release.released second.frame
        (loopbackServerReleasedRow (loopbackPureAckSentRow receiver)) clientAfter extra,
      LoopbackFinSentReadback (loopbackServerReleasedRow (loopbackPureAckSentRow receiver)) result.sent := by
  let queued := loopbackServerReleasedRow (loopbackPureAckSentRow receiver)
  have ready := loopback_reverse_fin_ready_after_release readyBeforeRelease
  obtain ⟨sent, sequence, acknowledgment, seqWire, ackWire, sentState, sentNext, sentMax, sentUna, sentFin,
    sentOwes, recvNext, recvEdge, _, _, generation, ownership, wakeFrom, readback, prepare, emit⟩ :=
    loopback_native_reverse_fin_host_with_readback planningHost queued clientAfter extra ready rows planningClock turn
      owed deferred clientWake clientQuiet spareQuiet
  have wake : 0#u64 < sent.incarnation.timers.wake := wakeFrom retrans timeWait idleTimer rto
  let chosen := loopbackFinPreparedWindow planningHost queued 0#usize 8185#u16
  let hostAfter : AppVecTcpHost := { chosen with
    rows := loopbackTcpRowsOf sent clientAfter extra
    turn := 1#usize
    prepared := .Nothing }
  have serverAt : hostAfter.rows.slice.val[(0#usize).val]? = some sent := by cases extra <;> rfl
  have clientAt : hostAfter.rows.slice.val[(1#usize).val]? = some clientAfter := by cases extra <;> rfl
  have quiet0 := loopback_tcp_row_prepare_quiet_at hostAfter sent 0#usize serverAt
    (loopback_restore_tcp_row hostAfter.rows 0#usize sent serverAt) planningClock wake sentOwes
  have quiet1 := loopback_tcp_row_prepare_quiet_at hostAfter clientAfter 1#usize clientAt
    (loopback_restore_tcp_row hostAfter.rows 1#usize clientAfter clientAt) planningClock clientWake clientQuiet
  have quiet2 : extra.isSome = true → Tcp.offer vecTcpMemory hostAfter 2#usize 0#u64 = ok (none, hostAfter) := by
    cases extra with
    | none => intro h; cases h
    | some spare =>
      intro _
      have at2 : hostAfter.rows.slice.val[(2#usize).val]? = some spare := rfl
      exact loopback_tcp_row_prepare_quiet_at hostAfter spare 2#usize at2
        (loopback_restore_tcp_row hostAfter.rows 2#usize spare at2) planningClock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have quietAfter := loopback_echo_prepare_after_ack hostAfter sent clientAfter extra false
    rfl owed deferred rfl rfl quiet0 quiet2 quiet1
  let received := loopbackPeerFinReceivedSockets release.released receivedHost
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish : AppVecSockets := { pulled with tcp := { pulled.tcp with
    host := hostAfter, now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false, pending := true }
      arrived_changed := false }
  have rowCount : tcpRows.count beforeFinish.tcp.host.rows = ok (loopbackEntriesCount extraEntry) := by
    change tcpRows.count (loopbackTcpRowsOf sent clientAfter extra) = _
    rw [loopbackTcpRowsOf_count]
    cases extra <;> cases extraEntry <;> first | rfl | cases shape
  have settle : Tcp.settle vecTcpMemory beforeFinish.tcp.host 0#usize = ok (false, beforeFinish.tcp.host) :=
    tcp_settle_not_closed (loopbackTcpRowsOf_row0 sent clientAfter extra) (by rw [sentState]; intro closed; cases closed)
  have finish := finish_egress_poll_leaving_slot0_open beforeFinish (loopbackServerLeavingEntry entry)
    clientEntry extraEntry rfl release.room release.pending planningReports rfl rowCount entries rfl
    clientEntryLive spareEntryLive settle
  have called : beforeFinish.tcp.called = true := release.called
  rw [called, Bool.true_or] at finish
  have pull := bare_ip_loopback_pull_phase_quiet second.ifcAfter received second.quiet reports udpErr udpCount
  let bytes := TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf queued.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow queued sequence acknowledgment 8185#u16) [] [])
  obtain ⟨ip, frame, d, egress, quiet, length, encoded, ihl, total, tos, _, _, mf, off, _, proto,
    src, dst, _, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi second.ifcAfter pulled socketsAfter chosen hostAfter
      sent clientAfter extra loopbackHdr20IpSend 20#usize 40#usize bytes true _
      second.quiet rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      (prepareEq.trans prepare) emit rfl owed deferred planningReports quietAfter finish
  let after : iface.InterfaceOf R0 MB0 :=
    { second.ifcAfter with stack := { second.ifcAfter.stack with ip, turn := .Second } }
  have prePull : iface.InterfaceOf.pull_phase vecTcpSocketsMemory udpSockMem second.ifcAfter
      (tableClocked release.released 0#u64) =
      ok (true, second.ifcAfter, tableClocked release.released 0#u64) := by
    have hEq : { tableClocked release.released 0#u64 with udp_quiet := true } =
        tableClocked release.released 0#u64 :=
      (show ∀ s : AppVecSockets, s.udp_quiet = true → { s with udp_quiet := true } = s from
        fun s h => by cases s; dsimp only at h; subst h; rfl) (tableClocked release.released 0#u64) (release.udpQuiet.trans second.udpQuiet)
    have h := bare_ip_loopback_pull_phase_quiet second.ifcAfter (tableClocked release.released 0#u64) second.quiet
      (by rw [release.host]; exact second.reports) udpErr udpCount
    rwa [hEq] at h
  have poll := bare_ip_loopback_poll_synced second.ifcAfter second.ifcAfter second.ifcAfter after
    ⟨[second.frame], none⟩ ⟨[], none⟩ ⟨[frame], none⟩ release.released _ received pulled socketsAfter
    true true .SocketStateChanged second.quiet second.now second.changed
      (release.config.trans second.config) (by rw [release.host]; exact second.hostMicros) prePull receive pull egress
  exact ⟨{
    ifcAfter := after, socketsAfter, sent, frame, datagram := d, sequence, acknowledgment
    poll, quiet, rows := rfl, entries := rfl, tcpSet := rfl, count := rfl, turn := rfl
    clock := planningClock, tcpNow := rfl, cookie, hostMicros := micros, mtu, owed, deferred, prepared := rfl
    reports := planningReports, pending := rfl, room := release.room
    now := second.now, changed := second.changed, config := release.config.trans second.config, udp := rfl, udpQuiet := rfl
    sentState, sentFin, sentNext, sentMax, sentUna, sentRecvNext := recvNext, sentRecvEdge := recvEdge,
    sentOwes, sentWake := wake, sentGeneration := generation, sentOwnership := ownership, seqWire, ackWire,
    frameLength := length, ipv4 := encoded, ihl, total, tos, mf, offset := off, protocol := proto,
    source := src, destination := dst, payload }, readback⟩

theorem bare_ip_loopback_tcp_third_released_poll
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (second : LoopbackTcpSecondClosePoll ifc ss packet receiver client extra)
    {handle : sockets.TcpHandle} {entry clientEntry : sockets.TcpEntry} {extraEntry : Option sockets.TcpEntry}
    (release : LoopbackTcpServerCloseRelease second.socketsAfter handle entry
      (loopbackPureAckSentRow receiver) client extra)
    (entries : release.released.tcp.entries.val =
      loopbackEntriesList (loopbackServerLeavingEntry entry) clientEntry extraEntry)
    (shape : extra.isSome = extraEntry.isSome)
    (clientEntryLive : clientEntry.state ≠ .Leaving)
    (spareEntryLive : ∀ e, extraEntry = some e → e.state ≠ .Leaving)
    (readyBeforeRelease : LoopbackReverseFinReady (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (receivedHost : AppVecTcpHost) (clientAfter : LoopbackTcpRow)
    (receive : iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked release.released 0#u64) =
      ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets release.released receivedHost))
    (planningHost : AppVecTcpHost)
    (prepareEq :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory receivedHost 0#u64 =
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory planningHost 0#u64)
    (rows : planningHost.rows =
      loopbackTcpRowsOf (loopbackServerReleasedRow (loopbackPureAckSentRow receiver)) clientAfter extra)
    (planningClock : planningHost.clock = 0#u64) (turn : planningHost.turn = 1#usize)
    (owed : planningHost.owed_len = 0#usize) (deferred : planningHost.deferred_mask = 0#u8)
    (reports : receivedHost.reports_owed = false) (planningReports : planningHost.reports_owed = false)
    (cookie : planningHost.cookie_sent_at = release.released.tcp.host.cookie_sent_at)
    (micros : planningHost.micros = 0#u64)
    (mtu : planningHost.device_mtu = release.released.tcp.host.device_mtu)
    (clientWake : 0#u64 < clientAfter.incarnation.timers.wake) (clientQuiet : clientAfter.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (retrans : receiver.incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < receiver.incarnation.timers.time_wait)
    (idleTimer : 0#u64 < receiver.incarnation.timers.idle)
    (rto : 0#u64 < rtoMs receiver)
    (udpErr : release.released.udp.udp.send_error = none) (udpCount : release.released.udp.count = 0#usize) :
    Nonempty (LoopbackTcpThirdReleasedPoll second.ifcAfter release.released second.frame
      (loopbackServerReleasedRow (loopbackPureAckSentRow receiver)) clientAfter extra) := by
  obtain ⟨result, _⟩ := bare_ip_loopback_tcp_third_released_poll_with_readback second release entries shape
    clientEntryLive spareEntryLive readyBeforeRelease receivedHost clientAfter receive planningHost prepareEq
    rows planningClock turn owed deferred reports planningReports cookie micros mtu clientWake clientQuiet
    spareQuiet retrans timeWait idleTimer rto udpErr udpCount
  exact ⟨result⟩

#print axioms bare_ip_loopback_tcp_third_released_poll_with_readback
#print axioms loopback_reverse_fin_ready_after_release
#print axioms bare_ip_loopback_tcp_third_released_poll

end StackGlue.Poll
