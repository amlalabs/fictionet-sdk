import StackProofs.Top.Glue.PollPublicTcpLoopbackFinServerClose
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondReached
import StackProofs.Lemmas.StandardMessages

/-! # Actual public server FIN after the client's first FIN is acknowledged -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The actual accepted-server close and the poll carrying the reverse FIN. -/
structure LoopbackTcpThirdClosePoll (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets)
    (packet : Slice U8) (handle : sockets.TcpHandle) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) where
  closed : AppVecSockets
  ifcAfter : iface.InterfaceOf R0 MB0
  socketsAfter : AppVecSockets
  sent : LoopbackTcpRow
  frame : Slice U8
  datagram : FictionetSpec.Ip.Ipv4Datagram
  sequence : U32
  acknowledgment : U32
  close : sockets.tcp_calls.TcpSockets.close vecTcpSocketsMemory ss.tcp handle = ok (.Ok (), closed.tcp)
  poll : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[packet], none⟩ closed =
      ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf sent client extra
  entries : socketsAfter.tcp.entries = closed.tcp.entries
  count : socketsAfter.tcp.count = ss.tcp.count
  turn : socketsAfter.tcp.host.turn = 1#usize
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
    (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow (loopbackServerCloseRow server) sequence acknowledgment 8185#u16) [] [])

/-- Close the actual accepted server and consume the exact prior ACK during
the third public poll. The ingress receipt supplies the reached quiet client. -/
theorem bare_ip_loopback_tcp_third_close_poll_with_prepare
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (second : LoopbackTcpSecondClosePoll ifc ss packet receiver client extra)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (entryAt : second.socketsAfter.tcp.entries.val[0]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory second.socketsAfter.tcp handle = ok (.Ok 0#usize))
    (state : (loopbackPureAckSentRow receiver).incarnation.state = .CloseWait)
    (owned : (loopbackPureAckSentRow receiver).orphaned = false)
    (noFin : (loopbackPureAckSentRow receiver).incarnation.send.fin = .None)
    (noReports : (loopbackPureAckSentRow receiver).reports.pending = false)
    (ready : LoopbackReverseFinReady (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (clock : second.socketsAfter.tcp.host.clock = 0#u64) (tcpNow : second.socketsAfter.tcp.now = 0#u64)
    (receivedHost : AppVecTcpHost) (clientAfter : LoopbackTcpRow)
    (receive :
      let closed := loopbackServerCloseSockets second.socketsAfter (loopbackPureAckSentRow receiver) client extra entry
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked closed 0#u64) =
          ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets closed receivedHost))
    (planningHost : AppVecTcpHost)
    (prepareEq :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory receivedHost 0#u64 =
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare vecTcpMemory planningHost 0#u64)
    (rows : planningHost.rows =
      loopbackTcpRowsOf (loopbackServerCloseRow (loopbackPureAckSentRow receiver)) clientAfter extra)
    (planningClock : planningHost.clock = 0#u64) (turn : planningHost.turn = 1#usize)
    (owed : planningHost.owed_len = 0#usize) (deferred : planningHost.deferred_mask = 0#u8)
    (reports : receivedHost.reports_owed = false) (planningReports : planningHost.reports_owed = false)
    (clientWake : 0#u64 < clientAfter.incarnation.timers.wake) (clientQuiet : clientAfter.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (retrans : (loopbackPureAckSentRow receiver).incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.time_wait)
    (idleTimer : 0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.idle)
    (rto : 0#u64 < rtoMs (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (pending : second.socketsAfter.tcp.pending = false) (room : second.socketsAfter.tcp.room_given = false)
    (now : second.ifcAfter.now = loopbackZeroInstant) (unchanged : second.ifcAfter.changed = false)
    (synced : second.socketsAfter.config_gen = second.ifcAfter.stack.config_gen)
    (udpErr : second.socketsAfter.udp.udp.send_error = none) (udpCount : second.socketsAfter.udp.count = 0#usize) :
    Nonempty (LoopbackTcpThirdClosePoll second.ifcAfter second.socketsAfter second.frame
      handle (loopbackPureAckSentRow receiver) clientAfter extra) := by
  let server := loopbackPureAckSentRow receiver
  let closed := loopbackServerCloseSockets second.socketsAfter server client extra entry
  let queued := loopbackServerCloseRow server
  have close := loopback_native_server_close second.socketsAfter server client extra handle entry second.rows
    entryAt lookup state owned noFin ready.empty noReports clock tcpNow ready.now
  obtain ⟨sent, sequence, acknowledgment, seqWire, ackWire, sentState, sentNext, sentMax, sentUna, sentFin,
    sentOwes, recvNext, recvEdge, _, _, generation, ownership, wakeFrom, prepare, emit⟩ :=
    loopback_native_reverse_fin_host planningHost queued clientAfter extra ready rows planningClock turn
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
  let received := loopbackPeerFinReceivedSockets closed receivedHost
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish : AppVecSockets := { pulled with tcp := { pulled.tcp with
    host := hostAfter, now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have finish := finish_egress_poll_no_pending beforeFinish rfl room pending
  have pull := bare_ip_loopback_pull_phase_quiet second.ifcAfter received second.quiet reports udpErr udpCount
  let bytes := TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf server.incarnation.ends.network)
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
      (tableClocked closed 0#u64) = ok (true, second.ifcAfter, tableClocked closed 0#u64) := by
    simpa [closed, loopbackServerCloseSockets, second.udpQuiet] using
      bare_ip_loopback_pull_phase_quiet second.ifcAfter (tableClocked closed 0#u64) second.quiet second.reports udpErr udpCount
  have poll := bare_ip_loopback_poll_synced second.ifcAfter second.ifcAfter second.ifcAfter after
    ⟨[second.frame], none⟩ ⟨[], none⟩ ⟨[frame], none⟩ closed _ received pulled socketsAfter
    true true .SocketStateChanged second.quiet now unchanged synced second.hostMicros prePull receive pull egress
  exact ⟨{
    closed, ifcAfter := after, socketsAfter, sent, frame, datagram := d, sequence, acknowledgment,
    close, poll, quiet, rows := rfl, entries := rfl, count := rfl, turn := rfl,
    udpQuiet := rfl, sentState, sentFin, sentNext, sentMax, sentUna, sentRecvNext := recvNext, sentRecvEdge := recvEdge,
    sentOwes, sentWake := wake, sentGeneration := generation, sentOwnership := ownership, seqWire, ackWire,
    frameLength := length, ipv4 := encoded, ihl, total, tos, mf, offset := off, protocol := proto,
    source := src, destination := dst, payload }⟩

/-- Close the actual accepted server and consume the exact prior ACK during
the third public poll. The ingress receipt supplies the reached quiet client. -/
theorem bare_ip_loopback_tcp_third_close_poll
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {receiver client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (second : LoopbackTcpSecondClosePoll ifc ss packet receiver client extra)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (entryAt : second.socketsAfter.tcp.entries.val[0]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory second.socketsAfter.tcp handle = ok (.Ok 0#usize))
    (state : (loopbackPureAckSentRow receiver).incarnation.state = .CloseWait)
    (owned : (loopbackPureAckSentRow receiver).orphaned = false)
    (noFin : (loopbackPureAckSentRow receiver).incarnation.send.fin = .None)
    (noReports : (loopbackPureAckSentRow receiver).reports.pending = false)
    (ready : LoopbackReverseFinReady (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (clock : second.socketsAfter.tcp.host.clock = 0#u64) (tcpNow : second.socketsAfter.tcp.now = 0#u64)
    (receivedHost : AppVecTcpHost) (clientAfter : LoopbackTcpRow)
    (receive :
      let closed := loopbackServerCloseSockets second.socketsAfter (loopbackPureAckSentRow receiver) client extra entry
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        second.ifcAfter loopbackZeroInstant ⟨[second.frame], none⟩ (tableClocked closed 0#u64) =
          ok (true, second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets closed receivedHost))
    (rows : receivedHost.rows =
      loopbackTcpRowsOf (loopbackServerCloseRow (loopbackPureAckSentRow receiver)) clientAfter extra)
    (receiveClock : receivedHost.clock = 0#u64) (turn : receivedHost.turn = 1#usize)
    (owed : receivedHost.owed_len = 0#usize) (deferred : receivedHost.deferred_mask = 0#u8)
    (reports : receivedHost.reports_owed = false)
    (clientWake : 0#u64 < clientAfter.incarnation.timers.wake) (clientQuiet : clientAfter.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (retrans : (loopbackPureAckSentRow receiver).incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.time_wait)
    (idleTimer : 0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.idle)
    (rto : 0#u64 < rtoMs (loopbackServerCloseRow (loopbackPureAckSentRow receiver)))
    (pending : second.socketsAfter.tcp.pending = false) (room : second.socketsAfter.tcp.room_given = false)
    (now : second.ifcAfter.now = loopbackZeroInstant) (unchanged : second.ifcAfter.changed = false)
    (synced : second.socketsAfter.config_gen = second.ifcAfter.stack.config_gen)
    (udpErr : second.socketsAfter.udp.udp.send_error = none) (udpCount : second.socketsAfter.udp.count = 0#usize) :
    Nonempty (LoopbackTcpThirdClosePoll second.ifcAfter second.socketsAfter second.frame
      handle (loopbackPureAckSentRow receiver) clientAfter extra) := by
  exact bare_ip_loopback_tcp_third_close_poll_with_prepare second handle entry entryAt lookup state owned
    noFin noReports ready clock tcpNow receivedHost clientAfter receive receivedHost rfl rows receiveClock turn owed
    deferred reports reports clientWake clientQuiet spareQuiet retrans timeWait idleTimer rto pending room now unchanged
    synced udpErr udpCount

#print axioms bare_ip_loopback_tcp_third_close_poll_with_prepare
#print axioms bare_ip_loopback_tcp_third_close_poll

end StackGlue.Poll
