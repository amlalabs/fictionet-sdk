import StackProofs.Top.Glue.PollPublicTcpLoopbackFinThirdReleasedPoll

/-! # The poll that sends the server's FIN while nothing arrives

The server has closed and keeps its handle. No frame is on the loopback, so the poll only sends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The poll after the server's close, and its FIN. -/
structure LoopbackTcpServerFinPoll (ifc : ifaceOn! lm im) (ss : AppVecSockets)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) (window : U16) where
  ifcAfter : ifaceOn! lm im
  socketsAfter : AppVecSockets
  sent : LoopbackTcpRow
  frame : Slice U8
  datagram : FictionetSpec.Ip.Ipv4Datagram
  sequence : U32
  acknowledgment : U32
  poll : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[], none⟩ ss =
      ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf sent client extra
  entries : socketsAfter.tcp.entries = ss.tcp.entries
  tcpSet : socketsAfter.tcp.set = ss.tcp.set
  count : socketsAfter.tcp.count = ss.tcp.count
  turn : socketsAfter.tcp.host.turn = 1#usize
  clock : socketsAfter.tcp.host.clock = 0#u64
  cookie : socketsAfter.tcp.host.cookie_sent_at = ss.tcp.host.cookie_sent_at
  hostMicros : socketsAfter.tcp.host.micros = 0#u64
  mtu : socketsAfter.tcp.host.device_mtu = ss.tcp.host.device_mtu
  owed : socketsAfter.tcp.host.owed_len = 0#usize
  deferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  reports : socketsAfter.tcp.host.reports_owed = false
  pending : socketsAfter.tcp.pending = false
  room : socketsAfter.tcp.room_given = false
  now : ifcAfter.now = loopbackZeroInstant
  changed : ifcAfter.changed = false
  config : socketsAfter.config_gen = ifcAfter.stack.config_gen
  udp : socketsAfter.udp = ss.udp
  udpQuiet : socketsAfter.udp_quiet = true
  readback : LoopbackFinSentReadback (loopbackServerCloseRow server) sent
  sentOwes : sent.owes = false
  sentWake : 0#u64 < sent.incarnation.timers.wake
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
    (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow (loopbackServerCloseRow server) sequence acknowledgment window) [] [])

/-- Run the poll on the sockets that the close left. -/
theorem bare_ip_loopback_tcp_server_fin_poll (ifc : ifaceOn! lm im) (ss : AppVecSockets)
    (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) {window : U16} {unread : Usize}
    (ready : LoopbackReverseFinReady (loopbackServerCloseRow server) window unread)
    (fits : unread.val ≤ 8192) (small : 8192 - unread.val < window.val + 1460)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf (loopbackServerCloseRow server) client extra)
    (due : ss.tcp.due_at = 0#u64) (quietStack : BareIpLoopbackStackQuiet ifc.stack)
    (clock : ss.tcp.host.clock = 0#u64) (fine : ss.tcp.host.micros = 0#u64) (turn : ss.tcp.host.turn = 1#usize)
    (owed : ss.tcp.host.owed_len = 0#usize) (deferred : ss.tcp.host.deferred_mask = 0#u8)
    (reports : ss.tcp.host.reports_owed = false)
    (clientWake : 0#u64 < client.incarnation.timers.wake) (clientQuiet : client.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (retrans : server.incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < server.incarnation.timers.time_wait)
    (idleTimer : 0#u64 < server.incarnation.timers.idle) (rto : 0#u64 < rtoMs server)
    (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (noUdp : NoUdpSocket ss.udp) :
    Nonempty (LoopbackTcpServerFinPoll ifc ss server client extra window) := by
  let queued := loopbackServerCloseRow server
  obtain ⟨sent, sequence, acknowledgment, seqWire, ackWire, _, _, _, _, _, sentOwes, _, _, _, _, _, _, wakeFrom,
    readback, prepare, emit⟩ :=
    loopback_native_reverse_fin_host_with_readback ss.tcp.host queued client extra ready rows clock turn
      owed deferred clientWake clientQuiet spareQuiet fits small
  have wake : 0#u64 < sent.incarnation.timers.wake := wakeFrom retrans timeWait idleTimer rto
  let chosen := loopbackFinPreparedWindow ss.tcp.host queued 0#usize window
  let hostAfter : AppVecTcpHost := { chosen with
    rows := loopbackTcpRowsOf sent client extra
    turn := 1#usize
    reply_last := false
    prepared := .Nothing }
  have serverAt : hostAfter.rows.slice.val[(0#usize).val]? = some sent := by cases extra <;> rfl
  have clientAt : hostAfter.rows.slice.val[(1#usize).val]? = some client := by cases extra <;> rfl
  have quiet0 := loopback_tcp_row_prepare_quiet_at hostAfter sent 0#usize serverAt
    (loopback_restore_tcp_row hostAfter.rows 0#usize sent serverAt) clock wake sentOwes
  have quiet1 := loopback_tcp_row_prepare_quiet_at hostAfter client 1#usize clientAt
    (loopback_restore_tcp_row hostAfter.rows 1#usize client clientAt) clock clientWake clientQuiet
  have quiet2 : extra.isSome = true → Tcp.offer vecTcpMemory hostAfter 2#usize 0#u64 = ok (none, hostAfter) := by
    cases extra with
    | none => intro h; cases h
    | some spare =>
      intro _
      have at2 : hostAfter.rows.slice.val[(2#usize).val]? = some spare := rfl
      exact loopback_tcp_row_prepare_quiet_at hostAfter spare 2#usize at2
        (loopback_restore_tcp_row hostAfter.rows 2#usize spare at2) clock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have quietAfter := loopback_echo_prepare_after_ack hostAfter sent client extra false
    rfl owed deferred rfl rfl quiet0 quiet2 quiet1
  let pulled : AppVecSockets := { tableClocked ss 0#u64 with udp_quiet := true }
  let beforeFinish (due : U64) : AppVecSockets := { pulled with tcp := { pulled.tcp with
    host := hostAfter, now := 0#u64, due_at := due, input := false, touched := true } }
  let socketsAfter (due : U64) : AppVecSockets :=
    { beforeFinish due with
      tcp := { (beforeFinish due).tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have finish (due : U64) := finish_egress_poll_no_pending (beforeFinish due) rfl room pending noUdp.leaving
  have pull := bare_ip_loopback_pull_phase_quiet ifc (tableClocked ss 0#u64) quietStack reports udpErr noUdp
  have pull2 := bare_ip_loopback_pull_phase_quiet ifc pulled quietStack reports udpErr noUdp
  let bytes := TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf server.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackFinOutgoingWindow queued sequence acknowledgment window) [] [])
  obtain ⟨due, ip, frame, d, egress, quiet, length, encoded, ihl, total, tos, _, _, mf, off, _, proto,
    src, dst, _, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame ifc pulled socketsAfter chosen hostAfter
      loopbackHdr20IpSend 20#usize 40#usize bytes false
      quietStack due rfl rfl rfl rfl rfl rfl (by decide)
      (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
      prepare emit deferred reports quietAfter
      fun due => ⟨_, finish due⟩
  let after : ifaceOn! lm im :=
    { ifc with local_turns := 0#u8, stack := { ifc.stack with ip, turn := .Second, sent := true } }
  have poll := bare_ip_loopback_poll_synced ifc ifc ifc after ⟨[], none⟩ ⟨[], none⟩ ⟨[frame], none⟩
    ss pulled pulled pulled (socketsAfter due) false true .SocketStateChanged quietStack now unchanged synced fine
    pull (bare_ip_loopback_receive_empty ifc pulled) pull2 egress
  exact ⟨{
    ifcAfter := after, socketsAfter := socketsAfter due, sent, frame, datagram := d, sequence, acknowledgment
    poll, quiet, rows := rfl, entries := rfl, tcpSet := rfl, count := rfl, turn := rfl
    clock, cookie := rfl, hostMicros := fine, mtu := rfl, owed, deferred, reports, pending, room
    now, changed := unchanged, config := synced, udp := rfl, udpQuiet := rfl
    readback, sentOwes, sentWake := wake, seqWire, ackWire
    frameLength := length, ipv4 := encoded, ihl, total, tos, mf, offset := off, protocol := proto
    source := src, destination := dst, payload }⟩

#print axioms bare_ip_loopback_tcp_server_fin_poll

end StackGlue.Poll
