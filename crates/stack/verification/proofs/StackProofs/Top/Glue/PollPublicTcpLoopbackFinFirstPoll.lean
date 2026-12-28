import StackProofs.Top.Glue.PollPublicTcpLoopbackFinClientClose
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFifthPoll
import StackProofs.Lemmas.StandardMessages

/-! # First graceful-close poll from the actual drained echo state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Readback from the first real graceful-close poll. -/
structure LoopbackTcpFirstClosePoll (ifc : iface.InterfaceOf R0 MB0)
    (ss : AppVecSockets) (handle : sockets.TcpHandle) (server client : LoopbackTcpRow)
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
  closedSockets : closed = { ss with tcp := closed.tcp }
  poll : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[], none⟩ closed =
      ok (.SocketStateChanged, ifcAfter, ⟨[frame], none⟩, socketsAfter)
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf server sent extra
  entries : socketsAfter.tcp.entries = closed.tcp.entries
  clientEntry : sockets.TcpEntry
  clientEntryAt : ss.tcp.entries.val[1]? = some clientEntry
  clientEntryAfter : socketsAfter.tcp.entries.val[1]? = some { clientEntry with room := 0#usize }
  entriesWriteback : socketsAfter.tcp.entries =
    alloc.vec.Vec.mk (ss.tcp.entries.slice.set_opt 1#usize (some { clientEntry with room := 0#usize }))
  otherEntry : ∀ slot : Usize, slot ≠ 1#usize →
    socketsAfter.tcp.entries.val[slot.val]? = ss.tcp.entries.val[slot.val]?
  tcpSet : socketsAfter.tcp.set = ss.tcp.set
  count : socketsAfter.tcp.count = ss.tcp.count
  pending : socketsAfter.tcp.pending = false
  room : socketsAfter.tcp.room_given = false
  quiet : BareIpLoopbackStackQuiet ifcAfter.stack
  prepared : socketsAfter.tcp.host.prepared = .Nothing
  owed : socketsAfter.tcp.host.owed_len = 0#usize
  deferred : socketsAfter.tcp.host.deferred_mask = 0#u8
  mtu : socketsAfter.tcp.host.device_mtu = ss.tcp.host.device_mtu
  clock : socketsAfter.tcp.host.clock = 0#u64
  cookie : socketsAfter.tcp.host.cookie_sent_at = ss.tcp.host.cookie_sent_at
  hostMicros : socketsAfter.tcp.host.micros = 0#u64
  turn : socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra
  reports : socketsAfter.tcp.host.reports_owed = false
  now : ifcAfter.now = loopbackZeroInstant
  changed : ifcAfter.changed = false
  config : socketsAfter.config_gen = ifcAfter.stack.config_gen
  udp : socketsAfter.udp = ss.udp
  udpQuiet : socketsAfter.udp_quiet = true
  sentFin : sent.incarnation.send.fin = .Sent client.incarnation.send.next
  sentReadback : LoopbackFinSentReadback (loopbackClientCloseRow client) sent
  sentOwes : sent.owes = false
  sentWake : 0#u64 < sent.incarnation.timers.wake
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
    (TcpSegmentRfc.netOf client.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackFinOutgoing client sequence acknowledgment) [] [])
  sequenceWire : seq.wire client.incarnation.send.next = ok sequence
  acknowledgmentWire : seq.wire client.incarnation.recv.next = ok acknowledgment

/-- The client's close and the poll that sends its FIN, alone, from any settled sockets. Of the
server's row it asks only that it has nothing to send. The scan may begin at either turn. -/
theorem bare_ip_loopback_tcp_client_close_poll
    {ifc : iface.InterfaceOf R0 MB0} (ss : AppVecSockets)
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (stackQuiet : BareIpLoopbackStackQuiet ifc.stack)
    (rows : ss.tcp.host.rows = loopbackTcpRowsOf server client extra)
    (noRoom : ss.tcp.room_given = false)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (entryAt : ss.tcp.entries.val[1]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp handle = ok (.Ok 1#usize))
    (established : client.incarnation.state = .Established) (owned : client.orphaned = false)
    (noFin : client.incarnation.send.fin = .None) (noReports : client.reports.pending = false)
    (ready : LoopbackFinOperativeReady (loopbackClientCloseRow client))
    (clock : ss.tcp.host.clock = 0#u64) (fine : ss.tcp.host.micros = 0#u64)
    (tcpNow : ss.tcp.now = 0#u64)
    (turn : ss.tcp.host.turn = loopbackEchoClientTurn extra ∨ ss.tcp.host.turn = 1#usize)
    (owed : ss.tcp.host.owed_len = 0#usize)
    (deferred : ss.tcp.host.deferred_mask = 0#u8)
    (reports : ss.tcp.host.reports_owed = false)
    (retrans : client.incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < client.incarnation.timers.time_wait) (idleTimer : 0#u64 < client.incarnation.timers.idle)
    (rto : 0#u64 < rtoMs client)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (pending : ss.tcp.pending = false)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize) :
    Nonempty (LoopbackTcpFirstClosePoll ifc ss handle server client extra) := by
  let closed := loopbackClientCloseSockets ss server client extra entry
  let queued := loopbackClientCloseRow client
  have close := loopback_native_client_close ss server client extra handle entry rows entryAt lookup
    established owned noFin ready.idle ready.sendEmpty noReports clock tcpNow ready.now
  have choice (selected : Tcp.offer vecTcpMemory closed.tcp.host 1#usize 0#u64 =
        ok (some 20#usize, loopbackFinPrepared closed.tcp.host queued 1#usize)) :
      Tcp.choose_len vecTcpMemory closed.tcp.host 0#u64 =
        ok (some 20#usize, loopbackFinPrepared closed.tcp.host queued 1#usize) := by
    have serverAt : closed.tcp.host.rows.slice.val[(0#usize).val]? = some server := by cases extra <;> rfl
    have quiet0 := loopback_tcp_row_prepare_quiet_at closed.tcp.host server 0#usize serverAt
      (loopback_restore_tcp_row closed.tcp.host.rows 0#usize server serverAt) clock serverWake serverQuiet
    have quiet2 : extra.isSome = true →
        Tcp.offer vecTcpMemory closed.tcp.host 2#usize 0#u64 = ok (none, closed.tcp.host) := by
      cases extra with
      | none => intro h; cases h
      | some spare =>
        intro _
        have at2 : closed.tcp.host.rows.slice.val[(2#usize).val]? = some spare := rfl
        exact loopback_tcp_row_prepare_quiet_at closed.tcp.host spare 2#usize at2
          (loopback_restore_tcp_row closed.tcp.host.rows 2#usize spare at2) clock
          (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
    rcases turn with turn | turn
    · exact loopback_echo_choose_client closed.tcp.host _ server queued extra rfl owed deferred turn
        quiet0 quiet2 20#usize selected
    · exact loopback_echo_choose_ack closed.tcp.host _ server queued extra true rfl owed deferred turn
        quiet2 selected
  obtain ⟨sent, sequence, acknowledgment, sequenceWire, acknowledgmentWire, fin, sentOwes,
    sentReadback, wakeAfter, prepare, emit⟩ := loopback_native_client_fin_host_of_choice closed.tcp.host server queued
      extra ready rfl clock choice
  have wake : 0#u64 < sent.incarnation.timers.wake := wakeAfter retrans timeWait idleTimer rto
  let chosen := loopbackFinPrepared closed.tcp.host queued 1#usize
  let hostAfter : AppVecTcpHost := { chosen with
    rows := loopbackTcpRowsOf server sent extra
    turn := loopbackEchoClientTurn extra
    prepared := .Nothing }
  have serverAt : hostAfter.rows.slice.val[(0#usize).val]? = some server := by
    cases extra <;> rfl
  have clientAt : hostAfter.rows.slice.val[(1#usize).val]? = some sent := by
    cases extra <;> rfl
  have quiet0 := loopback_tcp_row_prepare_quiet_at hostAfter server 0#usize serverAt
    (loopback_restore_tcp_row hostAfter.rows 0#usize server serverAt) clock serverWake serverQuiet
  have quiet1 := loopback_tcp_row_prepare_quiet_at hostAfter sent 1#usize clientAt
    (loopback_restore_tcp_row hostAfter.rows 1#usize sent clientAt) clock wake sentOwes
  have quiet2 : extra.isSome = true → Tcp.offer vecTcpMemory hostAfter 2#usize 0#u64 = ok (none, hostAfter) := by
    cases extra with
    | none => intro h; cases h
    | some spare =>
      intro _
      have at2 : hostAfter.rows.slice.val[(2#usize).val]? = some spare := rfl
      exact loopback_tcp_row_prepare_quiet_at hostAfter spare 2#usize at2
        (loopback_restore_tcp_row hostAfter.rows 2#usize spare at2) clock
        (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
  have quietAfter := loopback_echo_prepare_after_client hostAfter server sent extra
    rfl owed deferred rfl rfl quiet0 quiet2 quiet1
  let pulled : AppVecSockets := { tableClocked closed 0#u64 with udp_quiet := true }
  let beforeFinish : AppVecSockets := { pulled with tcp := { pulled.tcp with
    host := hostAfter, now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have room : beforeFinish.tcp.room_given = false := noRoom
  have finish := finish_egress_poll_no_pending beforeFinish rfl room pending
  have pull := bare_ip_loopback_pull_phase_quiet ifc (tableClocked closed 0#u64) stackQuiet reports udpErr udpCount
  have pull2 := bare_ip_loopback_pull_phase_quiet ifc pulled stackQuiet reports udpErr udpCount
  let bytes := TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf client.incarnation.ends.network)
    (TcpSegmentRfc.segOf (loopbackFinOutgoing queued sequence acknowledgment) [] [])
  obtain ⟨ip, frame, d, egress, quiet, length, encoded, ihl, total, tos, _, _, mf, off, _, proto,
    src, dst, _, payload⟩ :=
    bare_ip_loopback_egress_one_tcp_frame_multi ifc pulled socketsAfter chosen hostAfter server sent extra
      loopbackHdr20IpSend 20#usize 40#usize bytes false _ stackQuiet rfl rfl rfl rfl rfl rfl
      (by decide) (by decide) (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl)
      (by decide) prepare emit rfl owed deferred reports quietAfter finish
  let after : iface.InterfaceOf R0 MB0 := { ifc with stack := { ifc.stack with ip, turn := .Second } }
  have poll := bare_ip_loopback_poll_synced ifc ifc ifc after ⟨[], none⟩ ⟨[], none⟩ ⟨[frame], none⟩
    closed pulled pulled pulled socketsAfter false true .SocketStateChanged stackQuiet now unchanged synced fine
    pull (bare_ip_loopback_receive_empty ifc pulled) pull2 egress
  exact ⟨{
    closed, ifcAfter := after, socketsAfter, sent, frame, datagram := d, sequence, acknowledgment
    close, closedSockets := rfl, poll, rows := rfl, entries := rfl
    clientEntry := entry, clientEntryAt := entryAt
    clientEntryAfter := slice_set_opt_some_getElem?_self ss.tcp.entries.slice 1#usize
      { entry with room := 0#usize } ((List.getElem?_eq_some_iff.mp entryAt).1)
    entriesWriteback := rfl
    otherEntry := fun slot other =>
      slice_set_opt_some_getElem?_ne ss.tcp.entries.slice 1#usize slot { entry with room := 0#usize } other.symm
    tcpSet := rfl, count := rfl, pending, room, quiet, prepared := rfl
    owed, deferred, mtu := rfl, clock, cookie := rfl, hostMicros := fine, turn := rfl
    reports, now, changed := unchanged, config := synced, udp := rfl, udpQuiet := rfl
    sentFin := fin, sentReadback, sentOwes, sentWake := wake
    frameLength := length, ipv4 := encoded, ihl, total, tos, mf, offset := off, protocol := proto
    source := src, destination := dst, payload, sequenceWire, acknowledgmentWire }⟩

/-- From the exact state returned by the final echo ACK poll, run native client
close and one actual public poll. The sole emitted frame is the native
checksum-valid 40-byte IPv4 FIN|ACK. -/
theorem bare_ip_loopback_tcp_first_close_poll_operative
    {ifc : iface.InterfaceOf R0 MB0} {input : AppVecSockets} {pkt : Slice U8} {host : AppVecTcpHost}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (last : LoopbackTcpEchoFifthPoll ifc input pkt host server client extra)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (entryAt : last.socketsAfter.tcp.entries.val[1]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory last.socketsAfter.tcp handle = ok (.Ok 1#usize))
    (established : client.incarnation.state = .Established) (owned : client.orphaned = false)
    (noFin : client.incarnation.send.fin = .None) (noReports : client.reports.pending = false)
    (ready : LoopbackFinOperativeReady (loopbackClientCloseRow client))
    (clock : last.socketsAfter.tcp.host.clock = 0#u64) (fine : last.socketsAfter.tcp.host.micros = 0#u64)
    (tcpNow : last.socketsAfter.tcp.now = 0#u64)
    (turn : last.socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra)
    (owed : last.socketsAfter.tcp.host.owed_len = 0#usize)
    (deferred : last.socketsAfter.tcp.host.deferred_mask = 0#u8)
    (reports : last.socketsAfter.tcp.host.reports_owed = false)
    (retrans : client.incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < client.incarnation.timers.time_wait) (idleTimer : 0#u64 < client.incarnation.timers.idle)
    (rto : 0#u64 < rtoMs client)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (pending : last.socketsAfter.tcp.pending = false)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : last.socketsAfter.config_gen = ifc.stack.config_gen)
    (udpErr : last.socketsAfter.udp.udp.send_error = none) (udpCount : last.socketsAfter.udp.count = 0#usize) :
    Nonempty (LoopbackTcpFirstClosePoll ifc last.socketsAfter handle server client extra) :=
  bare_ip_loopback_tcp_client_close_poll last.socketsAfter last.quiet last.rows last.readback.room handle entry entryAt
    lookup established owned noFin noReports ready clock fine tcpNow (Or.inl turn) owed deferred reports retrans
        timeWait
    idleTimer rto serverWake serverQuiet spareQuiet pending now unchanged synced udpErr udpCount

theorem bare_ip_loopback_tcp_first_close_poll
    {ifc : iface.InterfaceOf R0 MB0} {input : AppVecSockets} {pkt : Slice U8} {host : AppVecTcpHost}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (last : LoopbackTcpEchoFifthPoll ifc input pkt host server client extra)
    (handle : sockets.TcpHandle) (entry : sockets.TcpEntry)
    (entryAt : last.socketsAfter.tcp.entries.val[1]? = some entry)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory last.socketsAfter.tcp handle = ok (.Ok 1#usize))
    (established : client.incarnation.state = .Established) (owned : client.orphaned = false)
    (noFin : client.incarnation.send.fin = .None) (noReports : client.reports.pending = false)
    (ready : LoopbackFinReady (loopbackClientCloseRow client))
    (clock : last.socketsAfter.tcp.host.clock = 0#u64) (fine : last.socketsAfter.tcp.host.micros = 0#u64)
    (tcpNow : last.socketsAfter.tcp.now = 0#u64)
    (turn : last.socketsAfter.tcp.host.turn = loopbackEchoClientTurn extra)
    (owed : last.socketsAfter.tcp.host.owed_len = 0#usize)
    (deferred : last.socketsAfter.tcp.host.deferred_mask = 0#u8)
    (reports : last.socketsAfter.tcp.host.reports_owed = false)
    (retrans : client.incarnation.timers.retransmit = seq.FAR)
    (timeWait : 0#u64 < client.incarnation.timers.time_wait) (idleTimer : 0#u64 < client.incarnation.timers.idle)
    (rto : 0#u64 < rtoMs client)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverQuiet : server.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (pending : last.socketsAfter.tcp.pending = false)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : last.socketsAfter.config_gen = ifc.stack.config_gen)
    (udpErr : last.socketsAfter.udp.udp.send_error = none) (udpCount : last.socketsAfter.udp.count = 0#usize) :
    Nonempty (LoopbackTcpFirstClosePoll ifc last.socketsAfter handle server client extra) :=
  bare_ip_loopback_tcp_first_close_poll_operative last handle entry entryAt lookup established owned noFin
    noReports ready.toOperative clock fine tcpNow turn owed deferred reports retrans timeWait idleTimer rto
    serverWake serverQuiet spareQuiet pending now unchanged synced udpErr udpCount

#print axioms bare_ip_loopback_tcp_client_close_poll
#print axioms bare_ip_loopback_tcp_first_close_poll_operative
#print axioms bare_ip_loopback_tcp_first_close_poll

end StackGlue.Poll
