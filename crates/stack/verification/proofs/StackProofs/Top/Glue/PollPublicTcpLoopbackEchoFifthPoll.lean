import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientApplication
import StackProofs.Lemmas.StandardMessages

/-! # The last public echo poll consumes the client ACK with quiet egress -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The real final ACK poll drains the incoming device without emitting a packet. -/
structure LoopbackTcpEchoFifthPoll (ifc : ifaceOn! lm R0 MB0) (ss : AppVecSockets) (pkt : Slice U8)
    (hostRx : AppVecTcpHost) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) where
  socketsAfter : AppVecSockets
  poll : iface.InterfaceOf.poll lm.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc loopbackZeroInstant ⟨[pkt], none⟩ ss = ok (.SocketStateChanged, ifc, ⟨[], none⟩, socketsAfter)
  quiet : BareIpLoopbackStackQuiet ifc.stack
  readback : LoopbackTcpEchoPollReadback ifc ifc ss socketsAfter hostRx
  host : socketsAfter.tcp.host = hostRx
  rows : socketsAfter.tcp.host.rows = loopbackTcpRowsOf server client extra

private theorem quiet_at_row (host : AppVecTcpHost) (row : LoopbackTcpRow) (slot : Usize)
    (lookup : host.rows.slice.val[slot.val]? = some row) (clock : host.clock = 0#u64)
    (wake : 0#u64 < row.incarnation.timers.wake) (owes : row.owes = false) :
    Tcp.offer vecTcpMemory host slot 0#u64 = ok (none, host) :=
  loopback_tcp_row_prepare_quiet_at host row slot lookup (loopback_restore_tcp_row host.rows slot row lookup)
    clock wake owes

/-- Take a pure ACK that the poll before emitted, into the row it is for, and finish the actual public
poll with no queued output. `clientAck` says whose ACK it is. -/
theorem bare_ip_loopback_tcp_echo_quiet_poll
    {ifc : ifaceOn! lm R0 MB0} {before : AppVecSockets} {pkt : Slice U8} {clientAck : Bool} {window : U16}
    {receiver peer : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (ack : LoopbackTcpEchoAckPoll ifc before pkt clientAck receiver peer extra window)
    (ss : AppVecSockets) (slot : Usize) (hostRx : AppVecTcpHost) (server client : LoopbackTcpRow)
    (take : ∀ seg : Slice U8, seg.val = ack.frame.val.drop 20 →
      Tcp.take_with_mtu vecTcpMemory ss.tcp.host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        seg .Taken false 0#u64 ss.tcp.host.device_mtu = ok (.Row slot, hostRx))
    (rows : hostRx.rows = loopbackTcpRowsOf server client extra)
    (owed : hostRx.owed_len = 0#usize) (deferred : hostRx.deferred_mask = 0#u8)
    (reports : hostRx.reports_owed = false) (reportsBefore : ss.tcp.host.reports_owed = false) (clock : hostRx.clock = 0#u64)
    (fine : ss.tcp.host.micros = 0#u64) (fineRx : hostRx.micros = 0#u64)
    (turn : hostRx.turn = loopbackEchoAfterAckTurn clientAck extra) (prepared : hostRx.prepared = .Nothing)
    (now : ack.ifcAfter.now = loopbackZeroInstant) (unchanged : ack.ifcAfter.changed = false)
    (synced : ss.config_gen = ack.ifcAfter.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false) (room : ss.tcp.room_given = false)
    (serverWake : 0#u64 < server.incarnation.timers.wake) (serverOwes : server.owes = false)
    (clientWake : 0#u64 < client.incarnation.timers.wake) (clientOwes : client.owes = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoFifthPoll ack.ifcAfter ss ack.frame hostRx server client extra) := by
  have postQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostRx 0#u64 = ok (none, hostRx) := by
    apply loopback_echo_prepare_after_ack hostRx server client extra clientAck rows owed deferred turn prepared
    · apply quiet_at_row hostRx server 0#usize ?_ clock serverWake serverOwes
      rw [rows]
      cases extra <;> rfl
    · intro present
      cases extra with
      | none => cases present
      | some spare =>
        have look : hostRx.rows.slice.val[(2#usize).val]? = some spare := by rw [rows]; rfl
        exact quiet_at_row hostRx spare 2#usize look clock (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
    · apply quiet_at_row hostRx client 1#usize ?_ clock clientWake clientOwes
      rw [rows]
      cases extra <;> rfl
  let received : AppVecSockets := { ss with
    tcp := { ss.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true }
    arrived_changed := true }
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish : AppVecSockets :=
    { pulled with tcp := { pulled.tcp with now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with
      tcp := { beforeFinish.tcp with touched := false, called := false, reported := false }
      arrived_changed := false }
  have prePull := bare_ip_loopback_pull_phase_quiet ack.ifcAfter (tableClocked ss 0#u64) ack.quiet reportsBefore
    udpErr udpCount
  have receive := bare_ip_loopback_receive_one_tcp_frame ack.ifcAfter { tableClocked ss 0#u64 with udp_quiet := true } ack.frame ack.datagram
    (.Row slot) hostRx ack.quiet tcpCount (by rw [ack.frameLength]; decide) (by rw [ack.frameLength]; decide)
    ack.ipv4 ack.ihl (by rw [ack.total, ack.frameLength]) ack.tos ack.mf ack.offset ack.protocol
    ack.source ack.destination (ack_frame_answers_at_once ack.ipv4 ack.ihl (encoded_ack ack.payload)) take
  have pull := bare_ip_loopback_pull_phase_quiet ack.ifcAfter { received with udp_quiet := true } ack.quiet reports
    udpErr udpCount
  have finish := finish_egress_poll_no_pending beforeFinish rfl room pending
  have egress := bare_ip_loopback_egress_quiet_multi ack.ifcAfter pulled socketsAfter
    (beforeFinish.arrived_changed || (beforeFinish.tcp.called || beforeFinish.tcp.reported)) ack.quiet rfl rfl reports postQuiet finish
  have poll := bare_ip_loopback_poll_synced ack.ifcAfter ack.ifcAfter ack.ifcAfter ack.ifcAfter
    ⟨[ack.frame], none⟩ ⟨[], none⟩ ⟨[], none⟩ ss { tableClocked ss 0#u64 with udp_quiet := true }
    { received with udp_quiet := true } pulled socketsAfter true true
    .SocketStateChanged ack.quiet now unchanged
    synced fine prePull receive pull egress
  exact ⟨⟨socketsAfter, poll, ack.quiet,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, room, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, prepared, rfl, fineRx⟩,
    rfl, rows⟩⟩

/-- After the client receives the echoed bytes, take the exact final client
ACK into the server and finish the actual public poll with no queued output. -/
theorem bare_ip_loopback_tcp_echo_fifth_poll_from_take
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {receiver serverSent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpEchoAckPoll ifc ss pkt true receiver serverSent extra)
    (hClient : sockets.TcpHandle) (out : Slice U8)
    (app : LoopbackTcpEchoClientApplication fourth.socketsAfter hClient serverSent
      (loopbackPureAckSentRow receiver) extra out)
    (hostRx : AppVecTcpHost) (serverAcked : LoopbackTcpRow)
    (take : ∀ seg : Slice U8, seg.val = fourth.frame.val.drop 20 →
      Tcp.take_with_mtu vecTcpMemory app.read.tcp.host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        seg .Taken false 0#u64 app.read.tcp.host.device_mtu = ok (.Row 0#usize, hostRx))
    (rows : hostRx.rows = loopbackTcpRowsOf serverAcked (loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)) extra)
    (owed : hostRx.owed_len = 0#usize) (deferred : hostRx.deferred_mask = 0#u8)
    (reports : hostRx.reports_owed = false) (clock : hostRx.clock = 0#u64)
    (fine : hostRx.micros = 0#u64) (turn : hostRx.turn = loopbackEchoClientTurn extra)
    (prepared : hostRx.prepared = .Nothing)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (serverWake : 0#u64 < serverAcked.incarnation.timers.wake) (serverOwes : serverAcked.owes = false)
    (clientWake : 0#u64 < receiver.incarnation.timers.wake)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoFifthPoll fourth.ifcAfter app.read fourth.frame hostRx
      serverAcked (loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)) extra) :=
  bare_ip_loopback_tcp_echo_quiet_poll fourth app.read 0#usize hostRx serverAcked
    (loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)) take rows owed deferred reports
    (by rw [app.host]; exact fourth.reports) clock
    (by rw [app.host]; exact fourth.readback.hostMicros) fine turn prepared
    (fourth.readback.now.trans now) (fourth.readback.changed.trans unchanged)
    (by rw [app.otherSockets]
        exact fourth.readback.socketConfig.trans (synced.trans fourth.readback.stackConfig.symm))
    (by rw [app.otherSockets, fourth.readback.udp]; exact udpErr)
    (by rw [app.otherSockets, fourth.readback.udp]; exact udpCount)
    (by rw [app.count, fourth.readback.tcpCount]; exact tcpCount)
    (app.pending.trans (fourth.readback.pending.trans pending)) (app.room.trans fourth.readback.room)
    serverWake serverOwes clientWake rfl spareQuiet

#print axioms bare_ip_loopback_tcp_echo_quiet_poll
#print axioms bare_ip_loopback_tcp_echo_fifth_poll_from_take

end StackGlue.Poll
