import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientApplication

/-! # The last public echo poll consumes the client ACK with quiet egress -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- The real final ACK poll drains the incoming device without emitting a packet. -/
structure LoopbackTcpEchoFifthPoll (ifc : iface.InterfaceOf R0 MB0) (ss : AppVecSockets) (pkt : Slice U8)
    (hostRx : AppVecTcpHost) (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) where
  socketsAfter : AppVecSockets
  poll : iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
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

/-- After the client receives the echoed bytes, take the exact final client
ACK into the server and finish the actual public poll with no queued output. -/
theorem bare_ip_loopback_tcp_echo_fifth_poll_from_take
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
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
    (turn : hostRx.turn = loopbackEchoClientTurn extra) (prepared : hostRx.prepared = .Nothing)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (serverWake : 0#u64 < serverAcked.incarnation.timers.wake) (serverOwes : serverAcked.owes = false)
    (clientWake : 0#u64 < receiver.incarnation.timers.wake)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoFifthPoll fourth.ifcAfter app.read fourth.frame hostRx
      serverAcked (loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)) extra) := by
  let client := loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)
  have postQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostRx 0#u64 = ok (none, hostRx) := by
    apply loopback_echo_prepare_after_client hostRx serverAcked client extra rows owed deferred turn prepared
    · apply quiet_at_row hostRx serverAcked 0#usize ?_ clock serverWake serverOwes
      rw [rows]
      cases extra <;> rfl
    · intro present
      cases extra with
      | none => cases present
      | some spare =>
        have look : hostRx.rows.slice.val[(2#usize).val]? = some spare := by rw [rows]; rfl
        exact quiet_at_row hostRx spare 2#usize look clock (spareQuiet spare rfl).1 (spareQuiet spare rfl).2
    · apply quiet_at_row hostRx client 1#usize ?_ clock clientWake rfl
      rw [rows]
      cases extra <;> rfl
  let received : AppVecSockets := { app.read with
    tcp := { app.read.tcp with host := hostRx, due_at := 0#u64, input := true, touched := true }
    arrived_changed := true }
  let pulled : AppVecSockets := { received with udp_quiet := true }
  let beforeFinish : AppVecSockets :=
    { pulled with tcp := { pulled.tcp with now := 0#u64, input := false, touched := true } }
  let socketsAfter : AppVecSockets :=
    { beforeFinish with tcp := { beforeFinish.tcp with touched := false, called := false, reported := false } }
  have count : app.read.tcp.count ≠ 0#usize := by rw [app.count, fourth.readback.tcpCount]; exact tcpCount
  have receive := bare_ip_loopback_receive_one_tcp_frame fourth.ifcAfter app.read fourth.frame fourth.datagram
    (.Row 0#usize) hostRx fourth.quiet count (by rw [fourth.frameLength]; decide) (by rw [fourth.frameLength]; decide)
    fourth.ipv4 fourth.ihl (by rw [fourth.total, fourth.frameLength]) fourth.tos fourth.mf fourth.offset fourth.protocol
    fourth.source fourth.destination take
  have pull := bare_ip_loopback_pull_phase_quiet fourth.ifcAfter received fourth.quiet reports
    (by show app.read.udp.udp.send_error = none; rw [app.otherSockets, fourth.readback.udp]; exact udpErr)
    (by show app.read.udp.count = 0#usize; rw [app.otherSockets, fourth.readback.udp]; exact udpCount)
  have noRoom : beforeFinish.tcp.room_given = false := app.room.trans fourth.readback.room
  have noPending : beforeFinish.tcp.pending = false := app.pending.trans (fourth.readback.pending.trans pending)
  have finish := finish_egress_poll_no_pending beforeFinish rfl noRoom noPending
  have egress := bare_ip_loopback_egress_quiet_multi fourth.ifcAfter pulled socketsAfter
    (beforeFinish.tcp.called || beforeFinish.tcp.reported) fourth.quiet rfl rfl postQuiet finish
  have config : app.read.config_gen = fourth.ifcAfter.stack.config_gen := by
    rw [app.otherSockets]
    exact fourth.readback.socketConfig.trans (synced.trans fourth.readback.stackConfig.symm)
  have poll := bare_ip_loopback_poll_synced fourth.ifcAfter fourth.ifcAfter fourth.ifcAfter fourth.ifcAfter
    ⟨[fourth.frame], none⟩ ⟨[], none⟩ ⟨[], none⟩ app.read received pulled socketsAfter true true
    .SocketStateChanged fourth.quiet (fourth.readback.now.trans now) (fourth.readback.changed.trans unchanged)
    config receive pull egress
  exact ⟨⟨socketsAfter, poll, fourth.quiet,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, noRoom, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, prepared, rfl⟩,
    rfl, rows⟩⟩

#print axioms bare_ip_loopback_tcp_echo_fifth_poll_from_take

end StackGlue.Poll
