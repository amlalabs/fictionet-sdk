import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAckPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceive
import StackProofs.Lemmas.StandardMessages

/-! # The public server ACK poll from the exact first data frame and reached native row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- The exact native receive row has an owed ACK and retains the old right edge.
Its smaller receive window follows from advancing RCV.NXT by six. -/
theorem loopback_echo_received_row_ack_fields
    {row : LoopbackTcpRow} {localPort remotePort : U16} {sendSeq recvNext : U64}
    (fields : LoopbackTcpEchoInitialFields row localPort remotePort sendSeq recvNext)
    (empty : row.send_buffer.len = 0#usize) (ackTimer : row.incarnation.timers.ack = seq.FAR)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (rxLen : rx.len = 6#usize) (rxCap : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192)
    (advance : next.val = recvNext.val + 6) :
    LoopbackTcpEchoAckFields (loopbackEchoReceivedRow row rx next line) := by
  have edge : row.incarnation.recv.edge.val = next.val + 8186 := by
    have prior : row.incarnation.recv.edge.val = recvNext.val + 8192 := fields.sent.recvEdge
    omega
  have cap : rx.storage.val.length = 8192 := by
    have native := (bufLaw vecTcpStorageLaws).as_ref rx.storage
    change ok rx.storage.slice = ok ((bufLaw vecTcpStorageLaws).view rx.storage) at native
    rw [← Library.ok_inj native] at rxCap
    exact rxCap
  have base : TxChecksumAndMtuOk row := by
    refine ⟨?_, fields.txMaxLen⟩
    obtain ⟨pc, pseudo, sum⟩ := fields.txBaseSum
    refine ⟨pc, pseudo, ?_⟩
    change row.incarnation.tx_base_sum.val = pc.val +
      row.incarnation.ends.local_port.val + row.incarnation.ends.remote_port.val
    rw [fields.ends]
    exact sum
  exact ⟨fields.sent.state, rfl, rfl, fields.nextNeIss,
    fields.sent.sendNext.trans fields.sent.sendUna.symm,
    fields.sent.sendMax.trans fields.sent.sendUna.symm, empty, fields.sent.sendFin, fields.sent.keepAliveOwed,
    fields.sent.resend, fields.sent.noPathRetry, fields.sent.reset, fields.sent.idle, ackTimer, fields.sent.persistFar,
    fields.wake, fields.sent.receiveShift, edge, by decide, cap, rxLen, fields.sendMss, fields.txWarm, fields.stampsOff,
    congrArg (fun ends => ends.network) fields.ends, base, fields.now⟩

/-- Execute the public ACK poll using the native receive row and its exact ACK fields. -/
theorem bare_ip_loopback_tcp_echo_second_poll_from_ack_fields
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientPort serverPort : U16} {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (fields : LoopbackTcpEchoAckFields (loopbackEchoReceivedRow server rx next line))
    (flows : _)
    (seg : Slice U8) (segment : seg.val = first.frame.val.drop 20)
    (take : Tcp.take_with_mtu vecTcpMemory first.socketsAfter.tcp.host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64
      first.socketsAfter.tcp.host.device_mtu =
      ok (.Row 0#usize, { first.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf (loopbackEchoReceivedRow server rx next line) first.sent extra
        flows := flows }))
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize) (tcpCount : ss.tcp.count ≠ 0#usize)
    (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow server rx next line) first.sent extra) := by
  let receiver := loopbackEchoReceivedRow server rx next line
  let hostRx : AppVecTcpHost := { first.socketsAfter.tcp.host with
    rows := loopbackTcpRowsOf receiver first.sent extra
    flows := flows }
  have takeExact (bytes : Slice U8) (fromFrame : bytes.val = first.frame.val.drop 20) :
      Tcp.take_with_mtu vecTcpMemory first.socketsAfter.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) bytes .Taken false 0#u64
        first.socketsAfter.tcp.host.device_mtu = ok (.Row 0#usize, hostRx) := by
    have same : bytes = seg := Slice.ext _ _ (fromFrame.trans segment.symm)
    rw [same]
    exact take
  exact bare_ip_loopback_tcp_echo_ack_poll first.ifcAfter first.socketsAfter first.frame first.datagram
    false hostRx receiver first.sent extra first.dataFrame takeExact fields first.quiet
    (first.readback.now.trans now) (first.readback.changed.trans changed)
    (first.readback.socketConfig.trans (synced.trans first.readback.stackConfig.symm))
    (by rw [first.readback.udp]; exact udpErr) (by rw [first.readback.udp]; exact udpCount)
    (by rwa [first.readback.tcpCount]) (first.readback.pending.trans pending) first.readback.room
    rfl first.hostOwed first.hostDeferred first.hostReports first.hostReports first.hostClock
    first.readback.hostMicros first.readback.hostMicros first.hostTurn first.hostMtu
    first.sentQuiet.1 first.sentQuiet.2 spareQuiet

/-- The first emitted data packet and the exact native receive of its real
extracted segment suffice for the second public poll, including the same
recorded receive row and the emitted 8186-window pure ACK. -/
theorem bare_ip_loopback_tcp_echo_second_poll_from_take
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientPort serverPort : U16} {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq)
    (serverFields : LoopbackTcpEchoInitialFields server serverPort clientPort serverSeq clientSeq)
    (serverEmpty : server.send_buffer.len = 0#usize) (serverAckTimer : server.incarnation.timers.ack = seq.FAR)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (rxLen : rx.len = 6#usize) (rxCap : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192)
    (advance : next.val = clientSeq.val + 6)
    (flows : _)
    (seg : Slice U8) (segment : seg.val = first.frame.val.drop 20)
    (take : Tcp.take_with_mtu vecTcpMemory first.socketsAfter.tcp.host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64
      first.socketsAfter.tcp.host.device_mtu =
      ok (.Row 0#usize, { first.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf (loopbackEchoReceivedRow server rx next line) first.sent extra
        flows := flows }))
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize) (tcpCount : ss.tcp.count ≠ 0#usize)
    (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow server rx next line) first.sent extra) := by
  exact bare_ip_loopback_tcp_echo_second_poll_from_ack_fields first rx next line
    (loopback_echo_received_row_ack_fields serverFields serverEmpty serverAckTimer rx next line
      rxLen rxCap advance) flows seg segment take now changed synced udpErr udpCount tcpCount pending spareQuiet

#print axioms loopback_echo_received_row_ack_fields
#print axioms bare_ip_loopback_tcp_echo_second_poll_from_ack_fields
#print axioms bare_ip_loopback_tcp_echo_second_poll_from_take

end StackGlue.Poll
