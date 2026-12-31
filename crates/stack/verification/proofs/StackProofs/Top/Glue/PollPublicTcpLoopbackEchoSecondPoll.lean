import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoAckPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceive

/-! # The public server ACK poll from the exact first data frame and reached native row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll


/-- Execute the public ACK poll using the native receive row and its exact ACK fields. -/
theorem bare_ip_loopback_tcp_echo_second_poll_from_ack_fields
    {ifc : ifaceOn! lm im} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientPort serverPort : U16} {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (fields : LoopbackTcpEchoAckFields (loopbackEchoReceivedRow server rx next line))
    (flows : _)
    (seg : Slice U8) (segment : seg.val = first.frame.val.drop 20)
    (take : Tcp.take vecTcpMemory first.socketsAfter.tcp.host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken 0#u8 0#u64
      first.socketsAfter.tcp.host.device_mtu =
      ok (.Row 0#usize, { first.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf (loopbackEchoReceivedRow server rx next line) first.sent extra
        flows := flows }))
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (noUdp : NoUdpSocket ss.udp) (tcpCount : ss.tcp.count ≠ 0#usize)
    (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false)
    (cookie : ss.tcp.host.cookie_sent_at = none) :
    Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow server rx next line) first.sent extra) := by
  let receiver := loopbackEchoReceivedRow server rx next line
  let hostRx : AppVecTcpHost := { first.socketsAfter.tcp.host with
    rows := loopbackTcpRowsOf receiver first.sent extra
    flows := flows }
  have takeExact (bytes : Slice U8) (fromFrame : bytes.val = first.frame.val.drop 20) :
      Tcp.take vecTcpMemory first.socketsAfter.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) bytes .Taken 0#u8 0#u64
        first.socketsAfter.tcp.host.device_mtu = ok (.Row 0#usize, hostRx) := by
    have same : bytes = seg := Slice.ext _ _ (fromFrame.trans segment.symm)
    rw [same]
    exact take
  exact bare_ip_loopback_tcp_echo_ack_poll first.ifcAfter first.socketsAfter first.frame first.datagram
    false hostRx receiver first.sent extra first.dataFrame takeExact fields first.quiet
    (first.readback.now.trans now) (first.readback.changed.trans changed)
    (first.readback.socketConfig.trans (synced.trans first.readback.stackConfig.symm))
    (by rw [first.readback.udp]; exact udpErr) (by rw [first.readback.udp]; exact noUdp)
    (by rwa [first.readback.tcpCount]) (first.readback.pending.trans pending) first.readback.room
    rfl first.hostOwed first.hostDeferred first.hostReports first.hostReports first.hostClock
    first.readback.hostMicros first.readback.hostMicros first.hostTurn first.hostMtu
    first.sentQuiet.1 first.sentQuiet.2 spareQuiet
    (first.readback.hostCookie.trans cookie)

#print axioms bare_ip_loopback_tcp_echo_second_poll_from_ack_fields
end StackGlue.Poll
