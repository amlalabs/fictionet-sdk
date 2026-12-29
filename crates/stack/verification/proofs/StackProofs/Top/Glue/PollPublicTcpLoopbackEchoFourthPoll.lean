import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoThirdPoll
import StackProofs.Lemmas.StandardMessages

/-! # The client acknowledges the actual public echo reply in the fourth poll -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- The actual echoed data and exact native receipt into client row 1 drive the
fourth public poll. It returns the reached echoed row and its wire ACK. -/
theorem bare_ip_loopback_tcp_echo_fourth_poll_from_take
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {previousRx : AppVecTcpHost} {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {serverPort clientPort : U16} {serverSeq clientSeq : U64}
    (third : LoopbackTcpEchoThirdPoll ifc ss pkt previousRx server client extra serverPort clientPort serverSeq clientSeq)
    (receiver : LoopbackTcpRow) (fields : LoopbackTcpEchoAckFields receiver)
    (flows : _) (seg : Slice U8) (segment : seg.val = third.frame.val.drop 20)
    (take : Tcp.take_with_mtu vecTcpMemory third.socketsAfter.tcp.host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) seg .Taken false 0#u64
      third.socketsAfter.tcp.host.device_mtu =
      ok (.Row 1#usize, { third.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf third.sent receiver extra
        flows := flows }))
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize) (tcpCount : ss.tcp.count ≠ 0#usize)
    (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoAckPoll third.ifcAfter third.socketsAfter third.frame true receiver third.sent extra) := by
  let hostRx : AppVecTcpHost := { third.socketsAfter.tcp.host with
    rows := loopbackTcpRowsOf third.sent receiver extra
    flows := flows }
  have takeExact (bytes : Slice U8) (fromFrame : bytes.val = third.frame.val.drop 20) :
      Tcp.take_with_mtu vecTcpMemory third.socketsAfter.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) bytes .Taken false 0#u64
        third.socketsAfter.tcp.host.device_mtu = ok (.Row 1#usize, hostRx) := by
    have same : bytes = seg := Slice.ext _ _ (fromFrame.trans segment.symm)
    rw [same]
    exact take
  exact bare_ip_loopback_tcp_echo_ack_poll third.ifcAfter third.socketsAfter third.frame third.datagram
    true hostRx receiver third.sent extra third.dataFrame takeExact fields third.quiet
    (third.readback.now.trans now) (third.readback.changed.trans changed)
    (third.readback.socketConfig.trans (synced.trans third.readback.stackConfig.symm))
    (by rw [third.readback.udp]; exact udpErr) (by rw [third.readback.udp]; exact udpCount)
    (by rwa [third.readback.tcpCount]) (third.readback.pending.trans pending) third.readback.room
    rfl third.owed third.deferred third.reports third.reports third.clock
    third.readback.hostMicros third.readback.hostMicros third.turn third.mtu
    third.sentQuiet.1 third.sentQuiet.2 spareQuiet

#print axioms bare_ip_loopback_tcp_echo_fourth_poll_from_take

end StackGlue.Poll
