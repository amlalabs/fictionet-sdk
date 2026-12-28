import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoThirdPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckTake
import StackProofs.Lemmas.StandardMessages

/-! # The third public echo poll with the client's ACK take produced

The second public poll's pure ACK frame is the segment the third poll hands to
TCP. The client row fields after its six-byte send give the native take, so
the third poll no longer takes that receive as an input. The client row it
writes carries the receive fields for the server's six-byte reply. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- `bare_ip_loopback_tcp_echo_third_poll_from_take` with its client receive
produced by the native row-1 take: its input take, the host that take returns
and the written client row all come from the second poll's frame and the client
row's fields after its six-byte send. The written row also satisfies the
receive premise of `loopback_echo_client_take_reply`. -/
theorem bare_ip_loopback_tcp_echo_third_poll_from_client_fields_with_reply_fields
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {serverReceive clientSent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (prev : LoopbackTcpEchoAckPoll ifc ss pkt false serverReceive clientSent extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8)
    (apps : LoopbackTcpEchoServerApplication prev.socketsAfter hAccepted (loopbackPureAckSentRow serverReceive)
      clientSent extra scratch)
    (serverPort clientPort : U16) (serverSeq clientSeq endSeq : U64)
    (fields : LoopbackTcpEchoInitialFields (loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive))
      serverPort clientPort serverSeq endSeq 8186#u16)
    (clientFields : LoopbackEchoClientAckRowFields clientSent clientPort serverPort clientSeq endSeq serverSeq)
    (portsNe : serverPort ≠ clientPort)
    (listen : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (cookie : prev.socketsAfter.tcp.host.cookie_sent_at = none)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (issEarlier : serverReceive.incarnation.send.iss.val < serverSeq.val)
    (timeWait : 0#u64 < serverReceive.incarnation.timers.time_wait)
    (idle : 0#u64 < serverReceive.incarnation.timers.idle) (rto : 0#u64 < rtoMs serverReceive)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    ∃ (hostRx : AppVecTcpHost) (clientAcked : LoopbackTcpRow),
      (∀ seg : Slice U8, seg.val = prev.frame.val.drop 20 →
        Tcp.take_with_mtu vecTcpMemory apps.consumed.tcp.host
          (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          seg .Taken false 0#u64 apps.consumed.tcp.host.device_mtu = ok (.Row 1#usize, hostRx)) ∧
      LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort endSeq serverSeq 8186#u16 ∧
      hostRx.cookie_sent_at = none ∧
      Nonempty (LoopbackTcpEchoThirdPoll prev.ifcAfter apps.consumed prev.frame hostRx
        (loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive)) clientAcked extra
        serverPort clientPort serverSeq endSeq) ∧
      (LoopbackEchoClientReplyBeforeAck clientSent → LoopbackEchoClientReplyAfterAck clientAcked) := by
  let server := loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive)
  let queued : LoopbackTcpRow := { server with owes := true, send_buffer := apps.tx }
  have ends : serverReceive.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort } := fields.ends
  have fits : (prev.frame.val.drop 20).length ≤ Usize.max := by
    rw [List.length_drop]
    exact Nat.le_trans (Nat.sub_le _ _) prev.frame.length_ineq
  let seg : Slice U8 := Slice.from (prev.frame.val.drop 20) fits
  have segVal : seg.val = prev.frame.val.drop 20 := Slice.from_val _ _
  obtain ⟨wire⟩ := prev.wireFields (by rw [ends]) seg segVal
  rw [ends] at wire
  have posWire : seq.wire serverSeq = ok prev.sequence := by
    rw [← show serverReceive.incarnation.send.max = serverSeq from fields.sent.sendMax]
    exact prev.seqWire
  have ackWire : seq.wire endSeq = ok prev.acknowledgment := by
    rw [← show serverReceive.incarnation.recv.next = endSeq from fields.sent.recvNextEq]
    exact prev.ackWire
  have host : apps.consumed.tcp.host = { prev.socketsAfter.tcp.host with
      text_untimed := prev.socketsAfter.tcp.host.text_untimed ||
        TcpEffect.textUntimed { loopbackPureAckSentRow serverReceive with owes := true, send_buffer := apps.tx }
      rows := loopbackTcpRowsOf queued clientSent extra } := by
    rw [apps.consumedState]
  obtain ⟨clientAcked, flows, take, _, owes, wake, _, _, _, _, receive, reply⟩ :=
    loopback_echo_client_take_ack_with_reply_fields queued clientSent extra clientFields
      (by change serverReceive.incarnation.ends.local_port = serverPort; rw [ends]) portsNe listen
      apps.consumed.tcp.host (by rw [host]) (by rw [host]; exact prev.clock)
      (by rw [host]; exact cookie) seg prev.sequence prev.acknowledgment posWire ackWire wire
  let hostRx : AppVecTcpHost := { apps.consumed.tcp.host with
    rows := loopbackTcpRowsOf queued clientAcked extra, flows := flows }
  have takeAny : ∀ other : Slice U8, other.val = prev.frame.val.drop 20 →
      Tcp.take_with_mtu vecTcpMemory apps.consumed.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        other .Taken false 0#u64 apps.consumed.tcp.host.device_mtu = ok (.Row 1#usize, hostRx) := by
    intro other same
    rw [show other = seg from Slice.ext _ _ (same.trans segVal.symm)]
    exact take
  refine ⟨hostRx, clientAcked, takeAny, receive, by change apps.consumed.tcp.host.cookie_sent_at = none; rw [host]; exact cookie, ?_, reply⟩
  exact bare_ip_loopback_tcp_echo_third_poll_from_take prev hAccepted scratch apps hostRx clientAcked
    takeAny serverPort clientPort serverSeq endSeq fields rfl
    (by change apps.consumed.tcp.host.owed_len = _; rw [host]; exact prev.owed)
    (by change apps.consumed.tcp.host.deferred_mask = _; rw [host]; exact prev.deferred)
    (by change apps.consumed.tcp.host.reports_owed = _; rw [host]; exact prev.reports)
    (by change apps.consumed.tcp.host.clock = _; rw [host]; exact prev.clock)
    (by change apps.consumed.tcp.host.micros = _; rw [host]; exact prev.readback.hostMicros)
    (by change apps.consumed.tcp.host.turn = _; rw [host]; exact prev.turn)
    (by change apps.consumed.tcp.host.device_mtu = _; rw [host]; exact prev.mtu)
    now unchanged synced udpErr udpCount tcpCount pending issEarlier timeWait idle rto wake owes spareQuiet

/-- Project the original public third reply result. -/
theorem bare_ip_loopback_tcp_echo_third_poll_from_client_fields
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {pkt : Slice U8}
    {serverReceive clientSent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (prev : LoopbackTcpEchoAckPoll ifc ss pkt false serverReceive clientSent extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8)
    (apps : LoopbackTcpEchoServerApplication prev.socketsAfter hAccepted (loopbackPureAckSentRow serverReceive)
      clientSent extra scratch)
    (serverPort clientPort : U16) (serverSeq clientSeq endSeq : U64)
    (fields : LoopbackTcpEchoInitialFields (loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive))
      serverPort clientPort serverSeq endSeq 8186#u16)
    (clientFields : LoopbackEchoClientAckRowFields clientSent clientPort serverPort clientSeq endSeq serverSeq)
    (portsNe : serverPort ≠ clientPort)
    (listen : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (cookie : prev.socketsAfter.tcp.host.cookie_sent_at = none)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (issEarlier : serverReceive.incarnation.send.iss.val < serverSeq.val)
    (timeWait : 0#u64 < serverReceive.incarnation.timers.time_wait)
    (idle : 0#u64 < serverReceive.incarnation.timers.idle) (rto : 0#u64 < rtoMs serverReceive)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    ∃ (hostRx : AppVecTcpHost) (clientAcked : LoopbackTcpRow),
      (∀ seg : Slice U8, seg.val = prev.frame.val.drop 20 →
        Tcp.take_with_mtu vecTcpMemory apps.consumed.tcp.host
          (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          seg .Taken false 0#u64 apps.consumed.tcp.host.device_mtu = ok (.Row 1#usize, hostRx)) ∧
      LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort endSeq serverSeq 8186#u16 ∧
      hostRx.cookie_sent_at = none ∧
      Nonempty (LoopbackTcpEchoThirdPoll prev.ifcAfter apps.consumed prev.frame hostRx
        (loopbackEchoClearedReceive (loopbackPureAckSentRow serverReceive)) clientAcked extra
        serverPort clientPort serverSeq endSeq) := by
  obtain ⟨host, client, take, receive, retainedCookie, third, _⟩ :=
    bare_ip_loopback_tcp_echo_third_poll_from_client_fields_with_reply_fields
      prev hAccepted scratch apps serverPort clientPort serverSeq clientSeq endSeq fields clientFields
      portsNe listen cookie now unchanged synced udpErr udpCount tcpCount pending issEarlier
      timeWait idle rto spareQuiet
  exact ⟨host, client, take, receive, retainedCookie, third⟩

#print axioms bare_ip_loopback_tcp_echo_third_poll_from_client_fields_with_reply_fields

#print axioms bare_ip_loopback_tcp_echo_third_poll_from_client_fields

end StackGlue.Poll
