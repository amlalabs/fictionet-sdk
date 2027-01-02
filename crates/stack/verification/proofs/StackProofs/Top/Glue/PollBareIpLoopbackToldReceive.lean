import StackProofs.Top.Glue.PollBareIpLoopbackIngress
import StackProofs.Top.Glue.PollBareIpLoopbackReceiveFinish
import StackProofs.Top.Glue.PollBareIpLoopbackToldEmit

/-! # The poll that takes the datagram back

The second poll reads the frame of `bare_ip_loopback_told_emit` from the loopback and queues its octets on the second
socket (`bare_ip_loopback_told_receive`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open FictionetSpec.Ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev mem := vecUdpMemory .Off
private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

/-- `delivered` has the one datagram `data` queued on the receiver, and nothing on the sender. -/
structure LoopbackDelivered (queued delivered : AppVecSockets) (portA : U16) (data : Slice U8) (sender receiver : Row)
    (m : Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  entries : delivered.udp.entries = queued.udp.entries
  rows : delivered.udp.udp.rows.slice.val = [sender, receiver]
  silent : sender.rx.len = 0#usize
  view : UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    receiver.rx [m] met pay
  loc : m.local = .V4 bareIpLoopbackOctets
  remote : m.remote = .V4 bareIpLoopbackOctets
  fromPort : m.port = portA
  entry : ∃ src check, m.entry = .Datagram src check 0#usize
  octets : UdpQueue.octetsOf pay.val m = data.val

theorem bare_ip_loopback_told_receive {im : IpMemory} {s next : ifaceOn! lm im} {stamp : fictionet_core.Time}
    (ready : LoopbackReady next stamp) (begun : next.local_turns = 0#u8) (same_ : next.stack.config_gen = s.stack.config_gen)
    (clock : next.stack.last_now = s.stack.last_now) (read : next.now = s.now)
    {bound told queued emitted : AppVecSockets}
    {a b : sockets.UdpHandle} {portA portB : U16} (nonzeroB : portB ≠ 0#u16) (apart : portA ≠ portB)
    {data frame : Slice U8} {rowA sender rowB : Row} {m : Meta} {met : Slice Meta} {pay : Slice U8} {packet : Ipv4Datagram}
    (sent : LoopbackSent s bound told queued a b portA portB data rowA rowB m met pay) (fits : data.length ≤ 1452)
    (wire : LoopbackFrame portA portB data frame packet) (went : LoopbackEmitted s queued emitted rowA sender rowB) :
    ∃ (delivered : AppVecSockets) (receiver : Row) (m' : Meta) (met' : Slice Meta) (pay' : Slice U8),
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory next stamp ⟨[frame], none⟩ emitted =
        ok (.SocketStateChanged, { next with stack.sent := false }, ⟨[], none⟩, delivered) ∧
      LoopbackDelivered queued delivered portA data sender receiver m' met' pay' := by
  have length := wire.length
  have host : OwnedTcpIdle emitted.tcp.host := by rw [went.tcp, sent.tcp]; exact { sent.idle.tcpIdle with }
  have reports : emitted.tcp.host.reports_owed = false := by rw [went.tcp, sent.tcp]; exact sent.idle.tcpReports
  obtain ⟨d, arrive, whole, start, stop, ends, _, unicast, specific, _, _, plain⟩ :=
    bare_ip_loopback_ipv4_arrive next.stack.ip (Machines.callNow next.stack.last_now) frame packet ready.one ready.head
      ready.loopback wire.framing wire.ihl wire.mf wire.offset wire.proto wire.src wire.dst
  obtain ⟨after, receiver, m', met', pay', take, kept, rows, receives, view, loc, remote, fromPort, ⟨check, entry⟩, octets⟩ :=
    bare_ip_loopback_take_udp emitted.udp.udp sender rowB d frame data portA portB went.rows (by rw [went.row]; exact sent.atA)
      sent.atB apart nonzeroB (by rw [went.row]; exact sent.wildA) sent.wildB (by rw [went.row]; exact sent.remoteA)
      sent.spaceB fits whole start stop (by omega) ends specific unicast plain (wire.payload ▸ wire.udp)
  have deliver := bare_ip_loopback_deliver_udp next.stack { emitted with udp_quiet := true } frame packet d after wire.framing
    wire.ihl (by rw [ready.limit]; exact frame.length_ineq) ready.due
    ready.lower.routes4Empty ready.lower.routes6Empty arrive specific take
  have before := bare_ip_loopback_pull_after_receive next emitted sender rowB went.rows went.drained sent.idleB went.noError
    reports host.deferred ready.lower.noNotices ready.lower.linkLater ready.sixCurrent
  have pulled := bare_ip_loopback_pull_after_receive next
    { emitted with udp := { emitted.udp with udp := after }, udp_quiet := true } sender receiver rows went.drained
    (by rw [receives]; exact sent.idleB) (by change after.send_error = none; rw [kept]; exact went.noError) reports
    host.deferred ready.lower.noNotices ready.lower.linkLater ready.sixCurrent
  have poll := bare_ip_loopback_poll_after_send next emitted { emitted with udp_quiet := true } _ next.stack stamp frame true
    ready.now ready.unchanged ready.medium (went.generation.trans same_.symm)
    (by rw [clockedSockets_self emitted (by rw [went.tcp, clock])
      (by rw [went.tcp]; simp only [iface.InterfaceOf.clockMicros, read])]; exact before) deliver
  obtain ⟨_, finish⟩ := bare_ip_loopback_finish_after_receive next
    { emitted with udp := { emitted.udp with udp := after }, udp_quiet := true } stamp ready.lower ready.turn host
    (by change emitted.tcp.due_at = _; rw [went.tcp, sent.tcp]) (by change emitted.tcp.input = _; rw [went.tcp])
    (by change emitted.tcp.pending = _; rw [went.tcp, sent.tcp]; exact sent.idle.tcpFacade.1)
    (by change emitted.tcp.room_given = _; rw [went.tcp, sent.tcp]; exact sent.idle.tcpFacade.2) reports went.leaving
  simp only [pulled, Std.bind_ok, Std.uncurry_apply_pair] at poll
  have count : loopBegun next = { next with stack.sent := false } := by rw [loopBegun, ← begun]
  rw [count] at finish
  exact ⟨_, receiver, m', met', pay', poll.trans finish,
    { entries := went.entries, rows, silent := by rw [went.row]; exact sent.emptyA, view, loc, remote, fromPort
      entry := ⟨_, check, entry⟩, octets }⟩

#print axioms bare_ip_loopback_told_receive

end StackGlue.Poll
