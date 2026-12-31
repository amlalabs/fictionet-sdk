import StackProofs.Top.Glue.PollBareIpLoopbackEgress
import StackProofs.Top.Glue.PollBareIpLoopbackFirstPoll
import StackProofs.Top.Glue.PollBareIpLoopbackReady
import StackProofs.Top.Glue.PollBareIpLoopbackToldSend
import StackProofs.Top.Glue.PollBareIpLoopbackTransmit

/-! # The poll that sends the datagram

The first poll after the send of `bare_ip_loopback_told_send` writes one frame, the datagram in an IPv4 packet
(`bare_ip_loopback_told_emit`). `LoopbackEmitted` says what the frame and the socket set then are. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open FictionetSpec.Ip
open scoped UdpLayerRfc

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

/-- `frame` holds `packet`, an IPv4 datagram with `data` from the host's port `portA` to its port `portB`. -/
structure LoopbackFrame (portA portB : U16) (data frame : Slice U8) (packet : Ipv4Datagram) : Prop where
  length : frame.length = 28 + data.length
  framing : Ipv4Encodes packet (octs frame.val)
  ihl : packet.header.ihl.toNat = 5
  mf : packet.header.mf = false
  offset : packet.header.fragmentOffset.toNat = 0
  proto : packet.header.protocol.toNat = 17
  src : packet.header.src.toNat = bareIpLoopbackCidr.address.val
  dst : packet.header.dst.toNat = bareIpLoopbackCidr.address.val
  payload : packet.payload = octs (frame.val.drop 20)
  udp : Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩ packet.payload

/-- `emitted` is the set `queued` after its one datagram went out. -/
structure LoopbackEmitted {im : IpMemory} (s : ifaceOn! lm im) (queued emitted : AppVecSockets)
    (rowA sender rowB : Row) : Prop where
  tcp : emitted.tcp = { queued.tcp with
    now := s.stack.last_now, host := { queued.tcp.host with micros := s.clockMicros }
    input := false, touched := false, called := false, reported := false }
  noError : emitted.udp.udp.send_error = none
  entries : emitted.udp.entries = queued.udp.entries
  leaving : emitted.udp.leaving = 0#usize
  generation : emitted.config_gen = s.stack.config_gen
  rows : emitted.udp.udp.rows.slice.val = [sender, rowB]
  row : sender = { rowA with tx := sender.tx }
  drained : sender.tx.len = 0#usize

private theorem sync_link_due_after_ip {im : IpMemory} (s : stackOn! lm im) (ip : StackEffect.StackIp im)
    (turn : layer.Turn) (fixed : Stack.sync_link_due lm.mem im.mem s = ok s) :
    Stack.sync_link_due lm.mem im.mem { s with ip, turn } = ok { s with ip, turn } := by
  rw [StackEffect.sync_link_due_eq] at fixed ⊢
  by_cases early : s.link.due < s.link.arp_due
  all_goals
    simp only [early, ↓reduceIte] at fixed ⊢
    exact congrArg (fun st : stackOn! lm im => ok { st with ip, turn }) (Result.ok_injective fixed)

theorem bare_ip_loopback_told_emit {im : IpMemory} {s : ifaceOn! lm im} {stamp : time.Instant}
    (ready : LoopbackReady s stamp) (ip : BareIpLoopbackIpv4Ready s.stack.ip.host) {bound told queued : AppVecSockets}
    {a b : sockets.UdpHandle} {portA portB : U16} {data : Slice U8} {rowA rowB : Row} {m : Meta} {met : Slice Meta}
    {pay : Slice U8} (sent : LoopbackSent s bound told queued a b portA portB data rowA rowB m met pay)
    (fits : data.length ≤ 1452) :
    ∃ (next : ifaceOn! lm im) (emitted : AppVecSockets) (sender : Row) (frame : Slice U8)
      (packet : Ipv4Datagram),
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
        ok (.SocketStateChanged, next, ⟨[frame], none⟩, emitted) ∧
      LoopbackReady next stamp ∧ next.local_turns = 0#u8 ∧ next.stack.config_gen = s.stack.config_gen ∧ next.stack.last_now =
          s.stack.last_now ∧
      LoopbackFrame portA portB data frame packet ∧ LoopbackEmitted s queued emitted rowA sender rowB := by
  let set : AppVecSockets := { clockedSockets queued s.stack.last_now s.clockMicros with udp_quiet := false }
  have len : m.len.val = data.length := congrArg UScalar.val sent.len
  have count : queued.udp.count ≠ 0#usize := by rw [sent.count]; decide
  have noError : queued.udp.udp.send_error = none := (congrArg Udp.send_error sent.udp).trans sent.idle.udpError
  have noDeferred : queued.udp.udp.deferred_at = core.num.U64.MAX :=
    (congrArg Udp.deferred_at sent.udp).trans sent.idle.udpDeferred
  have source4 : queued.udp.udp.source4 = bareIpLoopbackCidr.address := congrArg Udp.source4 sent.udp
  have sendable := bare_ip_loopback_sendable queued.udp.udp m _ sent.loc sent.remote source4
    ⟨congrArg Udp.size4_max sent.udp, congrArg Udp.size6_max sent.udp⟩ (by omega)
  have own : resolved m.local queued.udp.udp.source4 queued.udp.udp.source6 = ok (.V4 bareIpLoopbackOctets) := by
    rw [sent.loc]; exact bare_ip_loopback_own_resolved _ _
  have tcpIdle : OwnedTcpIdle queued.tcp.host := by rw [sent.tcp]; exact { sent.idle.tcpIdle with }
  have lone := (owned_two_rows.2 sent.rows).only_send sent.view sent.free sent.idleB noError noDeferred
  have pull (quiet : Bool) := bare_ip_loopback_pull_phase s { set with udp_quiet := quiet } rowA rowB m met pay sent.rows
    count lone (by simp [unspecified_source, sent.entry]) sendable
    (by change queued.tcp.host.reports_owed = false; rw [sent.tcp]; exact sent.idle.tcpReports)
    tcpIdle.deferred ready.lower.noNotices ready.lower.linkLater ready.sixCurrent
  obtain ⟨size, sized_, prepare⟩ := bare_ip_loopback_udp_prepare s.stack.last_now lone own sendable portA none .Want sent.entry sent.remote (by omega)
  obtain ⟨total, whole, plan⟩ := bare_ip_loopback_udp_plan s.stack queued.udp.udp ip ready.medium size (by omega) prepare
  obtain ⟨next, out, sender, frame, packet, step, rows, drained, row, entries, generation, leaving, udp, rfl, frameSize, framing,
    ihl, _, _, mf, offset, proto, src, dst, payload, _, wire, _⟩ :=
    bare_ip_loopback_udp_step_sent { s with local_turns := 0#u8 } set stamp rowA rowB m met pay size total ip plan sent.rows lone
        own portA
      sent.entry sent.remote sized_ (by omega) whole
  have waiting := bare_ip_loopback_udp_waiting set rowA rowB sent.rows count
    (by change 0 < rowA.tx.len.val; simp [sent.view.len])
  have loopback : s.stack.ip.host.config.loopback = true := by rw [ip.config]; rfl
  have egress := bare_ip_loopback_egress_sends_one { s with local_turns := 0#u8 } _ set out stamp frame
    ready.lower ready.turn (by exact ready.lower.lookups)
    (StackEffect.Tx.turns_back_loopback loopback ready.medium)
    (by exact StackEffect.Tx.turns_back_loopback loopback ready.medium)
    { tcpIdle with }
    (by change queued.tcp.due_at = _; rw [sent.tcp]) (by change queued.tcp.input = _; rw [sent.tcp]) noError waiting step
    (bare_ip_loopback_empty_udp_step _ out stamp _ sender rowB rows drained sent.idleB (by rw [udp]; exact noDeferred)
      (by rw [udp]))
    (bare_ip_loopback_empty_udp_wake rows drained sent.idleB)
  have finish := bare_ip_loopback_finish_sent s _ set out stamp frame
    (by change queued.tcp.pending = _; rw [sent.tcp]; exact sent.idle.tcpFacade.1)
    (by change queued.tcp.room_given = _; rw [sent.tcp]; exact sent.idle.tcpFacade.2)
    (by change queued.tcp.host.reports_owed = false; rw [sent.tcp]; exact sent.idle.tcpReports) tcpIdle.deferred
    (leaving.trans sent.leaving)
    (by change queued.tcp.due_at = _; rw [sent.tcp]) egress
  refine ⟨_, _, sender, frame, packet, Eq.trans ?_ finish, ?_, rfl, rfl, rfl, ?_,
    { tcp := rfl, noError := by change out.udp.udp.send_error = none; rw [udp]; exact noError
      entries, leaving := leaving.trans sent.leaving, generation := generation.trans sent.generation, rows, row, drained }⟩
  · rw [bare_ip_loopback_told_poll s queued stamp ready.now ready.unchanged ready.medium sent.generation]
    refine Eq.trans (congrArg (Std.bind · _) (pull queued.udp_quiet)) ?_
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    refine Eq.trans (congrArg (Std.bind · _) (pull false)) ?_
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  · exact { ready with
      turn := rfl, lower := { ready.lower with }, due := sync_link_due_after_ip s.stack _ .First ready.due }
  · rw [sent.octets, sent.toPort] at wire
    exact { length := (congrArg UScalar.val frameSize).trans (by omega), framing, ihl, mf, offset
            proto := proto.trans (by unfold PROTOCOL; rfl), src, dst, payload, udp := wire }

#print axioms bare_ip_loopback_told_emit

end StackGlue.Poll
