import StackProofs.Top.Glue.PollBareIpLoopbackToldReceive
import StackProofs.Top.Glue.PollStandardOwnedUdpReceive

/-! # One datagram between two owned sockets of the bare-IP loopback

`bare_ip_loopback_owned_exchange` joins the constructors, the binds, the word of the address, the send and the two
polls. `bare_ip_loopback_owned_udp_exchange` says the same with what each socket reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.StorageSliceVec
open FictionetSpec.Ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)

theorem bare_ip_loopback_owned_exchange (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (stamp : fictionet_core.Time) (id : U32) (tcpKey udpKey : Array U8 32#usize) (portA portB : U16) (nonzeroA : portA ≠ 0#u16)
    (nonzeroB : portB ≠ 0#u16) (apart : portA ≠ portB) (data : Slice U8) (fits : data.length ≤ 1452) (mtu : U32) :
    ∃ (fresh s next : ifaceOn! lm im)
      (ss s₁ s₂ s₃ s₄ told queued emitted delivered : AppVecSockets) (a b : sockets.UdpHandle)
      (rowA rowB sender receiver : Row) (m m' : Meta) (met met' : Slice Meta) (pay pay' frame : Slice U8)
      (packet : Ipv4Datagram),
      iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize ⟨[],
          none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.give_ip_addrs lm.mem im.mem fresh bareIpLoopbackCidrs = ok (true, s) ∧
      s.stack.ip.host.v4_len.val ≤ 4 ∧
      UdpSourceFor s.stack (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) ∧
      Stack.reaches lm.mem im.mem s.stack (.V4 bareIpLoopbackOctets) (.V4 bareIpLoopbackOctets) = ok true ∧
      data.length ≤ (udpLimits s.stack).1.val ∧ LoopbackReady s stamp ∧ LoopbackReady next stamp ∧
      StandardOwnedSocketStart id tcpKey udpKey mtu ss ∧ StandardOwnedUdpPair ss s₁ s₂ a b ∧
      ownedUdpBind s₂ a portA = ok (.Ok (), s₃) ∧ ownedUdpBind s₃ b portB = ok (.Ok (), s₄) ∧
      LoopbackSent s s₄ told queued a b portA portB data rowA rowB m met pay ∧
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory s stamp ⟨[], none⟩ queued =
        ok (.SocketStateChanged, next, ⟨[frame], none⟩, emitted) ∧
      LoopbackFrame portA portB data frame packet ∧ LoopbackEmitted s queued emitted rowA sender rowB ∧
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory next stamp ⟨[frame], none⟩ emitted =
        ok (.SocketStateChanged, { next with stack.sent := false }, ⟨[], none⟩, delivered) ∧
      LoopbackDelivered queued delivered portA data sender receiver m' met' pay' := by
  obtain ⟨fresh, s, make, gives, source, sizes, ip, ready⟩ := bare_ip_loopback_ready room ipRoom sources ports ipv4Ids stamp
  obtain ⟨ss, start⟩ := standard_owned_socket_constructor_at_mtu id tcpKey udpKey mtu
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair start
  obtain ⟨s₃, s₄, told, queued, rowA, rowB, m, met, pay, bindA, bindB, sent⟩ :=
    bare_ip_loopback_told_send source ready.generation ready.lower.noNotices ready.lower.linkLater ready.sixCurrent
      start pair portA portB nonzeroA nonzeroB apart data fits
  obtain ⟨next, emitted, sender, frame, packet, first, ready', begun, generation, clock, wire, went⟩ :=
    bare_ip_loopback_told_emit ready ip sent fits
  obtain ⟨delivered, receiver, m', met', pay', second, got⟩ :=
    bare_ip_loopback_told_receive ready' begun generation clock (ready'.now.trans ready.now.symm) nonzeroB apart sent fits
        wire went
  exact ⟨fresh, s, next, ss, s₁, s₂, s₃, s₄, told, queued, emitted, delivered, a, b, rowA, rowB, sender, receiver, m, m',
    met, met', pay, pay', frame, packet, make, gives, by rw [ready.one]; decide,
    bare_ip_loopback_picks_own ready.one ready.head _,
    bare_ip_loopback_reaches_own ready.one ready.head (by rw [ip.config]; rfl), loopback_send_fits sizes fits, ready, ready', start, pair, bindA,
    bindB, sent, first, wire, went, second, got⟩

/-- Before the polls neither socket has anything to read. -/
theorem LoopbackSent.early {im : IpMemory} {s : ifaceOn! lm im} {bound told queued : AppVecSockets}
    {a b : sockets.UdpHandle} {portA portB : U16} {data : Slice U8} {rowA rowB : Row} {m : Meta} {met : Slice Meta}
    {pay : Slice U8} (sent : LoopbackSent s bound told queued a b portA portB data rowA rowB m met pay) (out : Slice U8) :
    ownedUdpRecv queued a out = ok (.Err .WouldBlock, queued, out) ∧
      ownedUdpRecv queued b out = ok (.Err .WouldBlock, queued, out) :=
  ⟨owned_udp_recv_empty queued a 0#usize rowA out sent.lookupA (by rw [sent.rows]; rfl) sent.emptyA,
    owned_udp_recv_empty queued b 1#usize rowB out sent.lookupB (by rw [sent.rows]; rfl) sent.emptyB⟩

/-- A handle names the row it named before the polls. -/
theorem LoopbackDelivered.lookup {queued delivered : AppVecSockets} {portA : U16} {data : Slice U8} {sender receiver : Row}
    {m : Meta} {met : Slice Meta} {pay : Slice U8}
    (got : LoopbackDelivered queued delivered portA data sender receiver m met pay) (h : sockets.UdpHandle) :
    sockets.udp.UdpSockets.row_of udpMemory delivered.udp h = sockets.udp.UdpSockets.row_of udpMemory queued.udp h := by
  unfold sockets.udp.UdpSockets.row_of
  rw [got.entries]

/-- The complete owned loopback exchange through the public socket and
interface calls at the standard 1500-byte device MTU. An unset TCP host MTU
follows the builder order and is written when the sockets are told of the addresses. -/
theorem bare_ip_loopback_owned_udp_exchange (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : fictionet_core.Time)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (portA portB : U16) (nonzeroA : portA ≠ 0#u16) (nonzeroB : portB ≠ 0#u16)
    (differentPorts : portA ≠ portB)
    (data : Slice U8) (nonempty : 0 < data.length) (fits : data.length ≤ 1452)
    (initialTcpMtu : U32 := 1500#u32) :
    ∃ (fresh configured polled : ifaceOn! lm im)
      (ss one two firstBound bothBound told queued sent received : AppVecSockets)
      (a b : sockets.UdpHandle) (frame : Slice U8),
      iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize ⟨[],
          none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      StandardOwnedSocketStart id tcpKey udpKey initialTcpMtu ss ∧
      (initialTcpMtu = 0#u32 → StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss) ∧
      sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory ss sampleUdpBuffers = ok (.Ok a, one) ∧
      sockets.SocketSet.add_udp vecTcpSocketsMemory udpMemory one sampleUdpBuffers = ok (.Ok b, two) ∧
      a ≠ b ∧
      ownedUdpBind two a portA = ok (.Ok (), firstBound) ∧
      ownedUdpBind firstBound b portB = ok (.Ok (), bothBound) ∧
      iface.InterfaceOf.set_ip_addrs lm.mem im.mem vecTcpSocketsMemory udpMemory fresh bareIpLoopbackCidrs bothBound =
        ok (true, configured, told) ∧
      (∀ (im : IpMemory) (i : ifaceOn! lm im), i.stack.ip.host.v4_len.val ≤ 4 →
        UdpSourceFor i.stack (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) →
        Stack.reaches lm.mem im.mem i.stack (.V4 bareIpLoopbackOctets) (.V4 bareIpLoopbackOctets) = ok true → data.length ≤ (udpLimits i.stack).1.val →
        ownedUdpSend told i a data ⟨⟨.V4 bareIpLoopbackOctets, portB⟩, none⟩ = ok (.Ok (), queued)) ∧
      configured.stack.ip.host.v4_len.val ≤ 4 ∧
      UdpSourceFor configured.stack (.V4 bareIpLoopbackOctets) (some (.V4 bareIpLoopbackOctets)) ∧
      Stack.reaches lm.mem im.mem configured.stack (.V4 bareIpLoopbackOctets) (.V4 bareIpLoopbackOctets) = ok true ∧
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory configured stamp ⟨[], none⟩ queued =
        ok (.SocketStateChanged, polled, ⟨[frame], none⟩, sent) ∧
      sent.tcp.host.device_mtu = configured.cx.device_ip_mtu ∧
      iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpMemory polled stamp ⟨[frame], none⟩ sent =
        ok (.SocketStateChanged, { polled with stack.sent := false }, ⟨[], none⟩, received) ∧
      (∀ output, ownedUdpRecv queued a output = ok (.Err .WouldBlock, queued, output) ∧
        ownedUdpRecv queued b output = ok (.Err .WouldBlock, queued, output)) ∧
      ∀ output : Slice U8, data.length ≤ output.length →
        OwnedUdpReceiveObserved received b output
          ⟨⟨.V4 bareIpLoopbackOctets, portA⟩, some (.V4 bareIpLoopbackOctets)⟩ data.val ∧
        ownedUdpRecv received a output = ok (.Err .WouldBlock, received, output) := by
  obtain ⟨fresh, s, next, ss, s₁, s₂, s₃, s₄, told, queued, emitted, delivered, a, b, _, _, sender, receiver, _, m, _, met,
    _, pay, frame, _, make, gives, addresses, picked, reaches, _, ready, _, start, pair, bindA, bindB, sent, first, _, went, second,
    got⟩ := bare_ip_loopback_owned_exchange room ipRoom sources ports ipv4Ids stamp id tcpKey udpKey portA portB nonzeroA nonzeroB
      differentPorts data fits initialTcpMtu
  refine ⟨fresh, s, next, ss, s₁, s₂, s₃, s₄, told, queued, emitted, delivered, a, b, frame, make, start,
    fun mtu => (mtu ▸ start).before_sync, pair.first, pair.second, pair.distinct, bindA, bindB,
    set_ip_addrs_first gives sent.idle.generation ready.generation sent.tells, sent.send, addresses, picked, reaches, first,
    by rw [went.tcp, sent.tcp], second, sent.early, fun output room => ⟨?_, ?_⟩⟩
  · have read := owned_udp_recv_observed delivered b 1#usize receiver m [] met pay output
      ((got.lookup b).trans sent.lookupB) (by rw [got.rows]; rfl) got.view got.entry
      (by rw [got.octets]; exact List.ne_nil_of_length_pos nonempty) (by rw [got.octets]; exact room)
    rwa [got.loc, got.remote, got.fromPort, got.octets] at read
  · exact owned_udp_recv_empty delivered a 0#usize sender output ((got.lookup a).trans sent.lookupA)
      (by rw [got.rows]; rfl) got.silent

#print axioms bare_ip_loopback_owned_exchange
#print axioms bare_ip_loopback_owned_udp_exchange

end StackGlue.Poll
